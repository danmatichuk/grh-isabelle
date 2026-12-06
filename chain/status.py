"""Overview of the GRH verification chain: the run going on now and the recorded state.

Read-only: reads ROOT, the chain theories, run_chain.sh, build<N>.out, the run log, the records
and plans in the plan directory (and, with --hashes, the export files). Writes nothing.

    python -I status.py                 current run + problems + recorded state
    python -I status.py --run 21        an older run (build21.out, lean_grh_chain.run21[.full].log)
    python -I status.py --fails         all failing declarations, by module
    python -I status.py --module Mathlib.Data.W.Basic   (dots or underscores)
    python -I status.py --hashes        records whose hash differs from the export file (reads all exports)
    python -I status.py --json          the default overview as JSON
"""

import argparse
import hashlib
import json
import glob
import os
import re
import sys
import time

GRH = r"D:\Code\grh-lean"
CHAIN = os.path.join(GRH, "chain")
LIVE_LOG = os.path.join(os.path.expanduser("~"), ".isabelle", "lean_grh_chain.log")
EXPORT = os.path.join(GRH, "export", "mod6")
RECORD_SUFFIXES = (".ok", ".fail", ".ok.skip", ".fail.skip")
PLAN_SUFFIXES = (".plan", ".plan.skip", ".plan.new", ".plan.skip.new")


# ---------------------------------------------------------------- reading files

def read_text(path):
    """The whole file, or None. Opened read-only, read in one go, closed at once; a few retries
    because the log writer replaces the file by a rename."""
    for attempt in range(4):
        try:
            with open(path, "rb") as f:
                data = f.read()
            return data.decode("utf-8", errors="replace")
        except FileNotFoundError:
            return None
        except PermissionError:
            time.sleep(0.2 * (attempt + 1))
        except OSError:
            return None
    return None


def mtime(path):
    try:
        return os.path.getmtime(path)
    except OSError:
        return None


def hms(seconds):
    if seconds is None:
        return "?"
    seconds = int(round(seconds))
    return "%d:%02d:%02d" % (seconds // 3600, seconds % 3600 // 60, seconds % 60)


def parse_hms(s):
    total = 0
    for p in s.split(":"):
        total = total * 60 + int(p)
    return total


def commas(s):
    return [x.strip() for x in s.split(", ") if x.strip()]


# ---------------------------------------------------------------- chain definition

def parse_root(chain_dir):
    """[(session, dir, parent, [theory])] in the order of ROOT."""
    text = read_text(os.path.join(chain_dir, "ROOT")) or ""
    sessions = []
    cur = None
    in_theories = False
    for line in text.splitlines():
        m = re.match(r'\s*session\s+(\S+)(?:\s+in\s+"?([^"\s]+)"?)?\s*=\s*(\S+?)\s*\+?\s*$', line)
        if m:
            cur = (m.group(1), m.group(2) or ".", m.group(3), [])
            sessions.append(cur)
            in_theories = False
            continue
        if cur is None:
            continue
        s = line.strip()
        if re.match(r"theories\b", s):
            in_theories = True
            s = s[len("theories"):].strip()
        elif re.match(r"(options|sessions|description|directories|document_files|export_files)\b", s):
            in_theories = False
            continue
        if in_theories and s:
            s = re.sub(r"\([^)]*\)", " ", s)  # theory options like (global)
            for tok in s.split():
                tok = tok.strip('"')
                if tok:
                    cur[3].append(tok)
    return sessions


def theory_modules(path):
    text = read_text(path) or ""
    mods = []
    for m in re.finditer(r'^\s*lean_module\s+"([^"]+)"', text, re.M):
        base = os.path.basename(m.group(1))
        if base.endswith(".sexp"):
            base = base[:-5]
        mods.append(base)
    return mods


class Chain:
    def __init__(self, chain_dir):
        self.sessions = []        # [{name, theory, path, modules}]
        self.where = {}           # dotted module -> (session index, position 1-based)
        self.by_us = {}           # underscore name -> dotted
        for name, d, parent, theories in parse_root(chain_dir):
            for thy in theories:
                thy_base = thy.split(".")[-1]
                path = os.path.join(chain_dir, d, thy_base + ".thy")
                self.sessions.append({"name": name, "theory": thy_base, "path": path,
                                      "modules": theory_modules(path)})
        for i, s in enumerate(self.sessions):
            for k, mod in enumerate(s["modules"]):
                self.where.setdefault(mod, (i, k + 1))
                self.by_us.setdefault(mod.replace(".", "_"), mod)
        self.total = sum(len(s["modules"]) for s in self.sessions)

    def dotted(self, name):
        return self.by_us.get(name) or (name if name in self.where else name.replace("_", "."))

    def session_index(self, session_name):
        for i, s in enumerate(self.sessions):
            if s["name"] == session_name:
                return i
        return None


# ---------------------------------------------------------------- build output

def parse_build(text):
    b = {"building": [], "finished": {}, "failed": [], "cancelled": [], "errors": [],
         "unfinished": [], "exit": None, "elapsed": None, "last_line": None}
    if text is not None:
        for line in text.splitlines():
            s = line.strip()
            if not s or "hugo" in s:
                continue
            b["last_line"] = s
            m = re.match(r"Building (\S+) \.\.\.", s)
            if m:
                b["building"].append(m.group(1))
                continue
            m = re.match(r"Finished (\S+) \((\d+:\d+:\d+) elapsed time", s)
            if m:
                b["finished"][m.group(1)] = parse_hms(m.group(2))
                continue
            m = re.match(r"(\S+) FAILED\b", s)
            if m:
                b["failed"].append(m.group(1))
                continue
            m = re.match(r"(\S+) CANCELLED\b", s)
            if m:
                b["cancelled"].append(m.group(1))
                continue
            m = re.match(r"Unfinished session\(s\): (.*)", s)
            if m:
                b["unfinished"] = commas(m.group(1))
                continue
            m = re.match(r"exit (\d+)$", s)
            if m:
                b["exit"] = int(m.group(1))
                continue
            m = re.match(r"(\d+:\d+:\d+) elapsed time$", s)
            if m:
                b["elapsed"] = parse_hms(m.group(1))
                continue
            if s.startswith("***") or "Run out of store" in s:
                b["errors"].append(s)
    done = set(b["finished"]) | set(b["failed"])
    b["current"] = next((x for x in reversed(b["building"]) if x not in done), None)
    # over: "exit N" (written by run_chain.sh) or the last lines of isabelle build itself
    b["over"] = b["exit"] is not None or b["elapsed"] is not None or bool(b["unfinished"])
    if b["over"]:
        b["current"] = None
    return b


# ---------------------------------------------------------------- the run log

RE_START = re.compile(r"^Lean module (\S+): (\d+) candidates(?: in (\d+) batches)?")
RE_END = re.compile(r'^Lean module "?([^":\s]+)"?,? ?(without proofs|trusted)?: (\d+) declarations in '
                    r"(\d+) links, (.*) \(([\d.]+)s\)\s*$")
RE_FALLBACK = re.compile(r"^Lean module (\S+) does not check by its plan, searched:")
RE_TIMEOUT = re.compile(r"^\s+no result in ([\d.]+)s: (\S+)(.*)$")
LIST_LINES = (("left out: ", "left out"),
              ("too large: ", "left out"),
              ("do not check where certified, left out and the batches again: ", "left out"),
              ("does not check (on the side): ", "side"),
              ("kept on the word of the oracle, as not checking: ", "oracle"))


class Module:
    def __init__(self, name):
        self.name = name
        self.candidates = None
        self.batches = None
        self.ended = False
        self.kept = self.links = None
        self.mode = None
        self.outcome = None
        self.seconds = None
        self.fast_forward = 0
        self.fallback = None
        self.lines = []


class Log:
    """The modules of a run in log order, and the problems in order."""

    def __init__(self, text, chain):
        self.modules = {}      # dotted -> Module
        self.order = []        # dotted names in order of first start
        self.events = []       # (kind, module, [declarations], ...)
        self.current = None    # module open now (started, not ended)
        self.last = None       # last module seen (open or ended)
        self.lines = 0
        if text is None:
            return
        pending_reason = None
        for raw in text.splitlines():
            self.lines += 1
            line = raw.rstrip()
            if not line:
                continue
            if pending_reason is not None:
                pending_reason.fallback = line.strip()
                pending_reason = None
                self._add_line(line)
                continue
            m = RE_FALLBACK.match(line)
            if m:
                mod = self._get(chain.dotted(m.group(1)))
                mod.fallback = ""
                mod.lines.append(line)
                self.events.append(("fallback", mod.name, []))
                pending_reason = mod
                self.current = None
                self.last = mod
                continue
            m = RE_END.match(line)
            if m:
                mod = self._get(chain.dotted(m.group(1)))
                mod.ended = True
                mod.mode = m.group(2) or "with proofs"
                mod.kept, mod.links = int(m.group(3)), int(m.group(4))
                mod.outcome = m.group(5)
                mod.seconds = float(m.group(6))
                mod.lines.append(line)
                self.current = None
                self.last = mod
                continue
            m = RE_START.match(line)
            if m:
                mod = self._get(chain.dotted(m.group(1)))
                mod.candidates = int(m.group(2))
                mod.batches = int(m.group(3)) if m.group(3) else None
                mod.ended = False
                mod.lines.append(line)
                self.current = mod
                self.last = mod
                continue
            self._add_line(line)
            s = line.strip()
            m = RE_TIMEOUT.match(line)
            if m:
                slow = "known to be slow" in m.group(3)
                self.events.append(("timeout", self._here(), [m.group(2)], float(m.group(1)), slow))
                continue
            for prefix, kind in LIST_LINES:
                if s.startswith(prefix):
                    # side checks and oracle fallbacks run in futures: such a line may come after
                    # the end of its module; then it is marked as not open
                    self.events.append((kind, self._here(), commas(s[len(prefix):]),
                                        self.current is not None))
                    break
            else:
                m = re.match(r"axiom (\S+) cannot be justified here, left out", s)
                if m:
                    self.events.append(("left out", self._here(), ["axiom " + m.group(1)]))
                m = re.match(r"certified by a run before \(lean_fast_forward\): (\d+)", s)
                if m and self.last is not None:
                    self.last.fast_forward = int(m.group(1))

    def _get(self, name):
        if name not in self.modules:
            self.modules[name] = Module(name)
            self.order.append(name)
        return self.modules[name]

    def _here(self):
        return self.last.name if self.last is not None else None

    def _add_line(self, line):
        if self.last is not None and len(self.last.lines) < 2000:
            self.last.lines.append(line)

    def ended(self):
        return [self.modules[n] for n in self.order if self.modules[n].ended]


# ---------------------------------------------------------------- records and plans

class Records:
    def __init__(self, plan_dir):
        self.plan_dir = plan_dir
        self.files = {}   # module -> {suffix: path}
        try:
            names = os.listdir(plan_dir)
        except OSError:
            names = []
        suffixes = sorted(RECORD_SUFFIXES + PLAN_SUFFIXES, key=len, reverse=True)
        for fn in names:
            for suf in suffixes:
                if fn.endswith(suf):
                    self.files.setdefault(fn[:-len(suf)], {})[suf] = os.path.join(plan_dir, fn)
                    break
        self._cache = {}

    def read(self, module, suf):
        """(hash, [declarations]) of a record, or None."""
        key = (module, suf)
        if key not in self._cache:
            path = self.files.get(module, {}).get(suf)
            text = read_text(path) if path else None
            if text is None:
                self._cache[key] = None
            else:
                lines = [l.strip() for l in text.splitlines()]
                self._cache[key] = (lines[0] if lines else "", [l for l in lines[1:] if l])
        return self._cache[key]

    def plan_size(self, module, suf):
        path = self.files.get(module, {}).get(suf)
        text = read_text(path) if path else None
        if text is None:
            return None
        return len([l for l in text.splitlines() if l.strip()])

    def summary(self):
        ok_mods = fail_mods = certified = failing = 0
        fails = {}          # module -> [declarations] (union of .fail and .fail.skip)
        recorded = set()
        for mod, sufs in self.files.items():
            has_ok = False
            for suf in (".ok", ".ok.skip"):
                r = self.read(mod, suf) if suf in sufs else None
                if r is not None:
                    has_ok = True
                    certified += len(r[1])
            decls = []
            has_fail = False
            for suf in (".fail", ".fail.skip"):
                r = self.read(mod, suf) if suf in sufs else None
                if r is not None:
                    has_fail = True
                    decls += [d for d in r[1] if d not in decls]
            ok_mods += has_ok
            if decls:
                fails[mod] = decls
                fail_mods += 1
                failing += len(decls)
            if has_ok or has_fail:
                recorded.add(mod)
        return {"ok_modules": ok_mods, "certified": certified, "fail_modules": fail_mods,
                "failing": failing, "fails": fails, "recorded": recorded}


def sha1_file(path):
    h = hashlib.sha1()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------- gathering

def current_run_number(chain_dir):
    text = read_text(os.path.join(chain_dir, "run_chain.sh")) or ""
    m = re.search(r">\s*build(\w+)\.out", text)
    return m.group(1) if m else None


def run_log_path(chain_dir, run):
    """The larger of lean_grh_chain.run<N>.full.log and lean_grh_chain.run<N>.log."""
    cands = [os.path.join(chain_dir, "lean_grh_chain.run%s%s.log" % (run, x)) for x in (".full", "")]
    cands = [(os.path.getsize(p), p) for p in cands if os.path.exists(p)]
    return max(cands)[1] if cands else None


def read_modules_txt(export_dir):
    text = read_text(os.path.join(export_dir, "modules.txt")) or ""
    return [l.strip() for l in text.splitlines() if l.strip()]


def read_log_set(path):
    """The log at path and the logs of the sessions beside it (<root>.<session><ext>, one file per
    session since the loader writes them so), in the order they were last written: their text,
    the newest of their times, and the files."""
    root, ext = os.path.splitext(path)
    files = [f for f in glob.glob(glob.escape(root) + ".*" + ext) if f != path]
    if os.path.exists(path):
        files.append(path)
    files = sorted(files, key=lambda f: mtime(f) or 0)
    texts = [t for t in (read_text(f) for f in files) if t is not None]
    if not texts:
        return None, None, []
    return "".join(t if t.endswith("\n") else t + "\n" for t in texts), max(mtime(f) or 0 for f in files), files

def gather(args):
    chain = Chain(args.chain)
    live = args.run is None
    run = current_run_number(args.chain) if live else args.run
    build_path = os.path.join(args.chain, "build%s.out" % run) if run else None
    log_path = args.log if live else run_log_path(args.chain, run)
    build_text = read_text(build_path) if build_path else None
    if live and log_path:
        log_text, log_newest, _ = read_log_set(log_path)
    else:
        log_text, log_newest = (read_text(log_path) if log_path else None), None
    now = time.time()
    build = parse_build(build_text)
    log = Log(log_text, chain)
    rec = Records(args.plans)
    rs = rec.summary()

    # where a late problem line belongs: the module whose .fail record names the declaration
    fail_owner = {}
    for mod, decls in rs["fails"].items():
        for d in decls:
            fail_owner.setdefault(d, mod)

    # checks on the side (lean_side_proofs): started and not yet done, in the order started
    side_started, side_done = [], {}
    heap_suffix = re.compile(r" \(heap \d+ MB\)$")
    for line in (log_text or "").splitlines():
        line = heap_suffix.sub("", line)
        if line.startswith("  on the side, started: "):
            side_started.append(line[len("  on the side, started: "):])
        elif line.startswith("  on the side, done in "):
            rest = line[len("  on the side, done in "):]
            what = rest.split(": ", 1)[1] if ": " in rest else rest
            side_done[what] = side_done.get(what, 0) + 1
    side_running = []
    for w in side_started:
        if side_done.get(w, 0) > 0:
            side_done[w] -= 1
        else:
            side_running.append(w)
    info = {"side_started": len(side_started), "side_running": side_running,
            "run": run, "live": live, "build_file": build_path, "log_file": log_path,
            "build_exists": build_text is not None, "log_exists": log_text is not None,
            "log_lines": log.lines, "now": now,
            "build_mtime": mtime(build_path) if build_path else None,
            "log_mtime": log_newest or (mtime(log_path) if log_path else None)}

    sessions = []
    for s in chain.sessions:
        n = s["name"]
        state = ("finished" if n in build["finished"] else "FAILED" if n in build["failed"]
                 else "cancelled" if n in build["cancelled"] else
                 "building" if n == build["current"] else "pending")
        done = sum(1 for m in s["modules"] if m in log.modules and log.modules[m].ended)
        sessions.append({"name": n, "theory": s["theory"], "state": state,
                         "seconds": build["finished"].get(n), "modules": len(s["modules"]),
                         "done": done})
    info["sessions"] = sessions
    # sessions built before the chain (CIC_Port, Lean_Init, ...)
    chain_names = {x["name"] for x in chain.sessions}
    pre = []
    for n in build["building"]:
        if n in chain_names or any(n == x[0] for x in pre):
            continue
        pre.append((n, "%s" % hms(build["finished"][n]) if n in build["finished"] else
                    "FAILED" if n in build["failed"] else
                    "building" if n == build["current"] else "unfinished"))
    info["before_chain"] = pre
    info["build"] = {k: build[k] for k in ("current", "failed", "errors", "unfinished", "exit",
                                           "elapsed", "over", "last_line")}

    # the current session's start: build<N>.out was last written when "Building X ..." is its last line
    cur = build["current"]
    info["current_session"] = cur
    info["session_started"] = info["session_elapsed"] = None
    if live and cur and build["last_line"] == "Building %s ..." % cur:
        info["session_started"] = info["build_mtime"]
        info["session_elapsed"] = now - info["build_mtime"]

    ended = log.ended()
    info["modules_done"] = len(ended)
    info["modules_total"] = chain.total
    info["modules_fast_forward"] = sum(1 for m in ended if m.kept and m.fast_forward >= m.kept)
    info["module_now"] = None
    cm = log.current
    if cm is not None:
        w = chain.where.get(cm.name)
        info["module_now"] = {"name": cm.name, "candidates": cm.candidates, "batches": cm.batches,
                              "session": chain.sessions[w[0]]["name"] if w else None,
                              "position": w[1] if w else None}
    info["last_ended"] = ended[-1].name if ended else None

    # ETA: wall time per module of the current session so far; for the rest of the chain, the
    # wall time per module of this run so far (finished sessions + the current one)
    info["eta_session"] = info["eta_run"] = None
    ci = chain.session_index(cur) if cur else None
    if info["session_elapsed"] is not None and ci is not None:
        s = sessions[ci]
        if s["done"] >= 5:
            elapsed = info["session_elapsed"]
            info["eta_session"] = elapsed / s["done"] * (s["modules"] - s["done"])
            before = [x for x in sessions[:ci] if x["seconds"] is not None]
            done_all = sum(x["modules"] for x in before) + s["done"]
            per_run = (sum(x["seconds"] for x in before) + elapsed) / done_all
            info["eta_run"] = info["eta_session"] + per_run * sum(x["modules"] for x in sessions[ci + 1:])

    probs = {"timeout": [], "fallback": [], "left out": [], "side": [], "oracle": []}
    for ev in log.events:
        kind, mod, decls = ev[0], ev[1], ev[2]
        if kind in ("side", "oracle"):
            owners = {fail_owner.get(d) for d in decls} - {None}
            if len(owners) == 1:
                mod = owners.pop()
            elif mod and not ev[3]:
                mod = "near %s (logged after its end; owner unknown)" % mod
        if kind == "timeout":
            probs[kind].append({"module": mod, "decls": decls, "seconds": ev[3], "known_slow": ev[4]})
        elif kind == "fallback":
            m = log.modules.get(mod)
            probs[kind].append({"module": mod, "decls": [], "reason": m.fallback if m else ""})
        else:
            probs[kind].append({"module": mod, "decls": decls})
    info["problems"] = probs

    universe = list(chain.where) if chain.total else read_modules_txt(args.export)
    r = {k: rs[k] for k in ("ok_modules", "certified", "fail_modules", "failing")}
    r["no_record"] = sum(1 for m in universe if m not in rs["recorded"])
    r["universe"] = len(universe)
    r["top_fails"] = sorted(((len(d), m) for m, d in rs["fails"].items()), reverse=True)[:10]
    info["records"] = r
    info["plan_dir"] = args.plans
    return chain, log, rec, rs, info


# ---------------------------------------------------------------- output

def short(s, width):
    return s if len(s) <= width else s[:width - 3] + "..."


def print_overview(info, width):
    run = info["run"]
    b = info["build"]
    head = "Run %s%s" % (run, " (live)" if info["live"] else "")
    if not info["build_exists"]:
        head += ": no build output (%s)" % info["build_file"]
    elif b["over"]:
        head += ": ended, %s%s" % ("exit %d" % b["exit"] if b["exit"] is not None else "no exit line yet",
                                   ", %s elapsed" % hms(b["elapsed"]) if b["elapsed"] else "")
    elif info["live"]:
        head += ": running"
    print(head)
    if not info["log_exists"]:
        print("  no log (%s)" % info["log_file"])
    elif info["live"] and info["log_mtime"]:
        print("  log: %d lines, last written %s ago" % (info["log_lines"], hms(info["now"] - info["log_mtime"])))
    if info["before_chain"]:
        print("  outside the chain's ROOT: " + ", ".join("%s %s" % x for x in info["before_chain"]))

    fin = [s for s in info["sessions"] if s["state"] == "finished"]
    if fin:
        print(short("  finished: " + ", ".join("%s %s" % (s["name"].replace("GRH_Chain_", "#"), hms(s["seconds"]))
                                              for s in fin), width))
    for s in info["sessions"]:
        if s["state"] == "FAILED":
            print("  FAILED: %s (%d of %d modules ended)" % (s["name"], s["done"], s["modules"]))
    for e in b["errors"][-3:]:
        print("  " + short(e, width - 2))
    cur = info["current_session"]
    if cur:
        s = next((x for x in info["sessions"] if x["name"] == cur), None)
        line = "  building %s" % cur
        if info["session_started"]:
            line += " for %s (since build%s.out was last written)" % (hms(info["session_elapsed"]), run)
        elif info["live"]:
            line += " (start time unknown: build output written since)"
        if s:
            line += ": %d of %d modules" % (s["done"], s["modules"])
        print(line)
    mn = info["module_now"]
    if mn:
        label = "loading now" if info["live"] and not b["over"] else "last started, not ended"
        print("  %s: %s (%s candidates in %s batches; %s)" % (
            label, mn["name"], mn["candidates"], mn["batches"],
            "%s #%s" % (mn["session"], mn["position"]) if mn["session"] else "not in the chain"))
    elif info["last_ended"]:
        print("  last ended: %s" % info["last_ended"])
    print("  modules ended: %d of %d in the chain (%d all certified by a run before)" % (
        info["modules_done"], info["modules_total"], info["modules_fast_forward"]))
    if info["eta_session"] is not None:
        print("  ETA (rough, at this run's wall time per module): session %s, whole chain %s" % (
            hms(info["eta_session"]), hms(info["eta_run"])))

    if info.get("side_started"):
        running = info["side_running"]
        print("  on the side: %d checks started, %d running%s" % (
            info["side_started"], len(running), ", the oldest:" if running else ""))
        for w in running[:8]:
            print("    " + w)
    print("Problems in this run")
    p = info["problems"]
    labels = (("timeout", "timeouts"), ("fallback", "fell back to a search"),
              ("left out", "left out"), ("side", "does not check (on the side)"),
              ("oracle", "kept on the oracle"))
    for kind, label in labels:
        evs = p[kind]
        ndecl = sum(len(e["decls"]) for e in evs)
        mods = len({e["module"] for e in evs})
        if kind == "fallback":
            print("  %-29s %d modules" % (label + ":", mods))
        elif kind == "timeout":
            slow = sum(1 for e in evs if e["known_slow"])
            print("  %-29s %d in %d modules (%d known to be slow)" % (label + ":", ndecl, mods, slow))
        else:
            print("  %-29s %d declarations in %d modules" % (label + ":", ndecl, mods))
        for e in evs[-3:]:
            if kind == "fallback":
                txt = "%s: %s" % (e["module"], e["reason"])
            elif kind == "timeout":
                txt = "%s @ %s (%.0fs%s)" % (e["decls"][0], e["module"], e["seconds"],
                                             ", known slow" if e["known_slow"] else "")
            else:
                txt = "%s: %s" % (e["module"], ", ".join(e["decls"]))
            print("      " + short(txt, width - 6))

    r = info["records"]
    print("Records (now, in %s)" % info["plan_dir"])
    print("  .ok: %d modules, %d declarations certified" % (r["ok_modules"], r["certified"]))
    print("  failures: %d modules, %d declarations" % (r["fail_modules"], r["failing"]))
    print("  no record yet: %d of %d modules" % (r["no_record"], r["universe"]))
    if r["top_fails"]:
        print("  most failures:")
        for n, m in r["top_fails"]:
            print("    %5d  %s" % (n, m))


def where_str(chain, mod):
    w = chain.where.get(mod)
    return "%s #%d" % (chain.sessions[w[0]]["name"], w[1]) if w else "not in the chain"


def print_fails(chain, rs):
    order = sorted(rs["fails"], key=lambda m: chain.where.get(m, (10 ** 6, 0)))
    for m in order:
        print("%s (%s): %d" % (m, where_str(chain, m), len(rs["fails"][m])))
        for d in rs["fails"][m]:
            print("  " + d)
    print("%d modules, %d failing declarations" % (len(order), rs["failing"]))


def print_module(name, chain, log, rec, args):
    mod = name if name in chain.where else chain.dotted(name)
    print(mod)
    w = chain.where.get(mod)
    if w:
        s = chain.sessions[w[0]]
        print("  chain: %s, %s, module %d of %d (%s)" % (s["name"], s["theory"], w[1],
                                                       len(s["modules"]), s["path"]))
    else:
        print("  not in the chain's theories")
    exp = os.path.join(args.export, mod + ".sexp")
    size = os.path.getsize(exp) if os.path.exists(exp) else None
    print("  export: %s" % ("%s (%d bytes)" % (exp, size) if size is not None else "missing (%s)" % exp))
    m = log.modules.get(mod)
    if m is None:
        print("  log: not in this run's log")
    else:
        state = "ended" if m.ended else "started, not ended"
        if m.fallback is not None:
            state += ", fell back to a search: %s" % m.fallback
        print("  log: %s" % state)
        for l in m.lines:
            print("    " + l)
    recs = {}
    for suf in RECORD_SUFFIXES:
        r = rec.read(mod, suf)
        if r is None:
            continue
        recs[suf] = r
        print("  record %s: %d declarations, hash %s" % (suf, len(r[1]), r[0]))
        if suf.startswith(".fail") or args.verbose:
            for d in r[1]:
                print("    " + d)
    if not recs:
        print("  no record")
    recorded = set()
    for r in recs.values():
        recorded.update(r[1])
    for ev in log.events:
        if ev[0] in ("side", "oracle") and recorded & set(ev[2]) and ev[1] != mod:
            print("  logged near %s: %s: %s" % (ev[1], ev[0], ", ".join(ev[2])))
    for suf in PLAN_SUFFIXES:
        n = rec.plan_size(mod, suf)
        if n is not None:
            print("  plan %s: %d declarations" % (suf, n))
    if args.hashes and size is not None and recs:
        h = sha1_file(exp)
        for suf, r in recs.items():
            print("  %s hash: %s" % (suf, "matches the export" if r[0] == h else "STALE (export %s)" % h))


def print_hashes(chain, rec, args):
    stale = missing = ok = 0
    mods = sorted((m for m, sufs in rec.files.items() if any(s in sufs for s in RECORD_SUFFIXES)),
                  key=lambda m: chain.where.get(m, (10 ** 6, 0)))
    for m in mods:
        exp = os.path.join(args.export, m + ".sexp")
        if not os.path.exists(exp):
            print("no export: %s" % m)
            missing += 1
            continue
        h = sha1_file(exp)
        for suf in RECORD_SUFFIXES:
            r = rec.read(m, suf)
            if r is None:
                continue
            if r[0] == h:
                ok += 1
            else:
                stale += 1
                print("stale: %s%s (%s)" % (m, suf, where_str(chain, m)))
    print("%d records match their export, %d stale, %d modules without an export file" % (ok, stale, missing))


def main():
    ap = argparse.ArgumentParser(description="Overview of the GRH verification chain (read-only).")
    ap.add_argument("--run", help="analyse an older run: build<N>.out and lean_grh_chain.run<N>[.full].log")
    ap.add_argument("--fails", action="store_true", help="all failing declarations, by module")
    ap.add_argument("--module", help="everything known about one module (dots or underscores)")
    ap.add_argument("--hashes", action="store_true",
                    help="compare record hashes with the SHA-1 of the export files (reads them all; "
                         "with --module only that one)")
    ap.add_argument("--json", action="store_true", help="the overview as JSON")
    ap.add_argument("-v", "--verbose", action="store_true", help="with --module: list .ok declarations too")
    ap.add_argument("--plans", default="plans6",
                    help="plan directory: a name under %s or a path (default plans6)" % GRH)
    ap.add_argument("--chain", default=CHAIN, help="chain directory (default %(default)s)")
    ap.add_argument("--log", default=LIVE_LOG, help="live log (default %(default)s)")
    ap.add_argument("--export", default=EXPORT, help="export directory (default %(default)s)")
    ap.add_argument("--width", type=int, default=0, help="line width (default: the terminal's)")
    args = ap.parse_args()
    if not os.path.isabs(args.plans) and not os.path.isdir(args.plans):
        args.plans = os.path.join(GRH, args.plans)
    try:
        sys.stdout.reconfigure(errors="replace")
    except Exception:
        pass
    width = args.width
    if not width:
        try:
            width = os.get_terminal_size().columns
        except OSError:
            width = 120
    width = max(width, 60)

    chain, log, rec, rs, info = gather(args)
    if args.module:
        print_module(args.module, chain, log, rec, args)
    elif args.fails:
        print_fails(chain, rs)
    elif args.hashes:
        print_hashes(chain, rec, args)
    elif args.json:
        info["records"]["top_fails"] = [[n, m] for n, m in info["records"]["top_fails"]]
        print(json.dumps(info, indent=1, default=str))
    else:
        print_overview(info, width)


if __name__ == "__main__":
    main()
