# Cones for the re-proved declarations of ../reproofs/<File>.lean: every theorem of the file and the
# definitions of the file that these use are the targets, everything else is the base.
#   python -I mk_split.py File1 File2 ...
# writes retry/s/lean/<File>Cone.lean (the file with the export appended), retry/s/isa/S_<File>
# (a session each) and retry/s/cones.tsv (names filled in by the export: see <File>.names)
import os, sys
C = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(C, 'retry', 's')
for d in ('lean', 'sexp', 'isa'):
    os.makedirs(os.path.join(R, d), exist_ok=True)
def cyg(p):
    """The path as Isabelle sees it (on Windows, in its Cygwin)."""
    p = os.path.abspath(p).replace('\\', '/')
    if os.name == 'nt' and p[1:2] == ':':
        return '/cygdrive/' + p[0].lower() + p[2:]
    return p
win = lambda p: os.path.abspath(p).replace('\\', '/')
EXPORT = r'''
set_option maxRecDepth 1000000 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let here : Name → Bool := fun n => env.constants.map₂.contains n
  let thms := env.constants.map₂.toList.filterMap fun (n, ci) =>
    match ci with | .thmInfo _ => some n | _ => none
  -- the definitions of this file that the theorems use, and what those use
  let mut seen : NameSet := {}
  let mut todo := thms
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci =>
        let used := (ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)).toList
        todo := (used.filter here) ++ todo
    | none => pure ()
  let names := seen.toList.filter fun n =>
    match env.find? n with
    | some (.thmInfo _) | some (.defnInfo _) | some (.opaqueInfo _) => true
    | _ => false
  IO.FS.writeFile "NAMESFILE" (String.intercalate "\n" (names.map toString) ++ "\n")
  let txt := "#port_cone \"BASE\" \"TARGET\" " ++
    String.intercalate " " (names.map fun n => "\"" ++ toString n ++ "\"")
  match Parser.runParserCategory env `command txt with
  | .ok stx => elabCommand stx
  | .error e => throwError e
'''
root, tsv = [], []
for f in sys.argv[1:]:
    src = open(os.path.join(C, '..', 'reproofs', f + '.lean'), encoding='utf-8').read().split('\n')
    i = max(k for k, l in enumerate(src) if l.startswith('import '))
    src.insert(i + 1, 'import ConeExport')
    s = 'S_' + f
    body = '\n'.join(src) + EXPORT.replace('BASE', win(os.path.join(R, 'sexp', f + '.base.sexp'))) \
        .replace('TARGET', win(os.path.join(R, 'sexp', f + '.target.sexp'))) \
        .replace('NAMESFILE', win(os.path.join(R, 'lean', f + '.names')))
    open(os.path.join(R, 'lean', f + 'Cone.lean'), 'w', encoding='utf-8', newline='\n').write(body)
    d = os.path.join(R, 'isa', s)
    os.makedirs(d, exist_ok=True)
    thy = '''theory %s
  imports CIC_Port.CIC_Module
begin
text \\<open>The declarations of reproofs/%s.lean (proofs that did not check, proved again in smaller
  pieces) in a cone of their own: the base trusted, they themselves checked on the side.\\<close>
declare [[lean_trust = true]]
lean_module "%s/sexp/%s.base.sexp"
declare [[lean_trust = false, lean_skip_proofs = true, lean_side_proofs = true, lean_keep_all = true,
  lean_search = false, lean_certify_futures = 8, lean_plan_dir = "%s",
  lean_module_log = "%s/cone.log"]]
lean_module "%s/sexp/%s.target.sexp"
end
''' % (s, f, cyg(R), f, cyg(d), cyg(d), cyg(R), f)
    open(os.path.join(d, s + '.thy'), 'w', encoding='utf-8', newline='\n').write(thy)
    root.append('session %s in "%s" = CIC_Port +\n  options [timeout = 3600]\n  theories %s\n' % (s, s, s))
    tsv.append('%s\t%s\tx' % (s, f))
open(os.path.join(R, 'isa', 'ROOT'), 'w', encoding='utf-8', newline='\n').write('\n'.join(root))
open(os.path.join(R, 'cones.tsv'), 'w', encoding='utf-8', newline='\n').write('\n'.join(tsv) + '\n')
print(len(tsv), 'cones ->', R)
