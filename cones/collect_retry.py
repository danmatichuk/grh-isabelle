# The results of a retry set (check_retry.sh): per declaration, what its cone says, with the time.
#   python -I collect_retry.py <tag>   ->  retry/<tag>/results.tsv, and a summary
import os, re, glob, sys
sys.stdout.reconfigure(encoding="utf-8")
C = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(C, 'retry', sys.argv[1])
cones = [l.rstrip('\n').split('\t') for l in open(os.path.join(R, 'cones.tsv'), encoding='utf-8')]
bp = os.path.join(R, 'check.out')
build = open(bp, encoding='utf-8', errors='replace').read() if os.path.exists(bp) else ''
rows, counts = [], {}
for sid, mod, names in cones:
    d = os.path.join(R, 'isa', sid)
    logs = glob.glob(os.path.join(d, 'cone*.log'))
    text = ''.join(open(f, encoding='utf-8', errors='replace').read() for f in logs)
    def rec(ext):
        f = os.path.join(d, mod + '.target' + ext)
        return set(l.strip() for l in open(f, encoding='utf-8').read().splitlines()[1:]) if os.path.exists(f) else set()
    ok, fail = rec('.ok') | rec('.ok.skip'), rec('.fail')
    session_failed = re.search(r'^%s FAILED' % sid, build, re.M) is not None
    for n in names.split(' '):
        t = ''
        m = re.search(r'on the side, done in ([0-9.]+)s: \S+ 1 from ' + re.escape(n) + r' ', text)
        if m: t = m.group(1)
        if n in ok: kind = 'checks'
        else:
            m = re.search(r'no result in ([0-9.]+)s: ' + re.escape(n) + r'( \(the heap went past lean_heap_gb\))?$', text, re.M)
            if m: kind, t = ('heap' if m.group(2) else 'time'), m.group(1)
            elif n in fail: kind = 'rejected'
            elif session_failed: kind = 'session failed'
            elif not logs: kind = 'not run'
            else: kind = 'unknown'
        rows.append((sid, mod, n, kind, t))
        counts[kind] = counts.get(kind, 0) + 1
with open(os.path.join(R, 'results.tsv'), 'w', encoding='utf-8', newline='\n') as o:
    for r in rows: o.write('\t'.join(r) + '\n')
print(counts)
for r in rows:
    if r[3] != 'checks' or (r[4] and float(r[4]) > 60): print('  ', r[0], r[3], r[4], r[2])
