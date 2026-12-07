# The results of the cones (check_all.sh): per declaration, what its cone says.
#   python -I collect.py   ->  results.tsv, and a summary
import os, re, glob
C = os.path.dirname(os.path.abspath(__file__))
cones = [l.rstrip('\n').split('\t') for l in open(os.path.join(C, 'cones.tsv'), encoding='utf-8')]
build = open(os.path.join(C, 'check.out'), encoding='utf-8', errors='replace').read() if os.path.exists(os.path.join(C, 'check.out')) else ''
rows, counts = [], {}
for sid, mod, names in cones:
    d = os.path.join(C, 'isa', sid)
    logs = glob.glob(os.path.join(d, 'cone*.log'))
    text = ''.join(open(f, encoding='utf-8', errors='replace').read() for f in logs)
    tgt = mod + '.target'
    def rec(ext):
        f = os.path.join(d, tgt + ext)
        return set(l.strip() for l in open(f, encoding='utf-8').read().splitlines()[1:]) if os.path.exists(f) else set()
    ok, fail = rec('.ok'), rec('.fail')
    session_failed = re.search(r'^%s FAILED' % sid, build, re.M) is not None
    for n in names.split(' '):
        if n in ok: kind = 'checks'
        else:
            m = re.search(r'no result in ([0-9.]+)s: ' + re.escape(n) + r'( \(the heap went past lean_heap_gb\))?$', text, re.M)
            if m: kind = 'heap %ss' % m.group(1) if m.group(2) else 'time %ss' % m.group(1)
            elif n in fail: kind = 'rejected'
            elif session_failed: kind = 'session failed'
            elif not logs: kind = 'not run'
            else: kind = 'unknown'
        rows.append((sid, mod, n, kind))
        k = kind.split(' ')[0]; counts[k] = counts.get(k, 0) + 1
with open(os.path.join(C, 'results.tsv'), 'w', encoding='utf-8', newline='\n') as o:
    for r in rows: o.write('\t'.join(r) + '\n')
print(counts)
