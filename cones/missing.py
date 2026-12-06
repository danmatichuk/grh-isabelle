# The constants that a cone's target refers to and neither its base nor its target declares.
#   python -I missing.py <directory of the sexp files> <module>
import re, sys
sys.stdout.reconfigure(encoding="utf-8")
d, mod = sys.argv[1], sys.argv[2]
decl = set()
used = {}
for part in ('base', 'target'):
    for l in open('%s/%s.%s.sexp' % (d, mod, part), encoding='utf-8', errors='replace'):
        if l.startswith('(E '):
            if part == 'target':
                m = re.match(r'\(E (\d+) const "((?:[^"\\]|\\.)*)"', l)
                if m:
                    used[m.group(2)] = used.get(m.group(2), 0) + 1
                m = re.match(r'\(E (\d+) proj "((?:[^"\\]|\\.)*)"', l)
                if m:
                    used[m.group(2)] = used.get(m.group(2), 0) + 1
        else:
            m = re.match(r'\((\w+) "((?:[^"\\]|\\.)*)"', l)
            if m and m.group(1) != 'size':
                decl.add(m.group(2))
miss = sorted(n for n in used if n not in decl)
print(mod, ': declared', len(decl), ', used in the target', len(used), ', missing', len(miss))
for n in miss:
    print('  ', n, used[n])
