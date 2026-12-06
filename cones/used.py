# the constants that the value of a declaration in a sexp file refers to
import re, sys
sys.stdout.reconfigure(encoding="utf-8")
f, name = sys.argv[1], sys.argv[2]
kids, const, root = {}, {}, None
for l in open(f, encoding='utf-8', errors='replace'):
    if l.startswith('(E '):
        w = l.rstrip()[1:-1].split(' ')
        i, k = int(w[1]), w[2]
        if k in ('app', 'lam', 'pi'): kids[i] = [int(w[3]), int(w[4])]
        elif k == 'let': kids[i] = [int(w[3]), int(w[4]), int(w[5])]
        elif k == 'proj':
            kids[i] = [int(w[-1])]; const[i] = 'proj:' + w[3].strip('"')
        elif k == 'const':
            kids[i] = []; mm = re.match(r'\(E \d+ const ("(?:[^"\\]|\\.)*"|\([^)]*\))', l); const[i] = mm.group(1).strip('"') if mm else l[:60]
        else: kids[i] = []
    else:
        m = re.match(r'\((thm|def) "((?:[^"\\]|\\.)*)"', l)
        if m and m.group(2) == name:
            root = [int(x) for x in l.rstrip().rstrip(')').split(' ') if x.isdigit()][-1 if m.group(1) == 'thm' else -1]
            if m.group(1) == 'def':
                nums = [int(x) for x in l.rstrip().rstrip(')').split(' ')[:-1] if x.isdigit()]
                root = nums[-1]
seen, st, out = set(), [root], set()
while st:
    x = st.pop()
    if x in seen: continue
    seen.add(x)
    if x in const: out.add(const[x])
    st += kids[x]
print(len(seen), 'nodes,', len(out), 'constants')
for c in sorted(out): print(c)
