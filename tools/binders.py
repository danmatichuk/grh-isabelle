# The binders of a declaration's type (Pi telescope), numbered from 0: python -I binders.py FILE NAME [i j]
import sys, re
sys.stdout.reconfigure(encoding="utf-8"); sys.setrecursionlimit(100000)
exec(open(__file__.replace('binders.py','show_decl.py'), encoding='utf-8').read().split("path, want")[0])
path, want = sys.argv[1], sys.argv[2]
lo, hi = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 10**9)
E = {}
def show(i):
    e = E[i]; k = e[0]
    if k == 'app':
        f, args = i, []
        while E[f][0] == 'app': args.append(E[f][2]); f = E[f][1]
        return '(' + show(f) + ' ' + ' '.join(show(a) for a in reversed(args)) + ')'
    if k in ('lam', 'pi'): return f'({"λ" if k=="lam" else "Π"} {show(e[1])}, {show(e[2])})'
    if k == 'let': return f'(let : {show(e[1])} := {show(e[2])}; {show(e[3])})'
    if k == 'const': return nm(e[1]).strip('"')
    if k == 'bvar': return '#' + e[1]
    if k == 'proj': return f'{show(e[3])}.{e[2]}'
    if k == 'sort': return 'Sort'
    return k + ' ' + ' '.join(map(str, e[1:]))
for line in open(path, encoding='utf-8'):
    if not line.startswith('('): continue
    toks = TOK.findall(line)
    if len(toks) < 3: continue
    item, _ = parse_list(toks, 0)
    if item[0] == 'E': E[item[1]] = item[2:]
    elif item[0] in ('def', 'thm', 'opaque') and nm(item[1]).strip('"') == want:
        t = item[3]; n = 0
        while E[t][0] == 'pi':
            if lo <= n <= hi: print(n, show(E[t][1])[:4000])
            t = E[t][2]; n += 1
        print('body:', show(t)[:3000])
