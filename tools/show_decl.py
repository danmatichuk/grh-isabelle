# Print a declaration of an export file as a term: python -I show_decl.py FILE NAME [maxlen]
import sys, re
sys.stdout.reconfigure(encoding="utf-8")
TOK = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()]+')
def parse_list(toks, i):
    out = []; i += 1
    while toks[i] != ')':
        if toks[i] == '(':
            sub, i = parse_list(toks, i); out.append(sub)
        else:
            out.append(toks[i]); i += 1
    return out, i + 1
def nm(x): return x if isinstance(x, str) else 'u:' + bytes(int(b) for b in x[1:]).decode('utf-8', 'replace')
path, want = sys.argv[1], sys.argv[2]
maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
E = {}
sys.setrecursionlimit(100000)
def show(i, d=0):
    e = E[i]; k = e[0]
    if k == 'app':
        f, args = i, []
        while E[f][0] == 'app': args.append(E[f][2]); f = E[f][1]
        return '(' + show(f) + ' ' + ' '.join(show(a) for a in reversed(args)) + ')'
    if k in ('lam', 'pi'): return f'({"λ" if k=="lam" else "Π"} {show(e[1])}, {show(e[2])})'
    if k == 'let': return f'(let : {show(e[1])} := {show(e[2])}; {show(e[3])})'
    if k == 'const': return nm(e[1]).strip('"')
    if k == 'bvar': return '#' + e[1]
    if k == 'proj': return f'{show(e[3])}.{nm(e[1]).strip(chr(34))}[{e[2]}]'
    if k == 'sort': return 'Sort'
    return k + ' ' + ' '.join(map(str, e[1:]))
with open(path, encoding='utf-8') as f:
    for line in f:
        if not line.startswith('('): continue
        toks = TOK.findall(line)
        if len(toks) < 3: continue
        item, _ = parse_list(toks, 0)
        if item[0] == 'E': E[item[1]] = item[2:]
        elif item[0] in ('def', 'thm', 'opaque') and nm(item[1]).strip('"') == want:
            print(item[0], want); print('TYPE ', show(item[3])[:maxlen]); print('VALUE', show(item[4])[:maxlen]); print('REST', item[5:])
