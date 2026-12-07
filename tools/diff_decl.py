# First structural difference of a declaration between two export files: python -I diff_decl.py A B NAME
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
def load(path, want):
    E, L, D = {}, {}, None
    for line in open(path, encoding='utf-8'):
        if not line.startswith('('): continue
        toks = TOK.findall(line)
        if len(toks) < 3: continue
        it, _ = parse_list(toks, 0)
        if it[0] == 'E': E[it[1]] = it[2:]
        elif it[0] == 'L': L[it[1]] = it[2:]
        elif it[0] in ('def','thm','opaque') and it[1] == '"' + want + '"': D = it
    return E, L, D
EA, LA, DA = load(sys.argv[1], sys.argv[3]); EB, LB, DB = load(sys.argv[2], sys.argv[3])
def lv(L, i):
    e = L[i]; return e[0] + '(' + ','.join(lv(L, x) if e[0] != 'param' else str(x) for x in e[1:]) + ')' if e[0] != 'param' else 'param ' + str(e[1])
def go(a, b, path):
    ea, eb = EA[a], EB[b]
    if ea[0] != eb[0]: return f'{path}: kind {ea} vs {eb}'
    k = ea[0]
    if k == 'let' and ea[4:] != eb[4:]: return f'{path}: let flag {ea[4:]} vs {eb[4:]}'
    if k == 'let': ea, eb = ea[:4], eb[:4]
    if k in ('app','lam','pi','let'):
        if len(ea) != len(eb): return f'{path}: {ea} vs {eb}'
        for j, (x, y) in enumerate(zip(ea[1:], eb[1:])):
            r = go(x, y, path + f'/{k}{j}')
            if r: return r
        return None
    if k == 'const':
        if ea[1] != eb[1]: return f'{path}: const {ea[1]} vs {eb[1]}'
        la = [lv(LA, x) for x in ea[2]]; lb = [lv(LB, x) for x in eb[2]]
        return None if la == lb else f'{path}: const {ea[1]} levels {la} vs {lb}'
    if k == 'sort':
        la, lb = lv(LA, ea[1]), lv(LB, eb[1]); return None if la == lb else f'{path}: sort {la} vs {lb}'
    if k == 'proj':
        if ea[1:3] != eb[1:3]: return f'{path}: proj {ea} vs {eb}'
        return go(ea[3], eb[3], path + '/proj')
    return None if ea == eb else f'{path}: {ea} vs {eb}'
print('type :', go(DA[3], DB[3], 'T')); print('value:', go(DA[4], DB[4], 'V') if len(DA) > 4 else '')
