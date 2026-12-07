# Compare declarations between export files by content: each E/L node is hashed structurally (names
# by text, sub-nodes by their hashes), each declaration by its kind, name, level params, type and
# value -- EXCEPT THEOREMS, WHICH ARE COMPARED BY THEIR STATEMENTS ONLY (a cone's base file has
# placeholder proofs): this does NOT show that two exports have the same proofs. To compare proofs,
# diff the target files' values directly (show_decl.py, diff_decl.py) or grep the suspect node.
# Usage: python -I cmp_exports.py OUT A.sexp [A2.sexp ...] -- B-dir-or-files...
# Writes, for the names in A, those whose hash differs in B or that B lacks.
import sys, os, re, hashlib

TOK = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()]+')

def H(*parts):
    return hashlib.blake2b('\x1f'.join(parts).encode(), digest_size=12).hexdigest()

def nm(x):
    return x if isinstance(x, str) else 'u:' + ' '.join(map(str, x))

def parse_list(toks, i):
    # toks[i] == '('; returns (nested list, next index)
    out = []; i += 1
    while toks[i] != ')':
        if toks[i] == '(':
            sub, i = parse_list(toks, i); out.append(sub)
        else:
            out.append(toks[i]); i += 1
    return out, i + 1

def scan(path, want=None):
    E, L, D = {}, {}, {}
    with open(path, encoding='utf-8') as f:
        for line in f:
            if len(line) < 3 or line[0] != '(':
                continue
            toks = TOK.findall(line)
            if len(toks) < 3:
                continue
            item, _ = parse_list(toks, 0)
            k = item[0]
            if k == 'L':
                i, kind = item[1], item[2]
                if kind == 'param': L[i] = H('P', nm(item[3]))
                elif kind == 'zero': L[i] = H('Z')
                else: L[i] = H(kind, *[L[x] for x in item[3:]])
            elif k == 'E':
                i, kind = item[1], item[2]; a = item[3:]
                if kind == 'app' or kind == 'pi' or kind == 'lam':
                    E[i] = H(kind, *[E[x] for x in a])
                elif kind == 'let':
                    E[i] = H(kind, E[a[0]], E[a[1]], E[a[2]], *map(repr, a[3:]))
                elif kind == 'const':
                    E[i] = H('C', nm(a[0]), *[L[x] for x in a[1]])
                elif kind == 'sort':
                    E[i] = H('S', L[a[0]])
                elif kind == 'proj':
                    E[i] = H('J', nm(a[0]), a[1], E[a[2]])
                else:  # bvar, natlit, strlit, ...
                    E[i] = H(kind, *[repr(x) for x in a])
            elif k == 'size':
                continue
            else:
                name = nm(item[1])
                if want is not None and name not in want:
                    continue
                if k == 'thm':
                    D[name] = (k, H(k, str(item[2]), E[item[3]]))
                elif k in ('def', 'opaque'):
                    D[name] = (k, H(k, str(item[2]), E[item[3]]), H(E[item[4]], *map(repr, item[5:])))
                elif k in ('axiom', 'ctor', 'ind', 'quot'):
                    D[name] = (k, H(k, str(item[2]), E[item[3]], *map(repr, item[4:])))
                elif k == 'rec':
                    rules = item[-1]
                    rh = [H(nm(r[0]), str(r[1]), E[r[2]]) for r in rules]
                    D[name] = (k, H(k, str(item[2]), E[item[3]], *map(repr, item[4:-1]), *rh))
                else:
                    D[name] = (k, H(k, *map(repr, item[1:])))
    return D

def main():
    out = sys.argv[1]; args = sys.argv[2:]; s = args.index('--')
    A = {}
    for p in args[:s]: A.update(scan(p))
    want = set(A)
    bfiles = []
    for p in args[s + 1:]:
        if os.path.isdir(p): bfiles += [os.path.join(p, x) for x in sorted(os.listdir(p)) if x.endswith('.sexp')]
        else: bfiles.append(p)
    B, where = {}, {}
    for n, p in enumerate(bfiles):
        d = scan(p, want)
        for k, v in d.items():
            B[k] = v; where[k] = os.path.basename(p)
        if n % 500 == 0: print(n, len(bfiles), len(B), file=sys.stderr, flush=True)
    diff = [(n, A[n], B.get(n), where.get(n)) for n in sorted(A) if B.get(n) != A[n]]
    with open(out, 'w', encoding='utf-8') as f:
        for n, a, b, w in diff:
            what = 'MISSING' if not b else ('type' if a[1] != b[1] else 'value')
            f.write(f"{n}\t{a[0]}\t{b[0] if b else ''}\t{what}\t{w or ''}\n")
    print(len(A), 'in A,', sum(1 for d in diff if d[2] is None), 'missing in B,',
          sum(1 for d in diff if d[2] is not None), 'differ')

main()
