# How much of the values (proofs, definitions) of a module is closed subterms that several of them
# share: what lifting such subterms into definitions of their own could save.
#   python -I shared.py <module> [more modules]     (reads ../export/mod6/<module>.sexp)
import re, sys, os
sys.stdout.reconfigure(encoding="utf-8")
sys.setrecursionlimit(1000000)
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'export', 'mod6')
MIN = 20      # a shared closed subterm counts from this many nodes (as a graph)

for mod in sys.argv[1:]:
    kids, lbr, decls = {}, {}, []
    for l in open(os.path.join(D, mod + '.sexp'), encoding='utf-8', errors='replace'):
        if l.startswith('(E '):
            w = l.rstrip()[1:-1].split(' ')
            i, k = int(w[1]), w[2]
            if k == 'app':
                ks = [int(w[3]), int(w[4])]; b = max(lbr[ks[0]], lbr[ks[1]])
            elif k in ('lam', 'pi'):
                ks = [int(w[3]), int(w[4])]; b = max(lbr[ks[0]], lbr[ks[1]] - 1)
            elif k == 'let':
                ks = [int(w[3]), int(w[4]), int(w[5])]; b = max(lbr[ks[0]], lbr[ks[1]], lbr[ks[2]] - 1)
            elif k == 'proj':
                ks = [int(w[-1])]; b = lbr[ks[0]]
            elif k == 'bvar':
                ks = []; b = int(w[3]) + 1
            else:
                ks = []; b = 0
            kids[i] = ks; lbr[i] = max(b, 0)
        elif l.startswith('(thm ') or l.startswith('(def '):
            w = l.rstrip().rstrip(')').split(' ')
            nums = [x for x in w if x.isdigit()]
            m = re.match(r'\((\w+) "((?:[^"\\]|\\.)*)"', l)
            if len(nums) >= 2 and m:
                decls.append((m.group(1), m.group(2), int(nums[-1])))

    def reach(root):
        seen = set(); st = [root]
        while st:
            x = st.pop()
            if x in seen:
                continue
            seen.add(x); st += kids[x]
        return seen
    sets = [(k, n, reach(v)) for k, n, v in decls]
    count = {}
    for _, _, s in sets:
        for x in s:
            count[x] = count.get(x, 0) + 1
    size = {}
    def gsize(x):
        if x not in size:
            size[x] = len(reach(x))
        return size[x]
    # closed compound nodes that several values reach
    shared = {x for x, c in count.items() if c >= 2 and lbr[x] == 0 and kids[x]}
    # maximal ones: not below another shared closed node within the same value (approximation:
    # a node is maximal if none of its parents among the shared ones has the same count)
    parents = {}
    for x, ks in kids.items():
        for c in ks:
            parents.setdefault(c, []).append(x)
    maximal = [x for x in shared if not any(p in shared and count[p] == count[x] for p in parents.get(x, []))]
    big = sorted(((gsize(x) * (count[x] - 1), gsize(x), count[x], x) for x in maximal if gsize(x) >= MIN), reverse=True)
    covered = set()
    for _, _, _, x in big:
        covered |= reach(x)
    total = sum(len(s) for _, _, s in sets)
    incl = sum(len(s & covered) for _, _, s in sets)
    print('== %s: %d values, %d nodes in the file' % (mod, len(sets), len(kids)))
    print('   nodes of the values, each value by itself: %d; of these in closed subterms of %d+ nodes shared by 2+ values: %d (%.0f%%)'
          % (total, MIN, incl, 100.0 * incl / max(total, 1)))
    print('   shared closed subterms of %d+ nodes: %d; the largest savings (nodes x further values, nodes, values):' % (MIN, len(big)))
    for sv, sz, c, x in big[:6]:
        print('     %d  %d  %d' % (sv, sz, c))
    for k, n, s in sorted(sets, key=lambda t: -len(t[2]))[:6]:
        print('   %s %s: %d nodes, %d (%.0f%%) in shared closed subterms' % (k, n[:60], len(s), len(s & covered), 100.0 * len(s & covered) / len(s)))
