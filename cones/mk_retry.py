# A set of cones for the declarations that a chain run left as failures: one cone per module.
#   python -I mk_retry.py <tag> [file of modules to take (one per line; default: every module with failures)]
# reads ../plans6/<module>.fail (what the chain recorded as not checking), and writes
#   retry/<tag>/cones.tsv            session, module, names
#   retry/<tag>/lean/R<k>.lean       the exports (#port_cone), in 4 files
#   retry/<tag>/sexp/                where the exports go
#   retry/<tag>/isa/ROOT, isa/<session>/<session>.thy    one session per module, on CIC_Port
import os, sys
C = os.path.dirname(os.path.abspath(__file__))
tag = sys.argv[1]
only = None
if len(sys.argv) > 2:
    only = {l.strip() for l in open(sys.argv[2], encoding='utf-8') if l.strip()}
plans = os.path.join(C, '..', 'plans6')
mods = [l.strip() for l in open(os.path.join(C, '..', 'export', 'mod6', 'modules.txt'), encoding='utf-8') if l.strip()]
R = os.path.join(C, 'retry', tag)
for d in ('lean', 'sexp', 'isa'):
    os.makedirs(os.path.join(R, d), exist_ok=True)
cyg = lambda p: '/cygdrive/d' + os.path.abspath(p).replace('\\', '/')[2:]
win = lambda p: os.path.abspath(p).replace('\\', '/')
rows = []
for m in mods:
    if only is not None and m not in only:
        continue
    f = os.path.join(plans, m + '.fail')
    if not os.path.exists(f):
        continue
    names = [l.strip() for l in open(f, encoding='utf-8', errors='replace').read().splitlines()[1:] if l.strip()]
    if names:
        rows.append(('R%s_%03d' % (tag, len(rows)), m, names))
with open(os.path.join(R, 'cones.tsv'), 'w', encoding='utf-8', newline='\n') as o:
    for s, m, ns in rows:
        o.write('%s\t%s\t%s\n' % (s, m, ' '.join(ns)))
nfiles = 4
for k in range(nfiles):
    lines = ['import Main', 'import ConeExport']
    for s, m, ns in rows[k::nfiles]:
        plain = []
        for n in ns:
            n = n[4:] if n.startswith('lit:') else n
            if n not in plain:
                plain.append(n)
        lines.append('#port_cone "%s/sexp/%s.base.sexp" "%s/sexp/%s.target.sexp" %s' %
                     (win(R), m, win(R), m, ' '.join('"%s"' % n for n in plain)))
    open(os.path.join(R, 'lean', 'R%d.lean' % k), 'w', encoding='utf-8', newline='\n').write('\n'.join(lines) + '\n')
root = []
for s, m, ns in rows:
    d = os.path.join(R, 'isa', s)
    os.makedirs(d, exist_ok=True)
    thy = '''theory %s
  imports CIC_Port.CIC_Module
begin
text \\<open>The declarations of %s that did not check on the side in the chain, in a cone of
  their own: the base trusted, they themselves checked on the side, one at a time.\\<close>
declare [[lean_trust = true]]
lean_module "%s/sexp/%s.base.sexp"
declare [[lean_trust = false, lean_skip_proofs = true, lean_side_proofs = true, lean_keep_all = true,
  lean_search = false, lean_certify_futures = 8, lean_plan_dir = "%s",
  lean_module_log = "%s/cone.log"]]
lean_module "%s/sexp/%s.target.sexp"
end
''' % (s, m, cyg(R), m, cyg(d), cyg(d), cyg(R), m)
    open(os.path.join(d, s + '.thy'), 'w', encoding='utf-8', newline='\n').write(thy)
    root.append('session %s in "%s" = CIC_Port +\n  description "%s"\n  options [timeout = 3600]\n  theories %s\n' % (s, s, m, s))
open(os.path.join(R, 'isa', 'ROOT'), 'w', encoding='utf-8', newline='\n').write('\n'.join(root))
print(len(rows), 'cones,', sum(len(ns) for _, _, ns in rows), 'declarations ->', R)
