# Split chain session N at a module: the modules before it go into a new session N<suffix> (in
# part<N><suffix>, theory GRH_Chain_T<N><suffix>, on N's parent), N keeps its name and the rest, on
# the new session; later sessions are unchanged.
#   python -I split_session.py N SUFFIX MODULE      (MODULE: the first module that stays in N)
import os, sys, re
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'chain_p'))
N, suf, first_mod = sys.argv[1], sys.argv[2], sys.argv[3]
sess, newsess = f'GRH_Chain_{N}', f'GRH_Chain_{N}{suf}'
part, newpart = f'part{N}', f'part{N}{suf}'
thyname, newthy = f'GRH_Chain_T{N}', f'GRH_Chain_T{N}{suf}'
p = f'{part}/{thyname}.thy'
t = open(p, encoding='utf-8', newline='').read()
nl = '\r\n' if '\r\n' in t else '\n'
lines = t.split(nl)
assert lines[0] == f'theory {thyname}', lines[0]
first = next(i for i, l in enumerate(lines) if l.startswith('lean_module'))
cut = next(i for i, l in enumerate(lines) if l.startswith('lean_module') and f'/{first_mod}.sexp' in l)
end = max(i for i, l in enumerate(lines) if l.strip() == 'end')
head, mods_a, mods_b = lines[:first], lines[first:cut], lines[cut:end]
imp = lines[1]
assert imp.strip().startswith('imports '), imp
# declare lines among the modules (changes of settings between modules) carry over: the rest gets
# the last ones seen in the prefix, by repeating every declare of the prefix before its modules
decls_a = [l for l in mods_a if not l.startswith('lean_module')]
os.makedirs(newpart, exist_ok=True)
open(f'{newpart}/{newthy}.thy', 'w', encoding='utf-8', newline='').write(
    nl.join([f'theory {newthy}'] + head[1:] + mods_a + ['', 'end', '']))
open(p, 'w', encoding='utf-8', newline='').write(
    nl.join([head[0], f'  imports {newsess}.{newthy}'] + head[2:] + decls_a + mods_b + ['end', '']))
r = open('ROOT', encoding='utf-8', newline='').read()
m = re.search(rf'session {sess} in "{part}" = (\S+) \+', r)
assert m, 'session not found'
i = m.start(); j = r.find('\nsession ', i + 1); j = len(r) if j < 0 else j + 1
block = r[i:j]
block_a = block.replace(f'session {sess} in "{part}"', f'session {newsess} in "{newpart}"') \
               .replace(thyname, newthy)
block_b = block.replace(f'= {m.group(1)} +', f'= {newsess} +')
open('ROOT', 'w', encoding='utf-8', newline='').write(r[:i] + block_a + block_b + r[j:])
print(len([l for l in mods_a if l.startswith('lean_module')]), 'modules in', newsess, ';',
      len([l for l in mods_b if l.startswith('lean_module')]), 'in', sess, '; declares carried over:', len(decls_a))
