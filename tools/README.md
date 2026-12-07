# tools

Scripts for working on the chain and its exports (they name D:\Code\grh-lean, where the data is):

- `split_session.py N SUFFIX MODULE`: split chain session N at a module; the modules before it
  become session N<SUFFIX> with a heap of its own, N keeps the rest on top of it.
- `cmp_exports.py`: declarations of two exports compared by content (theorems by statement only).
- `show_decl.py`, `binders.py`, `diff_decl.py`: a declaration of an export file as a term, the
  binders of its statement, the first structural difference of a declaration between two files.
