# Status at pause (2026-11-27)

Written by the coordinating session after inspecting the disk and the PIDE session `grh`.
Ten agents were launched; one finished, six were cut off by the account usage limit (no wind-down, no
notes of their own), three had not reported when this was written.

All theories on disk check without errors except `New/Exchange/LValue_Ratio.thy` (see below).
Nothing is committed.

| Component | Agent | Lean files | Theories on disk | State |
|-|-|-|-|-|
| Top (Statements, Main, New/Main) | coordinator | 3 | GRH_Statements, GRH, New_Main | checks; `star_inequality` still missing |
| Lib/Analytic (+ chiK lemmas) | finished | 5 (+1 part) | 6 + Quad_Twist_Lemmas | complete, 42 decls, no placeholders; notes/Lib_Analytic.md |
| New/Endgame PrimeError, OneSidedCriterion | coordinator | 2 of 4 | Prime_Error, One_Sided_Criterion | checks |
| New/Data | cut off | 7 | Parameters, Admissible_Data, Number_Field_Prereqs, Different, Data_All | Different.lean ported; rest of AdmissibleData, ChosenPlaceLevels, DataExist, Magnitudes, Weights, WeilDataOfE not started |
| New/Endgame ShortAndEnough, LongForms | cut off | 2 | Endgame_All only | not started |
| New/Heights | cut off | 2 | Heights, One_Determinant, Heights_All | both files present |
| New/Trace | cut off | 4 | Bad_Share | 1 of 4 |
| New/Core | cut off | 2 | Module_Index, Class_Count_Bound | both present, no aggregator |
| New/Forms, GaloisRep, Weil, SiegelWeil, Patching | cut off | 7 | none | not started |
| New/Exchange | cut off | 31 | Exchange_Prereqs, Grid_Parameters, Steep_Parameters, LValue_Ratio | 3 check; LValue_Ratio has 5 errors: `aut_char` and `res_char` are placeholder types without a group structure, so `^`, `inverse`, `1` on them do not typecheck |
| New/Filling | cut off | 31 | Filling_Prereqs, Eichler_Flag | 1 of 31 |
| New/Lift | cut off | 8 | Lift_Prereqs, Exponent_Lattices, Hodge_Expansion | 2 of 8 |
| New/Curve, New/Columns | cut off | 19 | none | not started (so `jet_conjugate_const` is still a placeholder) |
| New/Rows | cut off | 19 | Rows_Prereqs, Row_Volume | 1 of 19 |
| New/Seesaw, TwistedHecke | not reported | 29 | Seesaw_Prereqs | prerequisites only |
| New/Selmer | not reported | 32 | Selmer_Prereqs, Selmer_Placeholders | prerequisites only |
| New/RealPlace, DiscreteSeries | not reported | 23 | 4 + 4 | several files each |
| rest of src/Lib | unassigned | ~570 | none | |

## Fixes made by the coordinator after the cut-off
- `New/Filling/Filling_Prereqs.thy`: `\<sqinter>` (HOL-Algebra structure syntax) replaced by `inf` in `lsc_at_within`.
- `New/Exchange/LValue_Ratio.thy`: bound variable `n` renamed `e` (it clashed with the locale constant
  `n` of `grh_data`). The remaining errors there need a design decision by whoever resumes Exchange.
- PORTING.md: new section on locale constants shadowing variable names.

## Known cross-cutting issues for the unification pass
- Placeholder counts are high where agents got furthest (Lift: 18 typedecl / ~80 consts; Rows, Seesaw,
  Exchange similar), with many DUPLICATE-OF marks. Shared notions (automorphic characters, finite places
  of E, adeles, unitary groups) are declared separately per folder and must be merged into one theory.
- Only Lib_Analytic has a notes file; the cut-off agents' placeholder lists exist only in their theories.
- Unverified against Lean (the Lean MCP was down while the first agent ran): hand-inferred binder types in
  `eventually_mul_norm_deriv_entireL_lt` and `poisson_summation_gaussianMonomial`; `entire_L` vs Mathlib's
  `LFunctionTrivChar₁`; the type of `r` in `lambda_sum`.
- A scratch theory of the RealPlace agent (`RPB_Scratch.thy` in the session scratchpad) is loaded in the
  session with errors; it is not part of the repository.
