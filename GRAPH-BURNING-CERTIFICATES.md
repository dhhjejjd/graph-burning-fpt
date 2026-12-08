# Exact certificate components for graph burning

This supplement contains the Lean dependency closure of the rational
range checker, a bounded-support rational infeasibility certificate, and
the integer objective interval and split rules developed after the
main repository's round-66 snapshot. The current root modules are
ExecutableSlice, EffectiveFarkas, IntegerSliceInterval and IntegerSliceSplit.

- The rational range comes from checked candidates and is not asserted to
  equal an integer range.
- EffectiveFarkas searches supports of at most d+1 input inequalities in
  dimension d. It applies to rational infeasibility, not integer-only
  infeasibility.
- IntegerSliceSplit certifies the canonical split when a checked rational
  objective interval contains no integer. If the integer interval is
  nonempty, that fact alone does not assert a feasible integer solution.

The archive contains sources only, with local module names preserved.
The proof scripts target Lean 4.33.1 and the Mathlib revision in the
included lakefile. Successful checks of these components do not assert
an unconditional end-to-end running time for graph burning, settle all
integer infeasibility cases, or remove hypotheses in the main paper.
