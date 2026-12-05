import TauCeti.Combinatorics.Ramsey.Basic
import EvalTools.Markers

namespace LeanEval.Combinatorics.RamseyThreeThreeFourUpperBound

/-!
# Codish–Frank–Itzhakov–Miller Upper Bound for `R(3, 3, 4)`

The three-colour classical clique Ramsey number `R(3, 3, 4)` satisfies `R(3, 3, 4) ≤ 30`: every
three-colouring of the edges of the complete graph `K₃₀` contains a monochromatic `3`-clique in
colour `0`, a monochromatic `3`-clique in colour `1`, or a monochromatic `4`-clique in colour `2`.

Combined with Kalbfleisch's 1966 lower-bound construction (`R(3, 3, 4) ≥ 30`), this establishes the
exact value `R(3, 3, 4) = 30` (equivalently `R(4, 3, 3) = 30` by colour-permutation symmetry).
Proved by M. Codish, M. Frank, A. Itzhakov, and A. Miller (2016, *Constraints* 21(3), 375–393).

The statement uses `TauCeti.ramseyNumber` directly from `TauCeti.Combinatorics.Ramsey.Basic`, with
no local helper definitions.
-/

/-- **Codish–Frank–Itzhakov–Miller upper bound for `R(3, 3, 4)`** (M. Codish, M. Frank,
A. Itzhakov, and A. Miller, 2016, *Constraints* 21(3), 375–393): `R(3, 3, 4) ≤ 30`. -/
@[eval_problem]
theorem ramseyNumber_three_three_four_le : TauCeti.ramseyNumber ![3, 3, 4] ≤ 30 := by
  sorry

end LeanEval.Combinatorics.RamseyThreeThreeFourUpperBound
