import TauCeti.Combinatorics.Ramsey.Basic
import EvalTools.Markers

namespace LeanEval.Combinatorics.RamseyFourFiveUpperBound

/-!
# McKay–Radziszowski Upper Bound for `R(4, 5)`

The two-colour classical clique Ramsey number `R(4, 5)` satisfies `R(4, 5) ≤ 25`: every
two-colouring of the edges of the complete graph `K₂₅` contains either a monochromatic `4`-clique
in colour `0` or a monochromatic `5`-clique in colour `1` (equivalently, every simple graph on `25`
vertices has either an independent set of size `4` or a clique of size `5`).

Combined with Kalbfleisch's 1965 construction of a `24`-vertex `(4, 5)`-Ramsey graph
(`R(4, 5) ≥ 25`), this establishes the exact value `R(4, 5) = 25`. Proved by B. D. McKay and
S. P. Radziszowski (1995, *Journal of Graph Theory* 19(3), 309–322).

The statement uses `TauCeti.ramseyNumber` directly from `TauCeti.Combinatorics.Ramsey.Basic`, with
no local helper definitions.
-/

/-- **McKay–Radziszowski upper bound for `R(4, 5)`** (B. D. McKay and S. P. Radziszowski, 1995,
*J. Graph Theory* 19(3), 309–322): `R(4, 5) ≤ 25`. -/
@[eval_problem]
theorem ramseyNumber_four_five_le : TauCeti.ramseyNumber ![4, 5] ≤ 25 := by
  sorry

end LeanEval.Combinatorics.RamseyFourFiveUpperBound
