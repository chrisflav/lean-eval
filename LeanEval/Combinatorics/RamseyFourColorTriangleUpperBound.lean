import TauCeti.Combinatorics.Ramsey.Basic
import EvalTools.Markers

namespace LeanEval.Combinatorics.RamseyFourColorTriangleUpperBound

/-!
# Fettes–Kramer–Radziszowski Upper Bound for `R(3, 3, 3, 3)`

The four-colour classical triangle Ramsey number `R(3, 3, 3, 3)` satisfies `R(3, 3, 3, 3) ≤ 62`:
every four-colouring of the edges of the complete graph `K₆₂` contains a monochromatic triangle
(`3`-clique) in one of the four colours.

Combined with F. R. K. Chung's 1973 construction of a triangle-free `4`-edge-colouring of `K₅₀`
(`R(3, 3, 3, 3) ≥ 51`), this places the exact value in the range `51 ≤ R(3, 3, 3, 3) ≤ 62`.
Proved by S. E. Fettes, R. L. Kramer, and S. P. Radziszowski (2004, *Ars Combinatoria* 72, 41–63).

The statement uses `TauCeti.ramseyNumber` directly from `TauCeti.Combinatorics.Ramsey.Basic`, with
no local helper definitions.
-/

/-- **Fettes–Kramer–Radziszowski upper bound for `R(3, 3, 3, 3)`** (S. E. Fettes, R. L. Kramer, and
S. P. Radziszowski, 2004, *Ars Combinatoria* 72, 41–63): `R(3, 3, 3, 3) ≤ 62`. -/
@[eval_problem]
theorem ramseyNumber_four_three_le : TauCeti.ramseyNumber (fun _ : Fin 4 ↦ 3) ≤ 62 := by
  sorry

end LeanEval.Combinatorics.RamseyFourColorTriangleUpperBound
