import Mathlib.Algebra.CharP.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import EvalTools.Markers

/-!
# Murphy–Petridis–Pham–Rudnev–Stevens Arbitrary-Field Isosceles Triple Bound

This file formalizes the arbitrary-field upper bound on planar non-isotropic isosceles triples due
to Brendan Murphy, Giorgis Petridis, Thang Pham, Misha Rudnev, and Sophie Stevens,
*On the pinned distances problem in positive characteristic*, J. London Math. Soc. (2) **105**
(2022), no. 1, 469–499 (Theorem 4; DOI `10.1112/jlms.12524`).

For an arbitrary field `F` and a finite point set `E ⊆ F × F`, let
`nonIsotropicIsoscelesTriples E` denote the set of ordered triples `(a, b, c) ∈ E³` whose squared
Euclidean distances `(a.1 - b.1)² + (a.2 - b.2)²` and `(a.1 - c.1)² + (a.2 - c.2)²` are equal and
whose base `b - c` is non-isotropic, i.e., `(b.1 - c.1)² + (b.2 - c.2)² ≠ 0`.

The theorem asserts that there exists an absolute constant `K > 0` such that for every field `F`
and every finite subset `E ⊆ F × F` satisfying `|E| ≤ (ringChar F)^(4/3)` whenever
`ringChar F ≠ 0` (with no cardinality restriction in characteristic `0`),
`|nonIsotropicIsoscelesTriples E| ≤ K * |E|^(7/3)`.

Both the non-isotropic base condition and the positive-characteristic cardinality threshold are
essential: over fields with `√(-1)` a single isotropic line has `|E|³` degenerate triples with
isotropic bases, and over prime fields `ZMod p` the full plane `E = (ZMod p)²` has size
`p² > p^(4/3)` and determines `≫ p⁵ = |E|^(5/2)` non-isotropic isosceles triples.
-/

namespace LeanEval.Combinatorics.ArbitraryFieldIsoscelesTriples

universe u

/-- Planar squared Euclidean distance `(x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2` on `F × F`. -/
def planarDistSq {F : Type*} [Ring F] (x y : F × F) : F :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

/-- Ordered non-isotropic isosceles triples `(a, b, c) ∈ E ×ˢ E ×ˢ E` satisfying
`planarDistSq a b = planarDistSq a c` and `planarDistSq b c ≠ 0`. -/
noncomputable def nonIsotropicIsoscelesTriples {F : Type*} [Ring F]
    (E : Finset (F × F)) : Finset ((F × F) × (F × F) × (F × F)) :=
  let _ := Classical.decEq F
  (E ×ˢ E ×ˢ E).filter fun t ↦
    planarDistSq t.1 t.2.1 = planarDistSq t.1 t.2.2 ∧ planarDistSq t.2.1 t.2.2 ≠ 0

/-- **Murphy–Petridis–Pham–Rudnev–Stevens (2022, Theorem 4, arbitrary-field bound).**
There exists an absolute constant `K > 0` such that for every field `F` and every finite point set
`E ⊆ F × F` satisfying `|E| ≤ (ringChar F) ^ (4 / 3)` whenever `ringChar F ≠ 0`, the number of
ordered non-isotropic isosceles triples in `E` satisfies
`|nonIsotropicIsoscelesTriples E| ≤ K * |E| ^ (7 / 3)`. -/
@[eval_problem]
theorem murphy_isoscelesTriples_arbitrary_field :
    ∃ K : ℝ, 0 < K ∧
      ∀ (F : Type u) [Field F] (E : Finset (F × F)),
        (ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ)) →
          ((nonIsotropicIsoscelesTriples E).card : ℝ) ≤ K * (E.card : ℝ) ^ (7 / 3 : ℝ) := by
  sorry

end LeanEval.Combinatorics.ArbitraryFieldIsoscelesTriples
