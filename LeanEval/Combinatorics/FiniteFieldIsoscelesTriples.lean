import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Defs
import EvalTools.Markers

/-!
# Murphy–Petridis–Pham–Rudnev–Stevens Nonzero-Distance Isosceles Triple Bound

This file formalizes the prime-field upper bound on planar nonzero-distance isosceles triples due
to Brendan Murphy, Giorgis Petridis, Thang Pham, Misha Rudnev, and Sophie Stevens,
*On the pinned distances problem in positive characteristic*, J. London Math. Soc. (2) **105**
(2022), no. 1, 469–499 (Theorem 4; DOI `10.1112/jlms.12524`).

For a finite field `F` of prime cardinality and a point set `Z ⊆ F × F`, let
`nonzeroIsoscelesTriples Z` denote the set of ordered triples `(a, b, c) ∈ Z³` whose squared
Euclidean distances `(a.1 - b.1)² + (a.2 - b.2)²` and `(a.1 - c.1)² + (a.2 - c.2)²` are equal
and nonzero. The theorem asserts that there is an absolute constant `C > 0` such that
`|nonzeroIsoscelesTriples Z| ≤ C * (|Z|³ / |F| + |F|^(2/3) * |Z|^(5/3) + |F|^(1/4) * |Z|²)`.

Both the prime-cardinality hypothesis and the nonzero-distance restriction are essential: over
quadratic extensions `GF(p²)` (`p ≡ 3 (mod 4)`) the subplane `GF(p)²` violates the bound, and
over prime fields with `p ≡ 1 (mod 4)` unions of parallel isotropic lines violate the analogous
bound for unrestricted isosceles triples.
-/

namespace LeanEval.Combinatorics.FiniteFieldIsoscelesTriples

universe u

/-- Planar squared Euclidean distance `(x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2` on `F × F`. -/
def planarDistSq {F : Type*} [Ring F] (x y : F × F) : F :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

/-- Ordered triples `(a, b, c) ∈ Z ×ˢ Z ×ˢ Z` satisfying
`planarDistSq a b = planarDistSq a c ≠ 0`. -/
noncomputable def nonzeroIsoscelesTriples {F : Type*} [Ring F]
    (Z : Finset (F × F)) : Finset ((F × F) × (F × F) × (F × F)) :=
  let _ := Classical.decEq F
  (Z ×ˢ Z ×ˢ Z).filter fun t ↦
    planarDistSq t.1 t.2.1 = planarDistSq t.1 t.2.2 ∧ planarDistSq t.1 t.2.1 ≠ 0

/-- **Murphy–Petridis–Pham–Rudnev–Stevens (2022, Theorem 4).**
There exists an absolute constant `C > 0` such that for every finite field `F` of prime
cardinality and every finite point set `Z ⊆ F × F`, the number of ordered nonzero-distance
isosceles triples in `Z` satisfies
`|nonzeroIsoscelesTriples Z| ≤ C * (|Z| ^ 3 / |F| + |F| ^ (2 / 3) * |Z| ^ (5 / 3) + |F| ^ (1 / 4) * |Z| ^ 2)`. -/
@[eval_problem]
theorem murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F],
        Nat.Prime (Fintype.card F) →
          ∀ (Z : Finset (F × F)),
            ((nonzeroIsoscelesTriples Z).card : ℝ) ≤
              C * ((Z.card : ℝ) ^ 3 / (Fintype.card F : ℝ) +
                (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) * (Z.card : ℝ) ^ (5 / 3 : ℝ) +
                (Fintype.card F : ℝ) ^ (1 / 4 : ℝ) * (Z.card : ℝ) ^ 2) := by
  sorry

end LeanEval.Combinatorics.FiniteFieldIsoscelesTriples
