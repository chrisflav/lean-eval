import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import EvalTools.Markers

/-!
# Dimension-16 Kissing Number Upper Bound (Machado–de Oliveira Filho)

The `d`-dimensional Euclidean kissing number `τ_d` is the maximum number of non-overlapping unit
spheres in `ℝ^d` that can simultaneously touch a central unit sphere. Equivalently, `τ_d` is the
maximum cardinality of a finite set `S ⊆ ℝ^d` of points at distance `2` from the origin with
pairwise distances at least `2`.

F. C. Machado and F. M. de Oliveira Filho (2018) proved that `τ_16 ≤ 7332` by exploiting
polynomial symmetry in the Bachoc–Vallentin three-point semidefinite programming bound and
producing verified rational positive-semidefinite block certificates.

## References

- F. C. Machado and F. M. de Oliveira Filho, *Improving the Semidefinite Programming Bound for the
  Kissing Number by Exploiting Polynomial Symmetry*, Experimental Mathematics **27** (2018), no. 3,
  362–369, `doi:10.1080/10586458.2017.1286273`.
- C. Bachoc and F. Vallentin, *New upper bounds for kissing numbers from semidefinite programming*,
  J. Amer. Math. Soc. **21** (2008), no. 3, 909–924, `doi:10.1090/S0894-0347-07-00589-9`.
-/

namespace LeanEval.Geometry.MachadoOliveiraFilhoKissingSixteen

/-- `S` is a radius-`r` sphere packing if `0 < r` and distinct points have distance at least
`2 * r`. -/
def IsSpherePacking {E : Type*} [PseudoMetricSpace E] (r : ℝ) (S : Set E) : Prop :=
  0 < r ∧ S.Pairwise fun x y ↦ 2 * r ≤ dist x y

/-- `S` is a radius-`r` kissing configuration around `x` if it is a radius-`r` sphere packing
whose centers all lie at distance `2 * r` from `x`. -/
def IsKissingConfiguration {E : Type*} [PseudoMetricSpace E] (r : ℝ) (x : E) (S : Set E) : Prop :=
  IsSpherePacking r S ∧ ∀ y ∈ S, dist x y = 2 * r

/-- The `d`-dimensional Euclidean kissing number `τ_d`: the maximum cardinality of a finite
unit-radius kissing configuration around `0` in `ℝ^d`. Every kissing configuration in `ℝ^d` has
cardinality at most `3 ^ d` by a standard volume-packing argument, so the set of cardinalities is
nonempty (via `∅`) and bounded above, and `sSup` attains the genuine maximum. -/
noncomputable def kissingNumber (d : ℕ) : ℕ :=
  sSup { n : ℕ | ∃ S : Set (EuclideanSpace ℝ (Fin d)),
    S.Finite ∧ S.ncard = n ∧ IsKissingConfiguration 1 0 S }

/-- **Machado–de Oliveira Filho (2018) dimension-16 kissing number upper bound**:
`kissingNumber 16 ≤ 7332`, proved via symmetry-reduced Bachoc–Vallentin three-point semidefinite
programming and verified rational positive-semidefinite block certificates
(F. C. Machado and F. M. de Oliveira Filho, *Experimental Mathematics* **27** (2018), no. 3,
362–369, `doi:10.1080/10586458.2017.1286273`). -/
@[eval_problem]
theorem machadoOliveiraFilho_kissingNumber_sixteen_le : kissingNumber 16 ≤ 7332 := by
  sorry

end LeanEval.Geometry.MachadoOliveiraFilhoKissingSixteen
