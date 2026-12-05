import Mathlib
import EvalTools.Markers

namespace LeanEval.Geometry.SoberonStrauszToleratedTverberg

/-!
# The Soberón–Strausz Tolerated Tverberg Theorem

This file formalizes the tolerated Tverberg theorem of Pablo Soberón and Ricardo Strausz
(*A generalisation of Tverberg's theorem*, Discrete & Computational Geometry 47 (2012),
no. 3, 455–460, Theorem 1): for every dimension `d ≥ 1`, every `r ≥ 2`, and every
tolerance `t : ℕ`, any finite set `X ⊆ ℝ^d` of at least `(r - 1) * (t + 1) * (d + 1) + 1`
points admits a `t`-tolerant `r`-partition, i.e., a partition of `X` into `r` pairwise
disjoint subsets whose convex hulls continue to share a common point even after the
removal of any subset `Y ⊆ X` of cardinality at most `t`.
-/

open Function

/-- A family `A : Fin r → Finset E` is a `t`-tolerant `r`-partition of a finite set
`X : Finset E` if the parts `A i` are pairwise disjoint, cover `X`, and for every subset
`Y ⊆ X` of cardinality at most `t`, the convex hulls of the remaining parts
`(A i : Set E) \ (Y : Set E)` have nonempty intersection. -/
def IsTolerantPartition {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (X : Finset E) (A : Fin r → Finset E) (t : ℕ) : Prop :=
  Pairwise (Disjoint on A) ∧
    (∀ x : E, x ∈ X ↔ ∃ i : Fin r, x ∈ A i) ∧
    ∀ Y ⊆ X, Y.card ≤ t →
      (⋂ i : Fin r, convexHull ℝ ((A i : Set E) \ (Y : Set E))).Nonempty

/-- A finite set `X : Finset E` admits a `t`-tolerant `r`-partition if there exists a family
`A : Fin r → Finset E` satisfying `IsTolerantPartition X A t`. -/
def HasTolerantPartition {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Finset E) (r t : ℕ) : Prop :=
  ∃ A : Fin r → Finset E, IsTolerantPartition X A t

/-- **Soberón–Strausz Tolerated Tverberg Theorem** (P. Soberón and R. Strausz,
*A generalisation of Tverberg's theorem*, Discrete & Computational Geometry 47 (2012),
no. 3, 455–460, Theorem 1): for every dimension `1 ≤ d`, every `2 ≤ r`, and every
tolerance `t : ℕ`, every finite subset `X : Finset (EuclideanSpace ℝ (Fin d))` with
`(r - 1) * (t + 1) * (d + 1) + 1 ≤ X.card` admits a `t`-tolerant `r`-partition. -/
@[eval_problem]
theorem soberon_strausz_tolerated_tverberg {d r t : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : (r - 1) * (t + 1) * (d + 1) + 1 ≤ X.card) :
    HasTolerantPartition X r t := by
  sorry

end LeanEval.Geometry.SoberonStrauszToleratedTverberg
