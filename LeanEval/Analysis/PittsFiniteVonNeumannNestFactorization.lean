import Mathlib.Algebra.Algebra.StrictPositivity
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Finite
import TauCeti.Analysis.VonNeumannAlgebra.Projection.Basic
import EvalTools.Markers

namespace LeanEval.Analysis.PittsFiniteVonNeumannNestFactorization

/-!
# Pitts's Nest Factorization Theorem in Finite von Neumann Algebras

D. R. Pitts (*"Factorization problems for nests: Factorization methods and characterizations of the
universal factorization property"*, *J. Funct. Anal.* **79** (1988), no. 1, 57–90, Corollary 5.11;
cf. W. B. Arveson, *"Analyticity in operator algebras"*, *Amer. J. Math.* **89** (1967), no. 3,
578–642, Theorem 4.2.1) proved that for every finite concrete von Neumann algebra `M ⊆ B(H)` on a
separable complex Hilbert space `H` and every totally ordered chain `E` of orthogonal projections
in `M`, the nest subalgebra `Alg_M(E) = {a ∈ M : ∀ p ∈ E, (1 - p) a p = 0}` has exact
factorization in `M`: every strictly positive operator `x ∈ M_+⁻¹` admits a factorization
`x = a* a` with `a, a⁻¹ ∈ Alg_M(E)`.
-/

section Definitions

/-- Given a subset `A` of a monoid `M`, `invIn A` is the set of elements of `A` that are invertible
within `A`: `{a ∈ A | ∃ b ∈ A, a * b = 1 ∧ b * a = 1}`. -/
def invIn {M : Type*} [Monoid M] (A : Set M) : Set M :=
  {a ∈ A | ∃ b ∈ A, a * b = 1 ∧ b * a = 1}

/-- A subset `A` of an ordered monoid `M` with `0` and `star` **has exact factorization** in `M`
if every strictly positive element `x : M` (`0 ≤ x ∧ IsUnit x`) factors as `star a * a = x` with
`a ∈ invIn A`. -/
def HasFactorization {M : Type*} [LE M] [Monoid M] [Zero M] [Star M] (A : Set M) : Prop :=
  ∀ x : M, IsStrictlyPositive x → ∃ a ∈ invIn A, star a * a = x

/-- The **invariant-projection subalgebra** (nest subalgebra when `E` is a chain) of a concrete
von Neumann algebra `M ⊆ B(H)` determined by a set of projections `E : Set M.Projection`:
`Alg_M(E) = {a ∈ M : ∀ p ∈ E, (1 - p) a p = 0}`. -/
def invProjAlg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (E : Set M.Projection) : Subalgebra ℂ M where
  carrier := {a : M | ∀ p ∈ E, (1 - (p : H →L[ℂ] H)) * (a : H →L[ℂ] H) * (p : H →L[ℂ] H) = 0}
  mul_mem' {a b} ha hb p hp := by
    have hbp : (b : H →L[ℂ] H) * p = p * (b : H →L[ℂ] H) * p := by
      have h := hb p hp
      rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h
      exact h
    change (1 - (p : H →L[ℂ] H)) * ((a : H →L[ℂ] H) * b) * p = 0
    calc (1 - (p : H →L[ℂ] H)) * ((a : H →L[ℂ] H) * b) * p
        = (1 - (p : H →L[ℂ] H)) * a * ((b : H →L[ℂ] H) * p) := by simp only [mul_assoc]
      _ = (1 - (p : H →L[ℂ] H)) * a * (p * (b : H →L[ℂ] H) * p) := by rw [hbp]
      _ = ((1 - (p : H →L[ℂ] H)) * a * p) * b * p := by simp only [mul_assoc]
      _ = 0 := by rw [ha p hp, zero_mul, zero_mul]
  one_mem' p _ := by
    change (1 - (p : H →L[ℂ] H)) * 1 * p = 0
    rw [mul_one, sub_mul, one_mul, p.mul_self, sub_self]
  add_mem' {a b} ha hb p hp := by
    change (1 - (p : H →L[ℂ] H)) * ((a : H →L[ℂ] H) + b) * p = 0
    rw [mul_add, add_mul, ha p hp, hb p hp, add_zero]
  zero_mem' p _ := by
    change (1 - (p : H →L[ℂ] H)) * 0 * p = 0
    simp
  algebraMap_mem' c p _ := by
    change (1 - (p : H →L[ℂ] H)) * (c • (1 : H →L[ℂ] H)) * p = 0
    rw [mul_smul_comm, smul_mul_assoc, mul_one, sub_mul, one_mul, p.mul_self, sub_self, smul_zero]

end Definitions

/-- **Pitts's Nest Factorization Theorem in Finite von Neumann Algebras**
(D. R. Pitts, *"Factorization problems for nests: Factorization methods and characterizations of
the universal factorization property"*, *J. Funct. Anal.* **79** (1988), no. 1, 57–90,
DOI `10.1016/0022-1236(88)90030-4`, Corollary 5.11; cf. W. B. Arveson, *"Analyticity in operator
algebras"*, *Amer. J. Math.* **89** (1967), no. 3, 578–642, DOI `10.2307/2373237`,
Theorem 4.2.1):

For any finite concrete von Neumann algebra `M : VonNeumannAlgebra H` on a separable complete
complex Hilbert space `H` and any totally ordered chain `E : Set M.Projection` of orthogonal
projections in `M`, the nest subalgebra `invProjAlg M E` has exact factorization in `M`. -/
@[eval_problem]
theorem pitts_hasFactorization_invProjAlg_of_isFinite
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : VonNeumannAlgebra H}
    (hfin : M.IsFinite) {E : Set M.Projection} (hchain : IsChain (· ≤ ·) E) :
    HasFactorization (invProjAlg M E : Set M) := by
  sorry

end LeanEval.Analysis.PittsFiniteVonNeumannNestFactorization
