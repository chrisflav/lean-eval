import Mathlib.Algebra.Algebra.StrictPositivity
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import EvalTools.Markers

namespace LeanEval.Analysis.LarsonNestFactorization

/-!
# Larson's Nest Factorization Dichotomy

D. R. Larson (*"Nest algebras and similarity transformations"*, *Ann. of Math.* (2) **121** (1985),
no. 2, 409–427, Theorem 4.7; see also D. R. Pitts, *"Factorization problems for nests:
Factorization methods and characterizations of the universal factorization property"*,
*J. Funct. Anal.* **79** (1988), no. 1, 57–90, and K. R. Davidson, *Nest Algebras: Triangular Forms
for Operator Algebras on Hilbert Space*, Pitman Research Notes in Mathematics **191**, 1988,
Theorem 14.16) proved that on a separable complex Hilbert space `H`, the nest algebra
`nestAlgebra L` of a nest `L` of closed subspaces has exact (universal) factorization in
`H →L[ℂ] H`—meaning every strictly positive bounded operator `x` factors as `star a * a = x` with
`a` invertible in `nestAlgebra L`—if and only if `L` is countable.
-/

section Definitions

/-- A **nest** on a complex Hilbert space `H` is a totally ordered set of closed subspaces
containing `⊥` and `⊤` and closed under arbitrary closed linear spans (`sSup`) and intersections
(`sInf`). On a complete Hilbert space, every such complete chain of closed subspaces is
automatically closed in the strong operator topology. -/
def IsNest {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : Set (ClosedSubmodule ℂ H)) : Prop :=
  ⊥ ∈ L ∧ ⊤ ∈ L ∧ (∀ S ⊆ L, sSup S ∈ L) ∧ (∀ S ⊆ L, sInf S ∈ L) ∧ IsChain (· ≤ ·) L

/-- The **nest algebra** (invariant-subspace algebra) `nestAlgebra L` consisting of all bounded
linear operators on `H` leaving every closed subspace `P ∈ L` invariant. -/
def nestAlgebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : Set (ClosedSubmodule ℂ H)) : Subalgebra ℂ (H →L[ℂ] H) where
  carrier := {T : H →L[ℂ] H | ∀ P ∈ L, ∀ x ∈ P, T x ∈ P}
  mul_mem' hS hT P hP _ hx := hS P hP _ (hT P hP _ hx)
  one_mem' _ _ _ hx := hx
  add_mem' hS hT P hP x hx := add_mem (hS P hP x hx) (hT P hP x hx)
  zero_mem' P _ _ _ := zero_mem P
  algebraMap_mem' c P _ _ hx := by
    simpa only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] using
      SMulMemClass.smul_mem c hx

/-- Given a subset `A` of a monoid `M`, `invIn A` is the set of elements of `A` that are
invertible inside `A`: `{a ∈ A | ∃ b ∈ A, a * b = 1 ∧ b * a = 1}`. -/
def invIn {M : Type*} [Monoid M] (A : Set M) : Set M :=
  {a ∈ A | ∃ b ∈ A, a * b = 1 ∧ b * a = 1}

/-- A subset `A` of an ordered monoid `M` with `0` and `star` has **exact factorization** in `M`
if every strictly positive element `x` (i.e., `0 ≤ x` and `IsUnit x`) factors as `star a * a = x`
for some `a ∈ invIn A`. -/
def HasFactorization {M : Type*} [LE M] [Monoid M] [Zero M] [Star M] (A : Set M) : Prop :=
  ∀ x : M, IsStrictlyPositive x → ∃ a ∈ invIn A, star a * a = x

end Definitions

/-- **Larson's Nest Factorization Dichotomy** (D. R. Larson, *"Nest algebras and similarity
transformations"*, *Ann. of Math.* (2) **121** (1985), no. 2, 409–427, Theorem 4.7; D. R. Pitts,
*"Factorization problems for nests: Factorization methods and characterizations of the universal
factorization property"*, *J. Funct. Anal.* **79** (1988), no. 1, 57–90; K. R. Davidson, *Nest
Algebras: Triangular Forms for Operator Algebras on Hilbert Space*, Pitman Research Notes in
Mathematics **191**, 1988, Theorem 14.16): on a separable complete complex Hilbert space `H`, the
nest algebra `nestAlgebra L` of a nest `L` of closed subspaces has exact factorization in
`H →L[ℂ] H` if and only if `L` is countable. -/
@[eval_problem]
theorem larson_hasFactorization_nestAlgebra_iff_countable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {L : Set (ClosedSubmodule ℂ H)}
    (hL : IsNest L) :
    HasFactorization (nestAlgebra L : Set (H →L[ℂ] H)) ↔ L.Countable := by
  sorry

end LeanEval.Analysis.LarsonNestFactorization
