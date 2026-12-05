import Mathlib.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Finite
import TauCeti.Analysis.VonNeumannAlgebra.Lattice
import TauCeti.Analysis.VonNeumannAlgebra.Projection.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Projection.Equivalence
import EvalTools.Markers

namespace LeanEval.Analysis.KadisonRingroseCenterValuedTrace

/-!
# Existence, Uniqueness, and Projection Comparison for the Center-Valued Trace

R. V. Kadison and J. R. Ringrose (*Fundamentals of the Theory of Operator Algebras*, Vol. II,
Academic Press / AMS, 1986/1997, Theorems 8.2.8, 8.4.3, and 8.4.4; building on F. J. Murray and
J. von Neumann, *On Rings of Operators*, Ann. of Math. **37** (1936), 116–229, and *On Rings of
Operators. II*, Trans. Amer. Math. Soc. **41** (1937), 208–248) proved that every finite concrete
von Neumann algebra `M ⊆ B(H)` admits a unique normal faithful center-valued trace
`τ : M →ₗ[ℂ] Z(M)` onto its center `Z(M) = M ⊓ M'`, and that two projections `p, q ∈ M` are
Murray–von Neumann equivalent (resp. subequivalent) in `M` if and only if `τ p = τ q`
(resp. `τ p ≤ τ q` in the Loewner order on `Z(M)`).
-/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **center** `Z(M) = M ⊓ M'` of a concrete von Neumann algebra `M ⊆ B(H)`. -/
noncomputable abbrev center (M : VonNeumannAlgebra H) : VonNeumannAlgebra H :=
  M ⊓ M.commutant

/-- **Murray–von Neumann subequivalence** `p ≾ q` for projections in a concrete von Neumann algebra
`M`: there exists a projection `r ≤ q` in `M` such that `p` is Murray–von Neumann equivalent to `r`
in `M`. -/
def ProjectionSubequivalent {M : VonNeumannAlgebra H} (p q : M.Projection) : Prop :=
  ∃ r : M.Projection, r ≤ q ∧ VonNeumannAlgebra.ProjectionEquivalent M p r

/-- A complex-linear map `τ : M →ₗ[ℂ] Z(M)` from a concrete von Neumann algebra `M` to its center
`Z(M) = M ⊓ M'` is a **normal faithful center-valued trace** if it is unital, positive, faithful on
`x* x`, tracial, left `Z(M)`-linear, contractive, `*`-preserving, and normal (order-continuous on
nonempty upward-directed sets of projections). -/
structure IsCenterValuedTrace (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₗ[ℂ] (center M).toStarSubalgebra) : Prop where
  /-- The trace maps the identity operator `1` to `1`. -/
  map_one : τ 1 = 1
  /-- The trace preserves positivity in the Loewner order. -/
  map_nonneg : ∀ x : M.toStarSubalgebra, 0 ≤ x → 0 ≤ τ x
  /-- Faithfulness: `τ (x* x) = 0` implies `x = 0`. -/
  faithful : ∀ x : M.toStarSubalgebra, τ (star x * x) = 0 → x = 0
  /-- Traciality: `τ (x * y) = τ (y * x)` for all `x, y ∈ M`. -/
  tracial : ∀ x y : M.toStarSubalgebra, τ (x * y) = τ (y * x)
  /-- Central modularity: `τ (z * x) = z * τ x` for all `z ∈ Z(M)` and `x ∈ M`. -/
  map_center_mul : ∀ (z : (center M).toStarSubalgebra) (x : M.toStarSubalgebra),
    τ (⟨z.1, z.2.1⟩ * x) = z * τ x
  /-- Contractivity: `‖τ x‖ ≤ ‖x‖` for all `x ∈ M`. -/
  norm_le : ∀ x : M.toStarSubalgebra, ‖τ x‖ ≤ ‖x‖
  /-- Adjoint preservation: `τ (x*) = (τ x)*` for all `x ∈ M`. -/
  map_star : ∀ x : M.toStarSubalgebra, τ (star x) = star (τ x)
  /-- Normality: for every nonempty upward-directed set `S` of projections in `M`, any upper bound
  `c ∈ Z(M)` for `τ '' S` also bounds `τ (sSup S)`. -/
  normal : ∀ (S : Set M.Projection) (c : (center M).toStarSubalgebra),
    S.Nonempty → DirectedOn (· ≤ ·) S →
    (∀ p ∈ S, τ ⟨p, p.coe_mem⟩ ≤ c) →
    τ ⟨(sSup S : M.Projection), (sSup S).coe_mem⟩ ≤ c

end Definitions

/-- **Existence, uniqueness, and projection comparison via the center-valued trace**
(R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. II,
Academic Press / AMS, 1986/1997, Theorems 8.2.8, 8.4.3, and 8.4.4): every finite concrete von
Neumann algebra `M` admits a unique normal faithful center-valued trace
`τ : M →ₗ[ℂ] Z(M)`, and two projections `p, q` in `M` are Murray–von Neumann equivalent
(resp. subequivalent) in `M` if and only if `τ p = τ q` (resp. `τ p ≤ τ q` in `Z(M)`). -/
@[eval_problem]
theorem kadisonRingrose_centerValuedTrace_exists
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hM : M.IsFinite) :
    ∃ τ : M.toStarSubalgebra →ₗ[ℂ] (center M).toStarSubalgebra,
      IsCenterValuedTrace M τ ∧
      (∀ τ', IsCenterValuedTrace M τ' → τ' = τ) ∧
      (∀ p q : M.Projection,
        VonNeumannAlgebra.ProjectionEquivalent M p q ↔
          τ ⟨p, p.coe_mem⟩ = τ ⟨q, q.coe_mem⟩) ∧
      (∀ p q : M.Projection,
        ProjectionSubequivalent p q ↔
          τ ⟨p, p.coe_mem⟩ ≤ τ ⟨q, q.coe_mem⟩) := by
  sorry

end LeanEval.Analysis.KadisonRingroseCenterValuedTrace
