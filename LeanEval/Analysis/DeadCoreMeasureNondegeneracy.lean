import EvalTools.Markers
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Measure Non-Degeneracy of Dead-Core `p`-Laplace Free Boundaries

This module states the da Silva–Salort (2018, Theorem 4.4) Lebesgue measure non-degeneracy
estimate for nonnegative weak solutions `u ∈ W^{1,p}(Ω)` of the dead-core `p`-Laplace equation
`-Δ_p u + λ₀ u_+^q = 0` (`2 ≤ p`, `0 ≤ q < p - 1`) with a bounded, strictly positive, Lipschitz
absorption coefficient `λ₀` on a bounded open domain `Ω ⊆ ℝ^N`.

## References

* J. V. da Silva and A. M. Salort, *Sharp regularity estimates for quasi-linear elliptic
  dead core problems and applications*, Calc. Var. Partial Differential Equations **57** (2018),
  no. 3, Paper No. 83, Theorem 4.4, https://doi.org/10.1007/s00526-018-1344-8.
-/

noncomputable section

open MeasureTheory Set TopologicalSpace
open TauCeti
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace LeanEval.Analysis.DeadCoreMeasureNondegeneracy

/-- The vector `p`-Laplace nonlinearity `J_p(ξ) = ‖ξ‖ ^ (p - 2) • ξ` on a real inner product
space `E`. -/
def pLaplaceVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (ξ : E) : E :=
  ‖ξ‖ ^ (p - 2) • ξ

/-- Positive-part power absorption `t ↦ χ_{t > 0} * t^q` on `ℝ`: returns `0` for `t ≤ 0` and
`t ^ q` for `0 < t`. At `q = 0`, this gives the characteristic function `χ_{(0, ∞)}` with value
`0` at `t = 0`. -/
def posPowerAbsorption (q t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ q

/-- **da Silva–Salort Dead-Core Measure Non-Degeneracy Estimate**:
for `N ≥ 1`, `2 ≤ p`, `0 ≤ q < p - 1`, a bounded open domain `Ω ⊆ ℝ^N`, a bounded positive
Lipschitz coefficient `λ₀` on `Ω` (`0 < λ_min ≤ λ₀ ≤ λ_max`), and a weak solution `u ∈ W^{1,p}(Ω)`
of `-Δ_p u + λ₀ * posPowerAbsorption q v = 0` with continuous nonnegative bounded representative
`v` on `Ω`, every compact subset `K ⊆ Ω` admits constants `ρ₀ > 0` and `κ > 0` such that
`volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≤ κ * ρ` for all `ρ ∈ (0, ρ₀]`.

Published proof: J. V. da Silva and A. M. Salort, *Sharp regularity estimates for quasi-linear
elliptic dead core problems and applications*, Calc. Var. Partial Differential Equations **57**
(2018), no. 3, Paper No. 83, Theorem 4.4. -/
@[eval_problem]
theorem daSilvaSalort_deadCore_measure_nondegeneracy
    {N : ℕ} [NeZero N] {p q : ℝ} (hp : 2 ≤ p) (hq0 : 0 ≤ q) (hqp : q < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {lamMin lamMax L_lam : ℝ} (hlam_min : 0 < lamMin) (hlam_le : lamMin ≤ lamMax)
    (hL_lam : 0 ≤ L_lam) {lam₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hlam_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), lamMin ≤ lam₀ x ∧ lam₀ x ≤ lamMax)
    (hlam_lip : LipschitzOnWith L_lam.toNNReal lam₀ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {u : W1p volume Ω (ENNReal.ofReal p)} {v : EuclideanSpace ℝ (Fin N) → ℝ} {M_v : ℝ}
    (hv_cont : ContinuousOn v (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (huv : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] v)
    (hv_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ v x)
    (hv_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), |v x| ≤ M_v)
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          -(lam₀ x * posPowerAbsorption q (v x)) * φ x)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ ρ₀ κ : ℝ, 0 < ρ₀ ∧ 0 < κ ∧ ∀ ρ ∈ Set.Ioc 0 ρ₀,
      volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≤ κ * ρ := by
  sorry

end LeanEval.Analysis.DeadCoreMeasureNondegeneracy
