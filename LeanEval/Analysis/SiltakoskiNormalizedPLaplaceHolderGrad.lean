import EvalTools.Markers
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Uniform Hölder Gradient Regularity for Regularized Normalized `p(x)`-Laplace Equations

This module states the uniform-in-`ε` interior `L^∞` and `C^{0,α}` gradient estimate for classical
solutions of the regularized inhomogeneous normalized variable-exponent `p(x)`-Laplace equation
`-Δ v - (p(x) - 2) (⟨D²v ∇v, ∇v⟩ / (‖∇v‖² + ε)) + v = g` on balls `B(z, R) ⊆ ℝ^n` (`n ≥ 2`),
with Lipschitz exponent `1 < t_- ≤ p(x) ≤ t_+` and bounded `g, v`.

## References

* J. Siltakoski, *Hölder gradient regularity for the inhomogeneous normalized `p(x)`-Laplace
  equation*, J. Math. Anal. Appl. **513** (2022), no. 1, Paper No. 126187, Theorem 1.1 and
  Sections 3–4, https://doi.org/10.1016/j.jmaa.2022.126187.
* A. Attouchi, M. Parviainen, and E. Ruosteenoja, *`C^{1,α}` regularity for the normalized
  `p`-Poisson problem*, J. Math. Pures Appl. **108** (2017), no. 4, 553–591,
  https://doi.org/10.1016/j.matpur.2017.05.003.
-/

noncomputable section

open scoped Gradient InnerProductSpace NNReal

namespace LeanEval.Analysis.SiltakoskiNormalizedPLaplaceHolderGrad

/-- Regularized negative normalized `p`-Laplace operator
`-Δ v - (p - 2) (⟨D²v ∇v, ∇v⟩ / (‖∇v‖² + ε))` expressed on jet coordinates
`(q, X) : E × (E →L[ℝ] E)` of a finite-dimensional real inner product space `E`. -/
def regNormalizedPLaplaceOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p ε : ℝ) (q : E) (X : E →L[ℝ] E) : ℝ :=
  -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * (⟪X q, q⟫_ℝ / (‖q‖ ^ 2 + ε))

/-- Classical `C²` solution predicate for the regularized normalized `p(·)`-Laplace equation
`-Δ v - (p(x) - 2) (⟨D²v ∇v, ∇v⟩ / (‖∇v‖² + ε)) + v = g` on `Ω`. -/
def IsClassicalRegNormalizedPLaplaceSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (p g : E → ℝ) (ε : ℝ) (v : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧
    ∀ x ∈ Ω,
      regNormalizedPLaplaceOp (p x) ε (∇ v x) (TauCeti.hessianOperator v x) + v x = g x

/-- **Siltakoski Uniform `C^{1,α}` Regularity Estimate for the Regularized Normalized
`p(x)`-Laplace Equation**:
for `n ≥ 2`, exponent bounds `1 < t_- ≤ t_+`, Lipschitz constant `Lp`, uniform bounds `Mg, Mv ≥ 0`,
and concentric radii `0 < r < R`, there exist `α ∈ (0, 1)` and `C > 0` independent of `z ∈ ℝ^n`
and `ε ∈ (0, 1]` such that every classical `C²` solution `v` of
`-Δ v - (p(x) - 2) (⟨D²v ∇v, ∇v⟩ / (‖∇v‖² + ε)) + v = g` on `B(z, R)` with
`t_- ≤ p ≤ t_+`, `p` `Lp`-Lipschitz, `|g| ≤ Mg`, and `|v| ≤ Mv` on `B(z, R)` satisfies
`‖∇ v x‖ ≤ C` and is `C`-`α`-Hölder continuous in `∇ v` on `B(z, r)`.

Published proof: J. Siltakoski, *Hölder gradient regularity for the inhomogeneous normalized
`p(x)`-Laplace equation*, J. Math. Anal. Appl. **513** (2022), no. 1, Paper No. 126187,
Theorem 1.1 and Sections 3–4. -/
@[eval_problem]
theorem siltakoski_regNormalizedPLaplace_holder_grad {n : ℕ} (hn : 2 ≤ n)
    {t_minus t_plus : ℝ} (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (Lp : ℝ≥0) {Mg Mv r R : ℝ} (hMg : 0 ≤ Mg) (hMv : 0 ≤ Mv)
    (hr : 0 < r) (hrR : r < R) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (z : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
        (p g v : EuclideanSpace ℝ (Fin n) → ℝ),
        0 < ε → ε ≤ 1 →
        (∀ x ∈ Metric.ball z R, t_minus ≤ p x ∧ p x ≤ t_plus) →
        LipschitzOnWith Lp p (Metric.ball z R) →
        (∀ x ∈ Metric.ball z R, |g x| ≤ Mg) →
        (∀ x ∈ Metric.ball z R, |v x| ≤ Mv) →
        IsClassicalRegNormalizedPLaplaceSolution (Metric.ball z R) p g ε v →
        (∀ x ∈ Metric.ball z r, ‖∇ v x‖ ≤ C) ∧
          HolderOnWith C.toNNReal α (∇ v) (Metric.ball z r) := by
  sorry

end LeanEval.Analysis.SiltakoskiNormalizedPLaplaceHolderGrad
