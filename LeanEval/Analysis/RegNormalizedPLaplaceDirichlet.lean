/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Calculus.Morse.Linearization
import EvalTools.Markers

/-!
# Classical Dirichlet Solvability for the Regularized Normalized `p(·)`-Laplace Equation

This file states classical Dirichlet solvability in `C^∞(B(z, R)) ∩ C(closedBall z R)` for the
uniformly elliptic regularized normalized variable-exponent `p(·)`-Laplace equation

`-Δ v - (p(x) - 2) * (Δ_∞ v / (‖∇ v‖^2 + ε)) + v = g`

on a ball `B(z, R) ⊆ ℝⁿ` (`n ≥ 2`, `R > 0`, `ε > 0`), with continuous boundary datum
`ψ ∈ C(∂B(z, R))` and smooth coefficients `p, g` defined on an open neighborhood
`V ⊇ closedBall z R` satisfying `1 < t_minus ≤ p(x) ≤ t_plus` on `closedBall z R`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, 2001 (reprint of the 1998 edition), Theorems 15.18 and 6.17,
  DOI `10.1007/978-3-642-61798-0`.
* J. Siltakoski, *Hölder gradient regularity for the inhomogeneous normalized `p(x)`-Laplace
  equation*, J. Math. Anal. Appl. **513** (2022), no. 1, Paper 126187,
  DOI `10.1016/j.jmaa.2022.126187`.
-/

namespace LeanEval.Analysis.RegNormalizedPLaplaceDirichlet

open scoped ContDiff Gradient InnerProductSpace

/-- Regularized negative normalized `p`-Laplace operator
`-Δ v - (p - 2) * (⟪D² v (∇ v), ∇ v⟫ / (‖∇ v‖^2 + ε))`
expressed on jet coordinates `(q, X) : E × (E →L[ℝ] E)`. -/
noncomputable def regNormalizedPLaplaceOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p ε : ℝ) (q : E) (X : E →L[ℝ] E) : ℝ :=
  -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * (⟪X q, q⟫_ℝ / (‖q‖ ^ 2 + ε))

/-- Classical `C²` solution predicate for the regularized normalized `p(·)`-Laplace equation
`-Δ v - (p(x) - 2) * (Δ_∞ v / (‖∇ v‖^2 + ε)) + v = g` on `Ω`. -/
def IsClassicalRegNormalizedPLaplaceSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (p g : E → ℝ) (ε : ℝ) (v : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧
    ∀ x ∈ Ω, regNormalizedPLaplaceOp (p x) ε (∇ v x) (TauCeti.hessianOperator v x) + v x = g x

/-- **Classical Dirichlet Solvability for the Regularized Normalized `p(·)`-Laplace Equation**:
let `B(z, R) ⊆ ℝⁿ` (`n ≥ 2`, `R > 0`) be an open ball, let `V ⊇ closedBall z R` be an open
neighborhood, let `ε > 0`, and let `p, g : ℝⁿ → ℝ` be `C^∞` on `V` with
`1 < t_minus ≤ p(x) ≤ t_plus` on `closedBall z R`. For every continuous boundary datum
`ψ ∈ C(sphere z R)`, there exists `v ∈ C^∞(ball z R) ∩ C(closedBall z R)` such that
`v = ψ` on `sphere z R` and `v` is a classical solution of
`-Δ v - (p(x) - 2) * (Δ_∞ v / (‖∇ v‖^2 + ε)) + v = g` on `ball z R`. -/
@[eval_problem]
theorem gilbarg_trudinger_reg_normalized_p_laplace_dirichlet {n : ℕ} (hn : 2 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hBV : Metric.closedBall z R ⊆ V)
    {p g ψ : EuclideanSpace ℝ (Fin n) → ℝ} {ε t_minus t_plus : ℝ} (hε : 0 < ε)
    (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hp_cd : ContDiffOn ℝ ∞ p V) (hg_cd : ContDiffOn ℝ ∞ g V)
    (hp_bnd : ∀ x ∈ Metric.closedBall z R, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hψ : ContinuousOn ψ (Metric.sphere z R)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ v (Metric.ball z R) ∧
        ContinuousOn v (Metric.closedBall z R) ∧
        Set.EqOn v ψ (Metric.sphere z R) ∧
        IsClassicalRegNormalizedPLaplaceSolution (Metric.ball z R) p g ε v := by
  sorry

end LeanEval.Analysis.RegNormalizedPLaplaceDirichlet
