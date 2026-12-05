/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import EvalTools.Markers
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.PDE.Ellipticity.SymmetricPart

/-!
# Bhattacharya's Interior Hessian Estimate for the Supercritical Lagrangian Mean Curvature Equation

This module states Theorem 1.1 of A. Bhattacharya, *Hessian estimates for Lagrangian mean
curvature equation*, *Calc. Var. Partial Differential Equations* **60** (2021), Paper No. 224:
for every dimension `n ≥ 2`, supercriticality margin `δ > 0`, and `C²` phase bounds `M₁, M₂ ≥ 0`,
there exists a positive constant `C > 0` such that every `C⁴` solution `u` on the unit ball
`B₁(0) ⊆ ℝⁿ` of the Lagrangian mean curvature equation
`∑ i, arctan λᵢ(D² u(x)) = ψ(x)` with `C²` supercritical phase `ψ(x) ≥ (n - 2) * (π / 2) + δ`,
`‖∇ ψ‖ ≤ M₁`, `‖D² ψ‖ ≤ M₂`, and gradient bound `‖∇ u‖ ≤ L` satisfies
`‖D² u(0)‖ ≤ C * exp (C * L ^ (2 * n - 2))`.
-/

namespace LeanEval.Analysis.BhattacharyaLagrangianHessian

open Metric
open scoped Gradient

/-- The matrix of the Hessian operator `TauCeti.hessianOperator u x` in the standard orthonormal
basis of `EuclideanSpace ℝ (Fin n)`. For a `C²` function `u` on an open set, this is the symmetric
matrix of second partial derivatives `(∂ᵢ∂ⱼ u(x))`. -/
noncomputable def hessianMatrix {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator u x).toLinearMap

/-- The **Lagrangian phase** `∑ i, Real.arctan λᵢ(S)` of a real `n × n` matrix `M`, where `λᵢ` are
the real eigenvalues of its symmetric part `S = (M + Mᵀ) / 2`
(`TauCeti.PDE.coefficientSymmetricPart`). -/
noncomputable def lagrangianPhase {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, Real.arctan
    ((Matrix.isHermitian_iff_isSymm.mpr
      (TauCeti.PDE.coefficientSymmetricPart_isSymm M)).eigenvalues i)

/-- **Bhattacharya's interior Hessian estimate for the supercritical Lagrangian mean curvature
equation** (A. Bhattacharya, *Hessian estimates for Lagrangian mean curvature equation*,
*Calc. Var. Partial Differential Equations* **60** (2021), Paper No. 224, Theorem 1.1).

In dimension `n ≥ 2`, given a supercriticality gap `δ > 0` and nonnegative `C²` phase bounds
`M₁, M₂ ≥ 0`, there exists a positive constant `C > 0` depending only on `(n, δ, M₁, M₂)` such
that every `C⁴` solution `u` on the unit ball `B₁(0) ⊆ ℝⁿ` of
`lagrangianPhase (hessianMatrix u x) = ψ x` with `C²` phase `ψ` satisfying
`(n - 2) * (π / 2) + δ ≤ ψ x`, `‖∇ ψ x‖ ≤ M₁`, `‖TauCeti.hessianOperator ψ x‖ ≤ M₂`, and
`‖∇ u x‖ ≤ L` (`L ≥ 0`) satisfies
`‖TauCeti.hessianOperator u 0‖ ≤ C * Real.exp (C * L ^ (2 * n - 2))`. -/
@[eval_problem]
theorem bhattacharya_supercritical_lagrangian_hessian_estimate {n : ℕ} (hn : 2 ≤ n)
    {δ M₁ M₂ : ℝ} (hδ : 0 < δ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ} {u ψ : EuclideanSpace ℝ (Fin n) → ℝ},
        0 ≤ L →
        ContDiffOn ℝ 4 u (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
        ContDiffOn ℝ 2 ψ (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((n : ℝ) - 2) * (Real.pi / 2) + δ ≤ ψ x) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ ψ x‖ ≤ M₁) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖TauCeti.hessianOperator ψ x‖ ≤ M₂) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ u x‖ ≤ L) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          lagrangianPhase (hessianMatrix u x) = ψ x) →
        ‖TauCeti.hessianOperator u 0‖ ≤ C * Real.exp (C * L ^ (2 * n - 2)) := by
  sorry

end LeanEval.Analysis.BhattacharyaLagrangianHessian
