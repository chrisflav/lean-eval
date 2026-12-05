/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import EvalTools.Markers

/-!
# Savin's Small-Perturbation Interior `C^{2,α}` Regularity Theorem

This file states Ovidiu Savin's small-perturbation interior `C^{2,α}` regularity theorem
(Savin 2007, Theorem 1.3) for autonomous fully nonlinear elliptic equations `F(D²u) = 0`:
if `F : Matrix (Fin n) (Fin n) ℝ → ℝ` is continuous and degenerate elliptic on real symmetric
matrices, vanishes at `0`, is uniformly elliptic near `0`, and is `C²` on a Frobenius-norm
neighborhood of `0` in the space of symmetric matrices, then there exist `c₁ > 0` and
`α ∈ (0, 1)` depending only on `(n, F)` such that every continuous viscosity solution `u` of
`F(D²u) = 0` on the unit ball `B₁(0)` with `|u| ≤ c₁` satisfies an interior `C^{2,α}` bound
of size `1` on `B_{1/2}(0)`.

## References

* O. Savin, *Small perturbation solutions for elliptic equations*, Comm. Partial Differential
  Equations **32** (2007), no. 4, 557–578, Theorem 1.3, DOI `10.1080/03605300500394405`.
-/

namespace LeanEval.Analysis.SavinSmallPerturbation

open Filter Metric Set Topology
open scoped ContDiff Matrix.Norms.Frobenius

/-- Classical Hessian matrix `D²u(x) = (∂ᵢ∂ⱼ u(x))_{i,j}` on `ℝⁿ`. -/
noncomputable def euclidHessian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- Second-order quadratic polynomial centered at `x₀`:
`P_{c, p, M, x₀}(x) = c + ⟪p, x - x₀⟫ + (1 / 2) * (x - x₀)ᵀ M (x - x₀)`. -/
noncomputable def quadPoly {n : ℕ} (c : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c + inner ℝ p (x - x₀) +
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, M i j * (x - x₀) i * (x - x₀) j

/-- Interior `C^{2,α}` bound of size `C` on `Ω`: `u` is `C²` on `Ω`, `|u|`, `‖Du‖`, and the
Frobenius norm `‖D²u‖` are bounded by `C` on `Ω`, and
`‖D²u(x) - D²u(y)‖ ≤ C * ‖x - y‖ ^ α` for all `x, y ∈ Ω`. -/
def HasC2AlphaBound {n : ℕ} (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧
    (∀ x ∈ Ω, |u x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ ‖euclidHessian u x‖ ≤ C) ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, ‖euclidHessian u x - euclidHessian u y‖ ≤ C * ‖x - y‖ ^ α

/-- Degenerate ellipticity of `F` on symmetric matrices: `F(M) ≤ F(M + N)` whenever `M` is
symmetric (`IsHermitian`) and `N` is positive semidefinite. -/
def IsSymmDegenerateElliptic {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsHermitian →
    ∀ N : Matrix (Fin n) (Fin n) ℝ, N.PosSemidef → F M ≤ F (M + N)

/-- Uniform ellipticity of `F` near `0`: there exist `ρ, lam, Lam > 0` such that
`lam * tr(N) ≤ F(M + N) - F(M) ≤ Lam * tr(N)` for all symmetric `M` and positive semidefinite `N`
with Frobenius norms `‖M‖ ≤ ρ` and `‖N‖ ≤ ρ`. -/
def IsUniformlyEllipticNearZero {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∃ ρ > 0, ∃ lam > 0, ∃ Lam > 0,
    ∀ M N : Matrix (Fin n) (Fin n) ℝ, M.IsHermitian → ‖M‖ ≤ ρ →
      N.PosSemidef → ‖N‖ ≤ ρ →
        lam * N.trace ≤ F (M + N) - F M ∧ F (M + N) - F M ≤ Lam * N.trace

/-- Viscosity subsolution of `F(D²u) = 0` on `Ω`: whenever a quadratic polynomial with symmetric
Hessian `M` touches `u` from above at `x₀ ∈ Ω`, `0 ≤ F M`. -/
def IsMatrixViscositySubsolution {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ (p : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ),
    M.IsHermitian → (∀ᶠ x in 𝓝 x₀, u x ≤ quadPoly (u x₀) p M x₀ x) → 0 ≤ F M

/-- Viscosity supersolution of `F(D²u) = 0` on `Ω`: whenever a quadratic polynomial with symmetric
Hessian `M` touches `u` from below at `x₀ ∈ Ω`, `F M ≤ 0`. -/
def IsMatrixViscositySupersolution {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ (p : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ),
    M.IsHermitian → (∀ᶠ x in 𝓝 x₀, quadPoly (u x₀) p M x₀ x ≤ u x) → F M ≤ 0

/-- Viscosity solution of `F(D²u) = 0` on `Ω`: both a viscosity subsolution and a viscosity
supersolution. -/
def IsMatrixViscositySolution {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsMatrixViscositySubsolution F Ω u ∧ IsMatrixViscositySupersolution F Ω u

/-- **Savin's small-perturbation interior `C^{2,α}` regularity theorem**
(O. Savin, *Comm. Partial Differential Equations* **32** (2007), no. 4, 557–578, Theorem 1.3).

If `F : Matrix (Fin n) (Fin n) ℝ → ℝ` is continuous and degenerate elliptic on real symmetric
matrices, satisfies `F 0 = 0`, is uniformly elliptic near `0`, and is `C²` on
`{M | M.IsHermitian ∧ ‖M‖ < ρ}` for some `ρ > 0` (with the Frobenius norm `‖·‖`), then there
exist `c₁ > 0` and `α ∈ (0, 1)` depending only on `(n, F)` such that every continuous viscosity
solution `u` of `F(D²u) = 0` on `B₁(0)` bounded by `|u| ≤ c₁` satisfies an interior `C^{2,α}`
bound of size `1` on `B_{1/2}(0)`. -/
@[eval_problem]
theorem savin_small_perturbation_c2alpha {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_cont : ContinuousOn F {M | M.IsHermitian})
    (hF_ell : IsSymmDegenerateElliptic F) (hF0 : F 0 = 0)
    (hF_unif : IsUniformlyEllipticNearZero F)
    (hF_c2 : ∃ ρ > 0, ContDiffOn ℝ 2 F {M | M.IsHermitian ∧ ‖M‖ < ρ}) :
    ∃ c₁ > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (Metric.ball 0 1) → IsMatrixViscositySolution F (Metric.ball 0 1) u →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |u x| ≤ c₁) →
      HasC2AlphaBound α (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) u 1 := by
  sorry

end LeanEval.Analysis.SavinSmallPerturbation
