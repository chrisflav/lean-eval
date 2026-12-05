/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.MetricSpace.Holder
import EvalTools.Markers

/-!
# Classical `C^{3,α}` Dirichlet Solvability for Concave Spectral Hessian Equations

This file states the classical `C^{3,α}(closure Ω)` Dirichlet solvability theorem of
Caffarelli–Nirenberg–Spruck (1985), Trudinger (1995), and Guan (2014) for fully nonlinear concave
spectral Hessian equations `F_{Γ,f}(D²v) = ψ > 0` on smooth (`C^∞`) uniformly convex bounded
domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) admitting a strict `C^{3,1}(closure Ω)` admissible subsolution `uSub`.

## References

* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second-order
  elliptic equations. III. Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301, Theorem 1, DOI `10.1007/bf02392544`.
* N. S. Trudinger, *On the Dirichlet problem for Hessian equations*, Acta Math. **175** (1995),
  151–164, Theorems 1.1 and 1.2, DOI `10.1007/bf02393303`.
* B. Guan, *Second-order estimates and regularity for fully nonlinear elliptic equations on
  Riemannian manifolds*, Duke Math. J. **163** (2014), no. 8, 1491–1524, Theorems 1.2 and 1.4,
  DOI `10.1215/00127094-2713591`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001, Theorems 17.17 and 6.14,
  DOI `10.1007/978-3-642-61798-0`.
-/

namespace LeanEval.Analysis.ConcaveSpectralHessianDirichlet

open Matrix Set
open scoped ContDiff Gradient Matrix NNReal

/-- A bounded nonempty open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is uniformly convex of class `C^k`
if it admits an open neighborhood `W ⊇ closure Ω`, a `C²` and `C^k` defining function
`ρ : EuclideanSpace ℝ (Fin n) → ℝ` on `W`, and a uniform convexity constant `c > 0` such that
`Ω = {x ∈ W | ρ x < 0}`, `ρ = 0` and `∇ ρ ≠ 0` on `frontier Ω`, and
`c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (∇ ρ) x v) v` for all `x ∈ W` and `v ∈ EuclideanSpace ℝ (Fin n)`. -/
def IsUniformlyConvexDomainOfClass {n : ℕ} (k : WithTop ℕ∞)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < n ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 ρ W ∧ ContDiffOn ℝ k ρ W ∧ 0 < c ∧
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) ∧
      (∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (∇ ρ) x v) v)

/-- Classical Euclidean Hessian matrix `D²u(x) = (∂_i ∂_j u(x))_{i,j}` on `ℝⁿ`. -/
noncomputable def euclidHessian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- Symmetric open convex admissible spectral domain `Γ ⊆ ℝⁿ` with `Γ ≠ ∅`, `0 ∉ Γ`, closed under
coordinate permutations and upward-closed under the coordinatewise partial order. -/
def IsAdmissibleSpectralDomain {n : ℕ} (Γ : Set (Fin n → ℝ)) : Prop :=
  IsOpen Γ ∧ Convex ℝ Γ ∧ Γ.Nonempty ∧ (0 : Fin n → ℝ) ∉ Γ ∧
    (∀ (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ}, lam ∈ Γ → (lam ∘ σ) ∈ Γ) ∧
    (∀ {lam mu : Fin n → ℝ}, lam ∈ Γ → (∀ i : Fin n, lam i ≤ mu i) → mu ∈ Γ)

/-- Coordinate partial derivative `∂f / ∂λ_i` at `lam ∈ ℝⁿ`. -/
noncomputable def vecPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ f lam (Pi.single i 1)

/-- General concave spectral operator pair `(Γ, f)` on `ℝⁿ` with positive ellipticity, vanishing
boundary values on `frontier Γ`, and sublevel trace-ellipticity (not requiring positive
1-homogeneity or cone scaling). -/
def IsConcaveSpectralOp {n : ℕ} (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsAdmissibleSpectralDomain Γ ∧ ContinuousOn f (closure Γ) ∧ ContDiffOn ℝ 2 f Γ ∧
    (∀ (σ : Equiv.Perm (Fin n)), ∀ lam ∈ closure Γ, f (lam ∘ σ) = f lam) ∧
    ((∀ lam ∈ Γ, 0 < f lam) ∧ (∀ lam ∈ frontier Γ, f lam = 0)) ∧
    (∀ lam ∈ Γ, ∀ i : Fin n, 0 < vecPartial f lam i) ∧ ConcaveOn ℝ Γ f ∧
    (∀ μ ∈ Γ, ∃ c₀ > 0, ∀ lam ∈ Γ, f lam ≤ f μ → c₀ ≤ ∑ i : Fin n, vecPartial f lam i)

/-- Symmetric part `(M + Mᵀ) / 2` of a real `n × n` matrix. -/
noncomputable def spectralSymmPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

lemma isHermitian_spectralSymmPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (spectralSymmPart M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp [spectralSymmPart, add_comm, mul_add]

/-- Spectral matrix cone of real symmetric `n × n` matrices whose eigenvalues lie in `Γ`. -/
def spectralMatrixCone {n : ℕ} (Γ : Set (Fin n → ℝ)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | M.IsHermitian ∧ (isHermitian_spectralSymmPart M).eigenvalues ∈ Γ}

/-- Lifted spectral matrix operator `F_{Γ,f}(M)` evaluating `f` on the eigenvalues of the symmetric
part of `M` when they lie in `Γ`, and `0` otherwise. -/
noncomputable def spectralMatrixOp {n : ℕ} (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Set.indicator Γ f (isHermitian_spectralSymmPart M).eigenvalues

/-- **Classical `C^{3,α}` Dirichlet solvability for concave spectral Hessian equations**
(L. Caffarelli, L. Nirenberg, and J. Spruck, *Acta Math.* **155** (1985), 261–301, Theorem 1;
N. S. Trudinger, *Acta Math.* **175** (1995), 151–164, Theorems 1.1–1.2;
B. Guan, *Duke Math. J.* **163** (2014), no. 8, 1491–1524, Theorems 1.2 and 1.4).

On a smooth (`C^∞`) uniformly convex bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), let `(Γ, f)` be a concave
spectral Hessian operator, let `α ∈ (0, 1)`, let `ψ ∈ C^{1,1}(closure Ω)` be strictly positive on
`closure Ω`, and let `uSub ∈ C^{3,1}(closure Ω)` be a strict admissible subsolution satisfying
`D² uSub(x) ∈ spectralMatrixCone Γ` and `F_{Γ,f}(D² uSub(x)) ≥ ψ(x) + δ` on `Ω` for some `δ > 0`.
Then there exists an admissible classical solution `v ∈ C^{3,α}(closure Ω)` to
`F_{Γ,f}(D² v) = ψ` in `Ω` with `v = uSub` on `frontier Ω`. -/
@[eval_problem]
theorem cns_guan_concave_spectral_dirichlet {n : ℕ} (hn : 2 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveSpectralOp Γ f)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass ∞ Ω)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ψ uSub : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_reg : ContDiffOn ℝ 1 ψ (closure Ω) ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K (fderivWithin ℝ ψ (closure Ω)) (closure Ω))
    (hψ_pos : ∀ x ∈ closure Ω, 0 < ψ x)
    (huSub_reg : ContDiffOn ℝ 3 uSub (closure Ω) ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K (iteratedFDerivWithin ℝ 3 uSub (closure Ω)) (closure Ω))
    (huSub_adm : ∃ δ > 0, ∀ x ∈ Ω,
      euclidHessian uSub x ∈ spectralMatrixCone Γ ∧
        ψ x + δ ≤ spectralMatrixOp Γ f (euclidHessian uSub x)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      (ContDiffOn ℝ 3 v (closure Ω) ∧ ∃ K : ℝ≥0,
        HolderOnWith K α (iteratedFDerivWithin ℝ 3 v (closure Ω)) (closure Ω)) ∧
      (∀ x ∈ Ω,
        euclidHessian v x ∈ spectralMatrixCone Γ ∧
          spectralMatrixOp Γ f (euclidHessian v x) = ψ x) ∧
      ∀ z ∈ frontier Ω, v z = uSub z := by
  sorry

end LeanEval.Analysis.ConcaveSpectralHessianDirichlet
