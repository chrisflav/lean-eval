/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.Lipschitz
import EvalTools.Markers

/-!
# Local Classical Existence for Semilinear Robin Reaction–Diffusion Systems

This file states the uniform short-time classical existence theorem for weakly coupled
`m`-component semilinear reaction–diffusion systems
`∂ₜuᵢ - dᵢ Δ uᵢ = Fᵢ(x, u)` on a bounded `C²` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), subject to general
componentwise homogeneous linear Robin–Dirichlet–Neumann boundary conditions
`αᵢ uᵢ + βᵢ ⟪∇uᵢ, ν⟫ = 0` on `frontier Ω` with `(αᵢ, βᵢ) ≠ (0, 0)`.

For every radius `R ≥ 0`, there exists a uniform lifespan `δ > 0` such that every initial datum
`u₀ ∈ C(closure Ω; ℝᵐ)` bounded by `|u₀ x i| ≤ R` on `closure Ω` and satisfying the Dirichlet
compatibility condition `u₀ y i = 0` on `frontier Ω` whenever `βᵢ = 0` admits a classical solution
on `[0, δ)`.

## References

* H. Amann, *Global existence theorems for semilinear parabolic systems and their applications*,
  J. Reine Angew. Math. **360** (1985), 47–83, Section 1 & Theorem 1,
  DOI `10.1515/crll.1985.360.47`.
* H. Amann, *Dynamic theory of quasilinear parabolic systems*, Math. Z. **202** (1989), no. 2,
  219–250, DOI `10.1007/BF01215256`.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser,
  Basel, 1995, Theorem 3.1.7, Corollary 3.1.21, Theorem 4.3.1, Theorem 7.1.2, Theorem 7.1.3,
  and Theorem 7.3.1, DOI `10.1007/978-3-0348-9234-6`, ISBN `978-3-0348-9956-7`.
* H. B. Stewart, *Generation of analytic semigroups by strongly elliptic operators*, Trans. Amer.
  Math. Soc. **199** (1974), 141–162, DOI `10.1090/S0002-9947-1974-0358067-4`.
* H. B. Stewart, *Generation of analytic semigroups by strongly elliptic operators under general
  boundary conditions*, Trans. Amer. Math. Soc. **259** (1980), no. 1, 299–310, Theorems 1–2,
  DOI `10.1090/S0002-9947-1980-0561838-5`.
* C. V. Pao, *Nonlinear Parabolic and Elliptic Equations*, Springer, New York, 1993,
  Chapters 2 & 8, DOI `10.1007/978-1-4615-3034-3`, ISBN `978-0-306-44343-5`.
* P. Quittner and P. Souplet, *Superlinear Parabolic Problems*, Birkhäuser, Basel, 2007 (2nd ed.
  2019), Proposition 48.4, Proposition 48.5, Theorem 51.7, and Proposition 51.40,
  DOI `10.1007/978-3-7643-8442-5`, ISBN `978-3-7643-8441-8`.
* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations
  of Parabolic Type*, Translations of Mathematical Monographs, vol. 23, AMS, Providence, RI,
  1968, Chapter IV, ISBN `978-0-8218-1573-1`.
-/

namespace LeanEval.Analysis.SemilinearParabolicRobinLocalExistence

open InnerProductSpace Laplacian Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

/-- A bounded nonempty open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is of class `C²` if every boundary point
`x₀ ∈ frontier Ω` admits a local `C²` boundary-flattening diffeomorphism `(Φ, Ψ)` between open
neighborhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{x ∈ U | 0 < Φ x ⟨0, hn⟩}` and
`frontier Ω ∩ U` onto `{x ∈ U | Φ x ⟨0, hn⟩ = 0}`. -/
def IsC2BoundedDomain {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧
        ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        Ω ∩ U = {x ∈ U | 0 < Φ x ⟨0, hn⟩} ∧
        frontier Ω ∩ U = {x ∈ U | Φ x ⟨0, hn⟩ = 0}

/-- A vector `ν` is an outward unit normal to `Ω ⊆ ℝⁿ` at `x₀` if `x₀ ∈ frontier Ω`, `‖ν‖ = 1`,
and there exist an open neighborhood `U ∋ x₀` and a `C¹` local defining function `ψ : ℝⁿ → ℝ` on
`U` with `gradient ψ x₀ ≠ 0`, `Ω ∩ U = {x ∈ U | ψ x < 0}`, `frontier Ω ∩ U = {x ∈ U | ψ x = 0}`,
and `ν = ‖gradient ψ x₀‖⁻¹ • gradient ψ x₀`. -/
def IsOuterUnitNormal {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ ν : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₀ ∈ frontier Ω ∧ ‖ν‖ = 1 ∧
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ 1 ψ U ∧ gradient ψ x₀ ≠ 0 ∧
      Ω ∩ U = {x ∈ U | ψ x < 0} ∧ frontier Ω ∩ U = {x ∈ U | ψ x = 0} ∧
      ν = ‖gradient ψ x₀‖⁻¹ • gradient ψ x₀

/-- A reaction field `F : ℝⁿ → (Fin m → ℝ) → (Fin m → ℝ)` is admissible on `Ω` if there exists a
spatial Hölder exponent `α > 0` such that on every state box `{z | ∀ i, |z i| ≤ R}` (`R ≥ 0`),
`x ↦ F x z` is uniformly `α`-Hölder on `closure Ω` and `z ↦ F x z` is uniformly Lipschitz for
all `x ∈ closure Ω`. -/
def IsAdmissibleParabolicReactionOn {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  ∃ α : ℝ≥0, 0 < α ∧ ∀ R : ℝ, 0 ≤ R →
    ∃ C L : ℝ≥0,
      (∀ z : Fin m → ℝ, (∀ i, |z i| ≤ R) → HolderOnWith C α (fun x ↦ F x z) (closure Ω)) ∧
      (∀ x ∈ closure Ω, LipschitzOnWith L (F x) {z : Fin m → ℝ | ∀ i, |z i| ≤ R})

/-- Classical solution `u : ℝ → ℝⁿ → (Fin m → ℝ)` on `[0, T)` of the weakly coupled `m`-component
semilinear reaction–diffusion system `∂ₜuᵢ - dᵢ Δ uᵢ = Fᵢ(x, u)` in `(0, T) × Ω` with componentwise
homogeneous linear Robin–Dirichlet–Neumann boundary condition
`αᵢ uᵢ(t, y) + βᵢ ⟪∇uᵢ(t, y), ν(y)⟫ = 0` on `(0, T) × frontier Ω`, `C¹(closure Ω)` spatial
regularity on `(0, T)`, and initial datum `u₀` on `closure Ω`. -/
def IsClassicalRobinSystemSolutionOn {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (α β : Fin m → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) : Prop :=
  0 < T ∧
  (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
    (Ico 0 T ×ˢ closure Ω)) ∧
  (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
  (∀ t ∈ Ioo 0 T, ∀ i,
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (closure Ω) ∧
      (∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
      (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν →
        α i * u t y i + β i * ⟪g y, ν⟫_ℝ = 0)) ∧
  (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
    HasDerivAt (fun s ↦ u s x i)
      (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
  (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
    ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
      |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B)

/-- **Uniform short-time classical existence for mixed Robin–Dirichlet–Neumann reaction–diffusion
systems** (Amann 1985, Thm. 1; Amann 1989; Lunardi 1995, Thm. 3.1.7, Cor. 3.1.21, Thm. 4.3.1,
Thm. 7.1.2, Thm. 7.1.3 & Thm. 7.3.1; Stewart 1974 & 1980; Pao 1993, Ch. 2 & Ch. 8;
Quittner–Souplet 2007/2019, Prop. 48.4, Prop. 48.5, Thm. 51.7 & Prop. 51.40;
Ladyzhenskaya–Solonnikov–Ural'ceva 1968, Ch. IV).

On any bounded `C²` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), with positive diffusions `dᵢ > 0`, regular
componentwise boundary coefficients `(αᵢ, βᵢ) ≠ (0, 0)`, and an admissible Hölder–Lipschitz
reaction `F` on `Ω`, for every radius `R ≥ 0` there exists a uniform lifespan `δ > 0` such that
every initial datum `u₀ ∈ C(closure Ω; ℝᵐ)` satisfying `u₀ y i = 0` on `frontier Ω` for every
Dirichlet component (`βᵢ = 0`) and `|u₀ x i| ≤ R` on `closure Ω` admits a classical
Robin–Dirichlet–Neumann system solution on `[0, δ)`. -/
@[eval_problem]
theorem exists_local_classical_robin_system_solution
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {d α β : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)} {R : ℝ}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hbc : ∀ i, α i ≠ 0 ∨ β i ≠ 0)
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hR : 0 ≤ R) :
    ∃ δ > 0, ∀ u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ),
      (∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω)) →
      (∀ y ∈ frontier Ω, ∀ i, β i = 0 → u₀ y i = 0) →
      (∀ x ∈ closure Ω, ∀ i, |u₀ x i| ≤ R) →
      ∃ u, IsClassicalRobinSystemSolutionOn Ω d F α β u₀ δ u := by
  sorry

end LeanEval.Analysis.SemilinearParabolicRobinLocalExistence
