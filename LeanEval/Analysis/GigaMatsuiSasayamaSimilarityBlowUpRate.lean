/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import EvalTools.Markers
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Giga–Matsui–Sasayama Uniform Type-I Similarity Blow-Up Rate Bound

This module states the Giga–Matsui–Sasayama (2004), Giga–Kohn (1987), and Nguyen (2015) uniform
Type-I similarity-variable blow-up rate bound for classical solutions of the Sobolev-subcritical
perturbed semilinear heat equation
$$\partial_t u = \Delta u + |u|^{p - 1} u + g(u)$$
on $\mathbb{R}^n \times [0, T)$ ($n \ge 1$), where $1 < p$ satisfies $(n - 2) p < n + 2$ and
$g \in C^1(\mathbb{R})$ is a subpower perturbation ($|g(z)| = o(|z|^p)$ as $|z| \to \infty$).

For each terminal time $T' \in [T_0, T]$ and spatial center $b \in \mathbb{R}^n$, the Giga–Kohn
similarity profile is defined by
$$w_{b, T'}(y, s) = e^{-s / (p - 1)} u\bigl(b + e^{-s / 2} y,\, T' - e^{-s}\bigr).$$
Assuming uniform Gaussian time-dissipation and $L^{p + 1}_\rho$–$H^1_\rho$ domination bounds across
all intermediate terminal times $T' \in [T_0, T]$ and spatial centers $b \in \mathbb{R}^n$ with
respect to the normalized Gaussian weight $\rho(y) = (4\pi)^{-n/2} e^{-\|y\|^2 / 4}$
(`TauCeti.heatKernel 1`), the similarity profile $w_{b, T}(y, s)$ is uniformly bounded on
$\mathbb{R}^n \times [s_0 + 1, \infty)$ across all $b \in \mathbb{R}^n$.

## References

* Y. Giga, S. Matsui, and S. Sasayama, *Blow up rate for semilinear heat equations with subcritical
  nonlinearity*, Indiana Univ. Math. J. **53** (2004), no. 2, 483–514, Theorem 1.1 and Section 5,
  DOI `10.1512/iumj.2004.53.2401`.
* Y. Giga and R. V. Kohn, *Characterizing blowup using similarity variables*, Indiana Univ. Math. J.
  **36** (1987), no. 1, 1–40, Theorem 1 and Section 5,
  DOI `10.1512/iumj.1987.36.36001`.
* Y. Giga and R. V. Kohn, *Asymptotically self-similar blow-up of semilinear heat equations*, Comm.
  Pure Appl. Math. **38** (1985), no. 3, 297–319,
  DOI `10.1002/cpa.3160380304`.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. **35** (2015), no. 8, 3585–3626, Section 2,
  DOI `10.3934/dcds.2015.35.3585`.
-/

noncomputable section

open Laplacian MeasureTheory
open scoped Gradient

namespace LeanEval.Analysis.GigaMatsuiSasayamaSimilarityBlowUpRate

/-- Sobolev subcriticality of the power nonlinearity `|u| ^ (p - 1) * u` in spatial dimension `n`:
`1 < p` and `(n - 2) * p < n + 2`. -/
def IsSobolevSubcritical (n : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ ((n : ℝ) - 2) * p < (n : ℝ) + 2

/-- Subpower `C^1` perturbation condition relative to `|z| ^ p`: `g ∈ C^1(ℝ)` and for every
`ε > 0` there exists `C > 0` such that `|g(z)| ≤ ε * |z| ^ p + C` for all `z ∈ ℝ`. -/
def IsSubpowerPerturbation (p : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ ∀ ε > 0, ∃ C > 0, ∀ z : ℝ, |g z| ≤ ε * |z| ^ p + C

/-- Classical solution on `ℝ^n × [0, T)` of the perturbed semilinear heat equation
`∂_t u = Δ u + |u| ^ (p - 1) * u + g(u)`, bounded on `ℝ^n × [0, t₁]` for every `t₁ < T` with
uniformly bounded spatial derivatives up to order `2` and time derivative on compact interior time
subintervals `[t₀, t₁] ⊂ (0, T)`. -/
structure IsClassicalPerturbedHeatSolution {n : ℕ} (p : ℝ) (g : ℝ → ℝ) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop where
  /-- Positivity of the maximal slab time `T > 0`. -/
  T_pos : 0 < T
  /-- Joint continuity of `(x, t) ↦ u(x, t)` on `ℝ^n × [0, T)`. -/
  continuousOn_slab : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T)
  /-- Spatial `C^2` regularity at every interior time `t ∈ (0, T)`. -/
  contDiff_space : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x ↦ u x t)
  /-- Pointwise differentiability in time at every `(x, t) ∈ ℝ^n × (0, T)`. -/
  differentiableAt_time :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun τ ↦ u x τ) t
  /-- Uniform `L^∞` bound on `ℝ^n × [0, t₁]` for every `t₁ ∈ [0, T)`. -/
  bdd_on_subintervals :
    ∀ t₁ ∈ Set.Ico 0 T, ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n), |u x t| ≤ M
  /-- Uniform bounds on `∇_x u`, `D_x^2 u`, and `∂_t u` on `ℝ^n × [t₀, t₁]` for
  `0 < t₀ ≤ t₁ < T`. -/
  bdd_derivs_on_compact_time :
    ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → t₁ < T →
      ∃ M ≥ 0, ∀ t ∈ Set.Icc t₀ t₁, ∀ x : EuclideanSpace ℝ (Fin n),
        ‖∇ (fun z ↦ u z t) x‖ ≤ M ∧
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ u z t)) x‖ ≤ M ∧
          |deriv (fun τ ↦ u x τ) t| ≤ M
  /-- Pointwise validity of `∂_t u = Δ u + |u| ^ (p - 1) * u + g(u)` on `ℝ^n × (0, T)`. -/
  pde_eq :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo 0 T,
      deriv (fun τ ↦ u x τ) t =
        Δ (fun z ↦ u z t) x + |u x t| ^ (p - 1) * u x t + g (u x t)

/-- Giga–Kohn similarity profile centered at `(b, T)`:
`w_{b, T}(y, s) = exp(-s / (p - 1)) * u(b + exp(-s / 2) • y, T - exp(-s))`. -/
def similarityProfile {n : ℕ} (p T : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  Real.exp (-s / (p - 1)) * u (b + Real.exp (-s / 2) • y) (T - Real.exp (-s))

/-- **Giga–Matsui–Sasayama / Giga–Kohn Uniform Type-I Similarity Bound (`2004 / 1987`).**

Let `u` be a classical solution on `ℝ^n × [0, T)` (`n ≥ 1`) of the Sobolev-subcritical perturbed
semilinear heat equation `∂_t u = Δ u + |u| ^ (p - 1) * u + g(u)` with `g` a subpower `C^1`
perturbation. Suppose there exist `T₀ ∈ (0, T)`, `s₀ > -log T₀`, and `B ≥ 0` such that for every
intermediate terminal time `T' ∈ [T₀, T]` and every spatial center `b ∈ ℝ^n`, the rescaled
similarity profiles `w_{b, T'}` satisfy on `[s₀, ∞)` (with Gaussian weight
`ρ = TauCeti.heatKernel 1`):
1. a uniform Gaussian time-dissipation bound
   `∫ s in s₀..s₂, ∫ y, (∂_s w_{b, T'}(y, s))^2 * ρ(y) dy ds ≤ B`;
2. uniform linear domination of the `L^{p + 1}_ρ` norm by the Gaussian time dissipation;
3. uniform linear domination of the `H^1_ρ` norm by the `L^{p + 1}_ρ` norm.

Then `w_{b, T}(y, s)` is uniformly bounded on `ℝ^n × [s₀ + 1, ∞)` across all `b ∈ ℝ^n`.

References:
- Y. Giga, S. Matsui, and S. Sasayama, *Blow up rate for semilinear heat equations with subcritical
  nonlinearity*, Indiana Univ. Math. J. **53** (2004), no. 2, 483–514, Theorem 1.1 and Section 5.
- Y. Giga and R. V. Kohn, *Characterizing blowup using similarity variables*, Indiana Univ. Math. J.
  **36** (1987), no. 1, 1–40, Theorem 1 and Section 5.
- V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. **35** (2015), no. 8, 3585–3626, Section 2. -/
@[eval_problem]
theorem gigaMatsuiSasayama_similarity_blowUp_rate
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : IsSobolevSubcritical n p)
    {g : ℝ → ℝ} (hg : IsSubpowerPerturbation p g)
    {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u)
    {T₀ s₀ B : ℝ} (hT₀_pos : 0 < T₀) (hT₀_lt : T₀ < T)
    (hs₀ : -Real.log T₀ < s₀) (hB : 0 ≤ B)
    (hdiss : ∀ T' ∈ Set.Icc T₀ T, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s₂ ≥ s₀,
      ∫ s in s₀..s₂, ∫ y,
        (deriv (similarityProfile p T' u b y) s) ^ 2 * TauCeti.heatKernel 1 y ≤ B)
    (hlp : ∀ T' ∈ Set.Icc T₀ T, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s ≥ s₀,
      ∫ y, |similarityProfile p T' u b y s| ^ (p + 1) * TauCeti.heatKernel 1 y ≤
        B + B * ∫ y,
          (deriv (similarityProfile p T' u b y) s) ^ 2 * TauCeti.heatKernel 1 y)
    (hh1 : ∀ T' ∈ Set.Icc T₀ T, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s ≥ s₀,
      (∫ y, ‖∇ (fun z ↦ similarityProfile p T' u b z s) y‖ ^ 2 * TauCeti.heatKernel 1 y) +
        (∫ y, (similarityProfile p T' u b y s) ^ 2 * TauCeti.heatKernel 1 y) ≤
        B + B * ∫ y,
          |similarityProfile p T' u b y s| ^ (p + 1) * TauCeti.heatKernel 1 y) :
    ∃ C > 0, ∀ b : EuclideanSpace ℝ (Fin n), ∀ s ≥ s₀ + 1, ∀ y : EuclideanSpace ℝ (Fin n),
      |similarityProfile p T u b y s| ≤ C := by
  sorry

end LeanEval.Analysis.GigaMatsuiSasayamaSimilarityBlowUpRate
