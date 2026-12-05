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
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Giga–Kohn Self-Similar Blow-Up Rigidity and Nondegeneracy

This module states the Giga–Kohn (1985, 1987, 1989) and Nguyen (2015) self-similar blow-up
rigidity and nondegeneracy theorem for Sobolev-subcritical perturbed semilinear heat equations
$$\partial_t u = \Delta u + |u|^{p - 1} u + g(u)$$
on $\mathbb{R}^n \times [0, T)$ ($n \ge 1$), where $1 < p$ satisfies $(n - 2) p < n + 2$ and
$g \in C^1(\mathbb{R})$ is a subpower perturbation ($|g(z)| \le \varepsilon |z|^p + C_\varepsilon$
for every $\varepsilon > 0$).

Given a classical finite-time blow-up solution $u$ with blow-up point $b_0 \in \mathbb{R}^n$ at
time $T > 0$, if the Giga–Kohn similarity profile
$$w_{b_0}(y, s) = e^{-s / (p - 1)} u\bigl(b_0 + e^{-s / 2} y,\, T - e^{-s}\bigr)$$
is uniformly bounded on $\mathbb{R}^n \times [s_0, \infty)$ ($s_0 > -\log T$) and has finite
Gaussian time dissipation with respect to the unit-time heat kernel
$\rho(y) = (4 \pi)^{-n / 2} e^{-\|y\|^2 / 4}$ (`TauCeti.heatKernel 1`), then there exists a sign
$\sigma \in \{1, -1\}$ such that $w_{b_0}(\cdot, s) \to \sigma \kappa(p)$ as $s \to +\infty$ both
in $L^2_\rho(\mathbb{R}^n)$ and uniformly on every compact subset $K \subseteq \mathbb{R}^n$, where
$\kappa(p) = (p - 1)^{-1 / (p - 1)}$.

## References

* Y. Giga and R. V. Kohn, *Asymptotically self-similar blow-up of semilinear heat equations*,
  Comm. Pure Appl. Math. **38** (1985), no. 3, 297–319,
  DOI `10.1002/cpa.3160380304`.
* Y. Giga and R. V. Kohn, *Characterizing blowup using similarity variables*, Indiana Univ. Math.
  J. **36** (1987), no. 1, 1–40, Theorem 1 and Section 5,
  DOI `10.1512/iumj.1987.36.36001`.
* Y. Giga and R. V. Kohn, *Nondegeneracy of blowup for semilinear heat equations*, Comm. Pure
  Appl. Math. **42** (1989), no. 6, 845–884, Theorem 2.1 and Theorem 5.2,
  DOI `10.1002/cpa.3160420607`.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. **35** (2015), no. 8, 3585–3626, Section 2,
  DOI `10.3934/dcds.2015.35.3585`.
-/

noncomputable section

open Laplacian MeasureTheory
open scoped Gradient Topology

namespace LeanEval.Analysis.GigaKohnSimilarityBlowUpLimit

/-- Sobolev subcriticality of the power nonlinearity `|u| ^ (p - 1) * u` in spatial dimension `n`:
`1 < p` and `(n - 2) * p < n + 2`. -/
def IsSobolevSubcritical (n : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ ((n : ℝ) - 2) * p < (n : ℝ) + 2

/-- The spatially homogeneous ODE blow-up profile constant `κ(p) = (p - 1) ^ (-1 / (p - 1))`. -/
def blowUpKappa (p : ℝ) : ℝ :=
  (p - 1) ^ (-(1 / (p - 1)))

/-- Subpower `C¹` perturbation condition relative to `|z| ^ p`: `g ∈ C¹(ℝ)` and for every `ε > 0`
there exists `C > 0` such that `|g(z)| ≤ ε * |z| ^ p + C` for all `z ∈ ℝ`. -/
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
  /-- Spatial `C²` regularity at every interior time `t ∈ (0, T)`. -/
  contDiff_space : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x ↦ u x t)
  /-- Pointwise differentiability in time at every `(x, t) ∈ ℝ^n × (0, T)`. -/
  differentiableAt_time :
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun τ ↦ u x τ) t
  /-- Uniform `L∞` bound on `ℝ^n × [0, t₁]` for every `t₁ ∈ [0, T)`. -/
  bdd_on_subintervals :
    ∀ t₁ ∈ Set.Ico 0 T, ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin n), |u x t| ≤ M
  /-- Uniform bounds on `∇_x u`, `D_x² u`, and `∂_t u` on `ℝ^n × [t₀, t₁]` for `0 < t₀ ≤ t₁ < T`. -/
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

/-- Spatial supremum norm `sup_{x ∈ ℝ^n} |f(x)|` of a scalar function on `ℝ^n`. -/
def spatialSupNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |f x|)

/-- Finite-time `L∞(ℝ^n)` blow-up at `T > 0`: `lim_{t → T⁻} ‖u(·, t)‖_{L∞(ℝ^n)} = +∞`. -/
def IsFiniteTimeBlowUp {n : ℕ} (T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  0 < T ∧ Filter.Tendsto (fun t ↦ spatialSupNorm (fun x ↦ u x t)) (𝓝[<] T) Filter.atTop

/-- Blow-up point `b ∈ ℝ^n` at time `T`: existence of a sequence `(x_k, t_k) ∈ ℝ^n × [0, T)` with
`x_k → b`, `t_k → T`, and `|u(x_k, t_k)| → +∞`. -/
def IsBlowUpPoint {n : ℕ} (T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (x_seq : ℕ → EuclideanSpace ℝ (Fin n)) (t_seq : ℕ → ℝ),
    (∀ k, t_seq k ∈ Set.Ico 0 T) ∧
      Filter.Tendsto x_seq Filter.atTop (𝓝 b) ∧
      Filter.Tendsto t_seq Filter.atTop (𝓝 T) ∧
      Filter.Tendsto (fun k ↦ |u (x_seq k) (t_seq k)|) Filter.atTop Filter.atTop

/-- Giga–Kohn similarity profile centered at `(b, T)`:
`w_b(y, s) = exp(-s / (p - 1)) * u(b + exp(-s / 2) • y, T - exp(-s))`. -/
def similarityProfile {n : ℕ} (p T : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  Real.exp (-s / (p - 1)) * u (b + Real.exp (-s / 2) • y) (T - Real.exp (-s))

/-- **Giga–Kohn Self-Similar Blow-Up Rigidity and Nondegeneracy (`1985 / 1987 / 1989 / 2015`).**
Let `u` be a classical finite-time blow-up solution on `ℝ^n × [0, T)` (`n ≥ 1`) of the
Sobolev-subcritical perturbed semilinear heat equation `∂_t u = Δ u + |u| ^ (p - 1) * u + g(u)`
with subpower `C¹` perturbation `g`, and let `b₀ ∈ ℝ^n` be a blow-up point of `u` at time `T`. If
the similarity profile `w_{b₀}` centered at `(b₀, T)` is uniformly bounded on `ℝ^n × [s₀, ∞)`
(`s₀ > -log T`) and has finite Gaussian time dissipation against `TauCeti.heatKernel 1`, then there
exists a sign `σ ∈ {1, -1}` such that `w_{b₀}(·, s) → σ * κ(p)` as `s → +∞` both in `L²_ρ(ℝ^n)`
and uniformly on every compact subset `K ⊆ ℝ^n`.

References:
- Y. Giga and R. V. Kohn, *Asymptotically self-similar blow-up of semilinear heat equations*,
  Comm. Pure Appl. Math. **38** (1985), no. 3, 297–319.
- Y. Giga and R. V. Kohn, *Characterizing blowup using similarity variables*, Indiana Univ. Math.
  J. **36** (1987), no. 1, 1–40, Theorem 1 and Section 5.
- Y. Giga and R. V. Kohn, *Nondegeneracy of blowup for semilinear heat equations*, Comm. Pure
  Appl. Math. **42** (1989), no. 6, 845–884, Theorem 2.1 and Theorem 5.2.
- V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. **35** (2015), no. 8, 3585–3626, Section 2. -/
@[eval_problem]
theorem gigaKohn_similarity_blowUp_limit
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : IsSobolevSubcritical n p)
    {g : ℝ → ℝ} (hg : IsSubpowerPerturbation p g)
    {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsClassicalPerturbedHeatSolution p g T u)
    (hbu : IsFiniteTimeBlowUp T u)
    {b₀ : EuclideanSpace ℝ (Fin n)} (hb₀ : IsBlowUpPoint T u b₀)
    {s₀ M B : ℝ} (hs₀ : -Real.log T < s₀) (hM : 0 < M) (hB : 0 ≤ B)
    (hbdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n),
      |similarityProfile p T u b₀ y s| ≤ M)
    (hdiss : ∀ s₂ ≥ s₀,
      ∫ s in s₀..s₂, ∫ y,
        (deriv (similarityProfile p T u b₀ y) s) ^ 2 * TauCeti.heatKernel 1 y ≤ B) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Filter.Tendsto (fun s ↦ ∫ y,
        (similarityProfile p T u b₀ y s - σ * blowUpKappa p) ^ 2 *
          TauCeti.heatKernel 1 y) Filter.atTop (𝓝 0) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        TendstoUniformlyOn (fun s y ↦ similarityProfile p T u b₀ y s)
          (fun _ ↦ σ * blowUpKappa p) Filter.atTop K := by
  sorry

end LeanEval.Analysis.GigaKohnSimilarityBlowUpLimit
