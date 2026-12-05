/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.RingTheory.Polynomial.Hermite.Real
import EvalTools.Markers

/-!
# Filippas–Kohn–Merle–Zaag Ornstein–Uhlenbeck Quadratic Trichotomy

This file states the non-autonomous quadratic Ornstein–Uhlenbeck center-manifold trichotomy and
interior parabolic smoothing theorem of Filippas–Kohn (1992), Filippas–Liu (1993), Velázquez
(1993), Merle–Zaag (1997), and Nguyen (2015) for uniformly bounded classical solutions of
$$\partial_s V = \mathcal{L} V + \bar{F}(s, V), \qquad
  \mathcal{L} u(y) = \Delta u(y) - \frac{1}{2} \langle y, \nabla u(y) \rangle + u(y)$$
on $\mathbb{R}^n \times [s_0, \infty)$ decaying to $0$ in $L^2_\rho(\mathbb{R}^n)$ and locally
uniformly on $\mathbb{R}^n$, where $\bar{F}(s, z) = c_0 z^2 + O(z^2 / s^a + |z|^3)$ ($c_0 > 0$,
$a > 0$) is $C^\infty$ with uniformly bounded derivatives on $(s_0, \infty) \times (-\delta_0,
\delta_0)$.

## References

* S. Filippas and R. V. Kohn, *Refined asymptotics for the blowup of $u_t - \Delta u = u^p$*,
  Comm. Pure Appl. Math. **45** (1992), no. 7, 821–869,
  DOI `10.1002/cpa.3160450703`.
* S. Filippas and W. X. Liu, *On the blowup of multidimensional semilinear heat equations*,
  Ann. Inst. H. Poincaré Anal. Non Linéaire **10** (1993), no. 3, 313–344, Theorem 1.1,
  DOI `10.1016/s0294-1449(16)30215-3`.
* J. J. L. Velázquez, *Classification of singularities for blowing up solutions in higher
  dimensions*, Trans. Amer. Math. Soc. **338** (1993), no. 1, 441–464, Theorem 1,
  DOI `10.1090/s0002-9947-1993-1134760-2`.
* F. Merle and H. Zaag, *Stability of the blow-up profile for equations of the type
  $u_t = \Delta u + |u|^{p - 1} u$*, Duke Math. J. **86** (1997), no. 1, 143–195, Appendix B,
  DOI `10.1215/s0012-7094-97-08605-1`.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. **35** (2015), no. 8, 3585–3626, Section 3,
  DOI `10.3934/dcds.2015.35.3585`.
-/

namespace LeanEval.Analysis.FilippasKohnMerleZaagOUQuadraticTrichotomy

open Filter Laplacian MeasureTheory Set
open scoped ContDiff Gradient Topology

/-- The shifted Ornstein–Uhlenbeck operator
$\mathcal{L} u(y) = \Delta u(y) - \frac{1}{2} \langle y, \nabla u(y) \rangle + u(y)$
on $\mathbb{R}^n$. -/
noncomputable def ornsteinUhlenbeckShiftOp {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Δ u y - (1 / 2 : ℝ) * inner ℝ y (∇ u y) + u y

/-- The 1D rescaled Hermite polynomial $\widetilde{H}_m(t) = (\sqrt{2})^m H_m(t / \sqrt{2})$,
normalized to be monic and orthogonal with respect to the Gaussian weight
$(4\pi)^{-1/2} e^{-t^2 / 4}$. -/
noncomputable def rescaledHermite (m : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt 2) ^ m * (TauCeti.hermiteℝ m).eval (t / Real.sqrt 2)

/-- The multivariate rescaled Hermite polynomial
$\widetilde{H}_\alpha(y) = \prod_{i = 1}^n \widetilde{H}_{\alpha_i}(y_i)$ on $\mathbb{R}^n$. -/
noncomputable def mvRescaledHermite {n : ℕ} (α : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, rescaledHermite (α i) (y i)

/-- Neutral quadratic Ornstein–Uhlenbeck blow-up mode of rank $l$ along an orthogonal frame $R$:
$$Q_{l, R, c_0}(y, s) = -\frac{1}{8 c_0 s} \Bigl(\sum_{j < l} (R y)_j^2 - 2 l\Bigr).$$ -/
noncomputable def quadraticNeutralMode {n : ℕ} (l : ℕ)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (c₀ s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / (8 * c₀ * s)) * ((∑ j : Fin n with j.1 < l, (R y j) ^ 2) - 2 * (l : ℝ))

/-- Higher-order exponentially decaying Ornstein–Uhlenbeck Hermite mode of degree $m$:
$$H_{m, c}(y, s) = -e^{(1 - m / 2) s} \sum_{|\alpha| = m} c_\alpha \widetilde{H}_\alpha(y).$$ -/
noncomputable def higherHermiteMode {n : ℕ} (m : ℕ)
    (c : (Fin n → ℕ) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Real.exp ((1 - (m : ℝ) / 2) * s) *
    ∑ α ∈ Finset.Nat.antidiagonalTuple n m, c α * mvRescaledHermite α y

/-- The Gaussian-weighted $L^2_\rho(\mathbb{R}^n)$ norm with weight
$\rho(y) = (4\pi)^{-n/2} e^{-\|y\|^2 / 4}$ (`TauCeti.heatKernel 1`). -/
noncomputable def gaussianL2Norm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  Real.sqrt (∫ y, (f y) ^ 2 * TauCeti.heatKernel 1 y)

/-- The $C^{k, \gamma}(K)$ Hölder norm of a function on $K \subseteq \mathbb{R}^n$:
$$\|f\|_{C^{k, \gamma}(K)} = \sum_{j = 0}^k \sup_{y \in K} \|D^j f(y)\|
  + \sup_{x, y \in K} \frac{\|D^k f(x) - D^k f(y)\|}{\|x - y\|^\gamma}.$$ -/
noncomputable def ckHolderNormOn {n : ℕ} (k : ℕ) (γ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), sSup ((fun y ↦ ‖iteratedFDeriv ℝ j f y‖) '' K)) +
    sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖iteratedFDeriv ℝ k f p.1 - iteratedFDeriv ℝ k f p.2‖ / dist p.1 p.2 ^ γ) '' (K ×ˢ K))

/-- **Filippas–Kohn / Filippas–Liu / Velázquez / Merle–Zaag / Nguyen Quadratic Ornstein–Uhlenbeck
Trichotomy (`1992–2015`).**

Let $V \colon \mathbb{R}^n \times [s_0, \infty) \to \mathbb{R}$ ($n \ge 1$, $s_0 > 0$) be a
uniformly bounded classical solution of $\partial_s V = \mathcal{L} V + \bar{F}(s, V)$ decaying to
$0$ in $L^2_\rho(\mathbb{R}^n)$ and locally uniformly on $\mathbb{R}^n$, where $\bar{F}(s, z) =
c_0 z^2 + O(z^2 / s^a + |z|^3)$ ($c_0 > 0$, $a > 0$) is jointly continuous on
$[s_0, \infty) \times [-M_V, M_V]$, $C^1$ in $z$, and $C^\infty$ with uniformly bounded derivatives
of every order on $(s_0, \infty) \times (-\delta_0, \delta_0)$. Then $V(\cdot, s)$ becomes
$C^\infty$ on every ball $B_R(0)$ for $s$ sufficiently large, and one of three asymptotic regimes
holds as $s \to +\infty$:
1. $V \equiv 0$ on $\mathbb{R}^n \times [s_0, \infty)$;
2. neutral quadratic center-manifold decay
   $V(\cdot, s) = Q_{l, R, c_0}(\cdot, s) + O(s^{-(a + 1)} + s^{-2} \log s)$ for some $1 \le l \le n$
   and $R \in O(n)$ in both $L^2_\rho(\mathbb{R}^n)$ and $C^{k, \gamma}_{\mathrm{loc}}(\mathbb{R}^n)$;
3. higher-order Hermite decay
   $V(\cdot, s) = H_{m, c}(\cdot, s) + o(e^{(1 - m / 2) s})$ for some integer $m \ge 3$ and nonzero
   homogeneous coefficient family $c = (c_\alpha)_{|\alpha| = m}$ in both $L^2_\rho(\mathbb{R}^n)$
   and $C^{k, \gamma}_{\mathrm{loc}}(\mathbb{R}^n)$. -/
@[eval_problem]
theorem filippasKohnMerleZaag_ou_quadratic_trichotomy
    {n : ℕ} (hn : 1 ≤ n) {s₀ a c₀ M_V δ₀ C_F : ℝ}
    (hs₀ : 0 < s₀) (ha : 0 < a) (hc₀ : 0 < c₀) (hMV : 0 < M_V) (hδ₀ : 0 < δ₀) (hCF : 0 < C_F)
    {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {F_bar : ℝ → ℝ → ℝ}
    (hV_cont : ContinuousOn (Function.uncurry V) (Set.univ ×ˢ Set.Ici s₀))
    (hV_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ V y s))
    (hV_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (V y) s)
    (hV_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |V y s| ≤ M_V)
    (hV_grad : ∀ s₁ ≥ s₀, ∃ M₁ ≥ 0, ∀ s ∈ Set.Icc s₀ s₁,
      ∀ y : EuclideanSpace ℝ (Fin n), ‖∇ (fun z ↦ V z s) y‖ ≤ M₁)
    (hV_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n),
      deriv (V y) s = ornsteinUhlenbeckShiftOp (fun z ↦ V z s) y + F_bar s (V y s))
    (hV_l2 : Tendsto (fun s ↦ ∫ y, (V y s) ^ 2 * TauCeti.heatKernel 1 y) atTop (𝓝 0))
    (hV_loc : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      TendstoUniformlyOn (fun s y ↦ V y s) 0 atTop K)
    (hF_cont : ContinuousOn (Function.uncurry F_bar) (Set.Ici s₀ ×ˢ Set.Icc (-M_V) M_V))
    (hF_c1 : ∀ s ≥ s₀, ContDiff ℝ 1 (F_bar s))
    (hF_quad : ∀ s ≥ s₀, ∀ z : ℝ, |z| ≤ M_V →
      |F_bar s z - c₀ * z ^ 2| ≤ C_F * (z ^ 2 / s ^ a + |z| ^ 3))
    (hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F_bar)
      (Set.Ioi s₀ ×ˢ Set.Ioo (-δ₀) δ₀))
    (hF_derivs : ∀ k : ℕ, ∃ B_k ≥ 0, ∀ p_pt ∈ Set.Ioi s₀ ×ˢ Set.Ioo (-δ₀) δ₀,
      ‖iteratedFDeriv ℝ k (Function.uncurry F_bar) p_pt‖ ≤ B_k) :
    (∀ R_ball > 0, ∃ s_R ≥ s₀, ∀ s ≥ s_R,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y ↦ V y s) (Metric.ball 0 R_ball)) ∧
    ((∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), V y s = 0) ∨
      (∃ (l : ℕ) (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
        1 ≤ l ∧ l ≤ n ∧ (∃ C > 0, ∃ s₁ ≥ s₀, ∀ s ≥ s₁, gaussianL2Norm
          (fun y ↦ V y s - quadraticNeutralMode l R c₀ s y) ≤
            C * (1 / s ^ (a + 1) + Real.log s / s ^ 2)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∃ C > 0, ∃ s₁ ≥ s₀, ∀ s ≥ s₁,
            ckHolderNormOn k γ K (fun y ↦ V y s - quadraticNeutralMode l R c₀ s y) ≤
              C * (1 / s ^ (a + 1) + Real.log s / s ^ 2))) ∨
      (∃ (m : ℕ) (c : (Fin n → ℕ) → ℝ), 3 ≤ m ∧
        (∃ α ∈ Finset.Nat.antidiagonalTuple n m, c α ≠ 0) ∧
        Tendsto (fun s ↦ Real.exp (((m : ℝ) / 2 - 1) * s) * gaussianL2Norm
          (fun y ↦ V y s - higherHermiteMode m c s y)) atTop (𝓝 0) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → Tendsto (fun s ↦
            Real.exp (((m : ℝ) / 2 - 1) * s) * ckHolderNormOn k γ K
              (fun y ↦ V y s - higherHermiteMode m c s y)) atTop (𝓝 0)))) := by
  sorry

end LeanEval.Analysis.FilippasKohnMerleZaagOUQuadraticTrichotomy
