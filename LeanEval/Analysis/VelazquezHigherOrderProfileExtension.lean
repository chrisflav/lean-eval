import EvalTools.Markers
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.RingTheory.Polynomial.Hermite.Real

/-!
# Higher-Order Flat Blow-Up Profile Extension for Perturbed Semilinear Heat Equations

This module states the Velázquez (1992, 1993) and Nguyen (2015) higher-order flat blow-up profile
extension theorem for Sobolev-subcritical perturbed semilinear heat equations in similarity
variables
$$\partial_s w = \Delta w - \frac{1}{2} y \cdot \nabla w - \frac{w}{p - 1} + |w|^{p - 1} w
  + e^{-\frac{p s}{p - 1}} g\bigl(e^{\frac{s}{p - 1}} w\bigr)$$
on $\mathbb{R}^n \times [s_0, \infty)$.

If a uniformly bounded classical solution $w$ converging locally uniformly to the ODE equilibrium
$\kappa(p) = (p - 1)^{-1 / (p - 1)}$ deviates from an ODE reference trajectory $\varphi(s) \to
\kappa(p)$ at an exponentially decaying higher-order Hermite mode
$$w(\cdot, s) - \varphi(s) = -e^{(1 - m / 2) s} \sum_{|\alpha| = m} c_\alpha \widetilde{H}_\alpha
  + o\bigl(e^{(1 - m / 2) s}\bigr)$$
in $L^2_\rho(\mathbb{R}^n)$ for some integer $m \ge 3$ and nonzero homogeneous coefficient family
$(c_\alpha)_{|\alpha| = m}$, then $m$ must be even, the homogeneous degree-$m$ polynomial
$P(\xi) = \sum_{|\alpha| = m} c_\alpha \xi^\alpha$ is everywhere nonnegative, and $w$ extends to
the outer spatial scale $|y| \sim e^{(1 / 2 - 1 / m) s}$ with uniform convergence on every closed
ball $|\xi| \le K_0$:
$$w\bigl(e^{(1 / 2 - 1 / m) s} \xi, s\bigr) \to
  \kappa(p) \bigl(1 + \kappa(p)^{-p} P(\xi)\bigr)^{-1 / (p - 1)}.$$

## References

* J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*, Comm.
  Partial Differential Equations **17** (1992), no. 9–10, 1567–1596, Theorem 2 and Proposition 2.6,
  https://doi.org/10.1080/03605309208820896.
* J. J. L. Velázquez, *Classification of singularities for blowing up solutions in higher
  dimensions*, Trans. Amer. Math. Soc. **338** (1993), no. 1, 441–464, Theorem 1,
  https://doi.org/10.2307/2154464.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. **35** (2015), no. 8, 3585–3626, Section 3,
  Proposition 3.4, https://doi.org/10.3934/dcds.2015.35.3585.
-/

noncomputable section

open Laplacian MeasureTheory
open scoped Gradient InnerProductSpace Topology

namespace LeanEval.Analysis.VelazquezHigherOrderProfileExtension

/-- Sobolev subcriticality of the power nonlinearity `|u| ^ (p - 1) * u` in spatial dimension `n`:
`1 < p` and `(n - 2) * p < n + 2`. -/
def IsSobolevSubcritical (n : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ ((n : ℝ) - 2) * p < (n : ℝ) + 2

/-- The spatially homogeneous ODE blow-up equilibrium `κ(p) = (p - 1) ^ (-1 / (p - 1))`. -/
def blowUpKappa (p : ℝ) : ℝ :=
  (p - 1) ^ (-(1 / (p - 1)))

/-- The Ornstein–Uhlenbeck drift operator `ℒ₀ u(y) = Δ u(y) - (1 / 2) * ⟪y, ∇ u(y)⟫_ℝ` on
`ℝ^n`. -/
def ornsteinUhlenbeckDriftOp {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Δ u y - (1 / 2 : ℝ) * ⟪y, ∇ u y⟫_ℝ

/-- The 1D monic rescaled Hermite polynomial `H̃_m(t) = (√2)^m * He_m(t / √2)`, orthogonal with
respect to the unit-time Gaussian heat kernel `(4π)^(-1/2) exp(-t² / 4)` and satisfying
`h''(t) - (t / 2) h'(t) = -(m / 2) h(t)`. -/
def rescaledHermite (m : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt 2) ^ m * (TauCeti.hermiteℝ m).eval (t / Real.sqrt 2)

/-- The multivariate monic rescaled Hermite polynomial `H̃_α(y) = ∏_{i = 1}^n H̃_{α_i}(y_i)` on
`ℝ^n`. -/
def mvRescaledHermite {n : ℕ} (α : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, rescaledHermite (α i) (y i)

/-- The higher-order exponentially decaying Ornstein–Uhlenbeck Hermite mode of degree `m`:
`H_{m, c}(y, s) = -exp((1 - m / 2) * s) * ∑_{|α| = m} c_α * H̃_α(y)`. -/
def higherHermiteMode {n : ℕ} (m : ℕ) (c : (Fin n → ℕ) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Real.exp ((1 - (m : ℝ) / 2) * s) *
    ∑ α ∈ Finset.Nat.antidiagonalTuple n m, c α * mvRescaledHermite α y

/-- **Velázquez–Nguyen Higher-Order Flat Blow-Up Profile Extension (`1992 / 1993 / 2015`).**
Let `n ≥ 1`, let `p > 1` be Sobolev-subcritical in dimension `n` (`IsSobolevSubcritical n p`),
and let `a, δ, M₀, C_g > 0`, `s₀ ≥ 1`, and `m ≥ 3`. Let `w : ℝ^n × [s₀, ∞) → ℝ` be a uniformly
bounded classical solution of the rescaled perturbed similarity equation converging locally
uniformly to `κ(p)`, and let `φ : [s₀, ∞) → (0, ∞)` solve the spatially homogeneous ODE with
`φ(s) → κ(p)`, where `g ∈ C¹(ℝ)` satisfies `O(s^(-a))` rescaled decay of `g` and `g'` and the
linearized potential `ω(s) = p * (φ(s)^(p - 1) - κ(p)^(p - 1)) + e^(-s) * g'(e^(s / (p - 1)) *
φ(s))` satisfies the integrable decay bound `|ω(s)| ≤ C_g / s^(1 + δ)`.

If `w(·, s) - φ(s) = H_{m, c}(·, s) + o(e^((1 - m / 2) s))` in `L²_ρ(ℝ^n)` (with Gaussian weight
`ρ = TauCeti.heatKernel 1`) for some nonzero homogeneous degree-`m` coefficient family `c`, then
`m` is even, the homogeneous polynomial `P(ξ) = ∑_{|α| = m} c_α ξ^α` is nonnegative everywhere on
`ℝ^n`, and `w(e^((1 / 2 - 1 / m) s) • ξ, s)` converges uniformly on every closed ball `‖ξ‖ ≤ K₀`
to the outer flat blow-up profile `κ(p) * (1 + κ(p)^(-p) * P(ξ))^(-1 / (p - 1))`.

References:
- J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*, Comm.
  Partial Differential Equations **17** (1992), no. 9–10, 1567–1596, Theorem 2 and Proposition 2.6.
- J. J. L. Velázquez, *Classification of singularities for blowing up solutions in higher
  dimensions*, Trans. Amer. Math. Soc. **338** (1993), no. 1, 441–464, Theorem 1.
- V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. **35** (2015), no. 8, 3585–3626, Section 3,
  Proposition 3.4. -/
@[eval_problem]
theorem velazquez_higherOrder_profile_extension
    {n : ℕ} (hn : 1 ≤ n) {p a δ s₀ M₀ C_g : ℝ}
    (hp : IsSobolevSubcritical n p) (ha : 0 < a) (hδ : 0 < δ)
    (hs₀ : 1 ≤ s₀) (hM₀ : 0 < M₀) (hCg : 0 < C_g) {m : ℕ} (hm : 3 ≤ m)
    {g : ℝ → ℝ} (hg_c1 : ContDiff ℝ 1 g)
    (hg_bdd : ∀ s ≥ s₀, ∀ z : ℝ, |z| ≤ M₀ →
      |Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * z)| ≤ C_g / s ^ a)
    (hg'_bdd : ∀ s ≥ s₀, ∀ z ∈ Set.Icc (blowUpKappa p / 2) (2 * blowUpKappa p),
      |Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * z)| ≤ C_g / s ^ a)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Ici s₀))
    (hw_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ w y s))
    (hw_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (w y) s)
    (hw_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |w y s| ≤ M₀)
    (hw_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n),
      deriv (w y) s =
        ornsteinUhlenbeckDriftOp (fun z ↦ w z s) y - w y s / (p - 1) +
          |w y s| ^ (p - 1) * w y s +
          Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * w y s))
    {φ : ℝ → ℝ} (hφ_diff : DifferentiableOn ℝ φ (Set.Ici s₀))
    (hφ_pos : ∀ s ≥ s₀, 0 < φ s)
    (hφ_lim : Filter.Tendsto φ Filter.atTop (𝓝 (blowUpKappa p)))
    (hφ_ode : ∀ s > s₀,
      deriv φ s =
        -φ s / (p - 1) + (φ s) ^ p +
          Real.exp (-p * s / (p - 1)) * g (Real.exp (s / (p - 1)) * φ s))
    (hω_bdd : ∀ s ≥ s₀,
      |p * ((φ s) ^ (p - 1) - (blowUpKappa p) ^ (p - 1)) +
        Real.exp (-s) * deriv g (Real.exp (s / (p - 1)) * φ s)| ≤ C_g / s ^ (1 + δ))
    (hw_loc : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      TendstoUniformlyOn (fun s y ↦ w y s) (fun _ ↦ blowUpKappa p) Filter.atTop K)
    {c : (Fin n → ℕ) → ℝ}
    (hc_ne : ∃ α ∈ Finset.Nat.antidiagonalTuple n m, c α ≠ 0)
    (hw_asymp : Filter.Tendsto (fun s ↦
      Real.exp (((m : ℝ) / 2 - 1) * s) *
        Real.sqrt (∫ y, (w y s - φ s - higherHermiteMode m c s y) ^ 2 *
          TauCeti.heatKernel 1 y)) Filter.atTop (𝓝 0)) :
    Even m ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        0 ≤ ∑ α ∈ Finset.Nat.antidiagonalTuple n m, c α * ∏ i, ξ i ^ α i) ∧
      ∀ K₀ > 0,
        TendstoUniformlyOn
          (fun s ξ ↦ w (Real.exp ((1 / 2 - 1 / (m : ℝ)) * s) • ξ) s)
          (fun ξ ↦ blowUpKappa p * (1 + (blowUpKappa p) ^ (-p) *
            ∑ α ∈ Finset.Nat.antidiagonalTuple n m, c α * ∏ i, ξ i ^ α i) ^ (-(1 / (p - 1))))
          Filter.atTop (Metric.closedBall 0 K₀) := by
  sorry

end LeanEval.Analysis.VelazquezHigherOrderProfileExtension
