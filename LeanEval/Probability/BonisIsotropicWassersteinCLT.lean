import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Probability.Moments.Covariance
import EvalTools.Markers

namespace LeanEval.Probability.BonisIsotropicWassersteinCLT

/-!
# Bonis's isotropic multivariate quadratic Wasserstein central limit theorem

Thomas Bonis (*Probab. Theory Relat. Fields* **178** (2020), no. 3–4, 827–860, Theorem 1)
proved an optimal-rate non-asymptotic multivariate central limit theorem in the quadratic
Wasserstein distance $W_2$: there exists a universal constant $C > 0$ such that for all dimensions
$N \ge 1$, sample sizes $k \ge 1$, and centered isotropic Borel probability measures $\mu$ on
$\mathbb{R}^N$ with finite fourth moment $\int \|y\|_2^4 \,\mathrm{d}\mu(y) < \infty$, the law
$S_k(\mu)$ of the normalized independent sum $k^{-1/2} \sum_{i=1}^k Y_i$ ($Y_i \sim \mu$ i.i.d.)
satisfies

$$W_2\bigl(S_k(\mu), \mathcal{N}(0, I_N)\bigr)^2 \le
  C\,\frac{\sqrt{N}}{k}\,\|M_4(\mu)\|_{\mathrm{HS}},$$

where $M_4(\mu) \in \mathbb{R}^{N \times N}$ is the fourth-moment matrix
$M_4(\mu)_{ij} = \int y_i y_j \|y\|_2^2 \,\mathrm{d}\mu(y)$ equipped with the Frobenius
(Hilbert–Schmidt) norm.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Frobenius

/-- Law of the normalized independent sum `k^(-1/2) ∑_{i=0}^{k-1} Y_i` for `Y_0, ..., Y_{k-1}`
drawn independently from `μ`. -/
noncomputable def iidScaledSumLaw {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (μ : Measure E) (k : ℕ) : Measure E :=
  (Measure.pi fun _ : Fin k ↦ μ).map
    (fun x : Fin k → E ↦ (Real.sqrt (k : ℝ))⁻¹ • ∑ i : Fin k, x i)

/-- Fourth-moment matrix `M_4(μ) ∈ ℝ^(ι × ι)` of a measure `μ` on `EuclideanSpace ℝ ι`, with
entries `M_4(μ)_{ij} = ∫ y_i y_j ‖y‖_2^2 dμ(y)`. -/
noncomputable def fourthMomentMatrix {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ y, y.ofLp i * y.ofLp j * ‖y‖ ^ 2 ∂μ

/-- **Bonis's isotropic multivariate quadratic Wasserstein central limit theorem**
(T. Bonis, *Probab. Theory Relat. Fields* **178** (2020), no. 3–4, 827–860, Theorem 1):
there exists a universal constant `C > 0` such that for all dimensions `N ≥ 1`, sample sizes
`k ≥ 1`, and centered isotropic Borel probability measures `μ` on `ℝ^N` with finite fourth moment
`∫ ‖y‖^4 dμ(y) < ∞`, the normalized `k`-sample independent sum law `S_k(μ)` satisfies
`W_2(S_k(μ), N(0, I_N))^2 ≤ C * (√N / k) * ‖M_4(μ)‖_HS`, where `M_4(μ)` is equipped with the
Frobenius (Hilbert–Schmidt) norm. -/
@[eval_problem]
theorem bonis_isotropic_wasserstein_clt :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
        1 ≤ N → 1 ≤ k → IsProbabilityMeasure μ →
        (∫ y, y ∂μ = 0) →
        TauCeti.covMatrix μ = 1 →
        Integrable (fun y ↦ ‖y‖ ^ 4) μ →
        TauCeti.wassersteinEDist 2 (iidScaledSumLaw μ k)
            (stdGaussian (EuclideanSpace ℝ (Fin N))) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C * (Real.sqrt (N : ℝ) / (k : ℝ)) * ‖fourthMomentMatrix μ‖) := by
  sorry

end LeanEval.Probability.BonisIsotropicWassersteinCLT
