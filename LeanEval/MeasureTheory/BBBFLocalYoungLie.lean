import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.Haar.Basic
import EvalTools.Markers

/-!
# Local Sharp Young Inequality on Connected Lie Groups

This file formalizes Corollary 2.4 of Bennett, Bez, Buschenhenke, Cowling, and Flock (2020),
establishing the local sharp modular-twisted Young convolution inequality on connected
finite-dimensional real Lie groups for interior exponents:

Let $G$ be a connected $d$-dimensional smooth real Lie group equipped with a left Haar measure
$\mu$, and let $1 < p_1, p_2 < \infty$ satisfy $1 < p_1^{-1} + p_2^{-1}$ with
$p = (p_1^{-1} + p_2^{-1} - 1)^{-1}$. For every $Y_0 > Y_{\mathbb{R}^d}(p_1, p_2)$ strictly
exceeding Beckner's $d$-dimensional Euclidean sharp Young constant, there exists an open
neighborhood $V \ni 1$ of the identity such that for all measurable functions
$\varphi_1, \varphi_2 : G \to \mathbb{C}$ vanishing outside $V$,
$$\|\varphi_1 \star_{p_1} \varphi_2\|_{L^p(\mu)} \le
  Y_0 \|\varphi_1\|_{L^{p_1}(\mu)} \|\varphi_2\|_{L^{p_2}(\mu)},$$
where $\varphi_1 \star_{p_1} \varphi_2$ is the modular-character-twisted convolution
$$(\varphi_1 \star_{p_1} \varphi_2)(g') =
  \int_G \varphi_1(g)\,\varphi_2(g^{-1} g')\,\Delta(g^{-1} g')^{1 - p_1^{-1}}\,d\mu(g)$$
with $\Delta(y) = c(y)^{-1}$ for Mathlib's modular character `Measure.modularCharacter`.

## References

- J. Bennett, N. Bez, S. Buschenhenke, M. G. Cowling, and T. C. Flock,
  *On the nonlinear Brascamp–Lieb inequality*, Duke Math. J. **169** (2020), no. 17, 3291–3338,
  DOI `10.1215/00127094-2020-0027`, Corollary 2.4 (`MR4173156`).
-/

namespace LeanEval.MeasureTheory.BBBFLocalYoungLie

open _root_.MeasureTheory
open scoped ContDiff ENNReal Manifold

/-- Beckner's squared exponent factor on extended nonnegative exponents: `1` when `p ≤ 1` or
`p = ⊤`, and `r ^ (1 / r) / r' ^ (1 / r')` with `r = p.toReal` and conjugate exponent
`r' = r / (r - 1)` when `1 < p < ⊤`. -/
noncomputable def becknerFactor (p : ℝ≥0∞) : ℝ :=
  if p ≤ 1 ∨ p = ⊤ then 1
  else
    let r := p.toReal
    let r' := r / (r - 1)
    r ^ (1 / r) / r' ^ (1 / r')

/-- Beckner's `d`-dimensional Euclidean sharp Young convolution constant `Y_{ℝ^d}(p₁, p₂)` for
exponents `p₁, p₂ : ℝ≥0∞` and target exponent `p = (p₁⁻¹ + p₂⁻¹ - 1)⁻¹`. -/
noncomputable def becknerEuclideanYoungConst (p₁ p₂ : ℝ≥0∞) (d : ℕ) : ℝ :=
  (becknerFactor p₁ * becknerFactor p₂ / becknerFactor (p₁⁻¹ + p₂⁻¹ - 1)⁻¹) ^ ((d : ℝ) / 2)

/-- Modular-character-twisted convolution on a locally compact topological group `G`:
`(φ₁ ⋆_{p₁} φ₂)(g') = ∫ g, φ₁ g * φ₂ (g⁻¹ * g') * Δ(g⁻¹ * g') ^ (1 - p₁⁻¹) ∂μ`,
where `Δ(y) = (Measure.modularCharacter y : ℝ)⁻¹` is the classical modular function satisfying
`μ (A * y) = Δ(y) * μ A` for a left Haar measure `μ`. -/
noncomputable def modularTwistedConv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    (p₁ : ℝ≥0∞) (μ : Measure G) (φ₁ φ₂ : G → ℂ) (g' : G) : ℂ :=
  ∫ g, φ₁ g * φ₂ (g⁻¹ * g') *
    (((Measure.modularCharacter (g⁻¹ * g') : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal) : ℝ) : ℂ) ∂μ

/-- **Local sharp Young inequality on connected Lie groups (interior exponents)**
(J. Bennett, N. Bez, S. Buschenhenke, M. G. Cowling, and T. C. Flock,
*On the nonlinear Brascamp–Lieb inequality*, Duke Math. J. **169** (2020), no. 17, 3291–3338,
DOI `10.1215/00127094-2020-0027`, Corollary 2.4).

On any connected `d`-dimensional Hausdorff smooth real Lie group `G` equipped with a left Haar
measure `μ`, for interior exponents `1 < p₁, p₂ < ⊤` with `1 < p₁⁻¹ + p₂⁻¹` and any constant
`Y₀ > becknerEuclideanYoungConst p₁ p₂ d`, there exists an open neighborhood `V` of `1 : G`
such that the modular-twisted Young inequality with constant `Y₀` holds for all measurable
functions `φ₁, φ₂ : G → ℂ` vanishing outside `V`. -/
@[eval_problem]
theorem bbbf_local_young_connected_interior
    {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [ConnectedSpace G] [SecondCountableTopology G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₁_top : p₁ < ⊤) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ⊤)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) {Y₀ : ℝ}
    (hY₀ : becknerEuclideanYoungConst p₁ p₂ d < Y₀) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ φ₁ φ₂ : G → ℂ, Measurable φ₁ → Measurable φ₂ →
        (∀ x, x ∉ V → φ₁ x = 0) → (∀ x, x ∉ V → φ₂ x = 0) →
        eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ ≤
          ENNReal.ofReal Y₀ * eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  sorry

end LeanEval.MeasureTheory.BBBFLocalYoungLie
