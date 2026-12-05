import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.ShapeOperator
import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
import EvalTools.Markers

/-!
# Reilly's First Variation Formula for Euclidean Volume and Curvature Integrals

Let $K_t \subset \mathbb{R}^{n+1}$ ($n \ge 1$, $t \in I$) be a smooth 1-parameter family of compact
smooth domains with boundary $\partial K_t$ parametrized from $\partial K_{t_0}$ by a smooth map
$X(t, p)$ with $X(t_0, p) = p$, and let $\nu$ be the outward unit normal and
$\kappa = (\kappa_1, \dots, \kappa_n)$ the principal curvatures of $\partial K_t$ (with respect to
the inward normal $-\nu$, so that the unit sphere has $\kappa_i = 1$). Writing
$E_k(\kappa) = \binom{n}{k}^{-1} \sigma_k(\kappa)$ for the $k$-th normalized elementary symmetric
curvature (`TauCeti.normalizedEsymm`), the enclosed volume and curvature integrals
$$
\mathrm{Vol}(K_t), \qquad I_k(K_t) = \int_{\partial K_t} E_k(\kappa)\, d\mu^n
\quad (0 \le k \le n)
$$
satisfy the first variation formulas at $t = t_0$:
$$
\left.\frac{d}{dt}\right|_{t=t_0} \mathrm{Vol}(K_t)
  = \int_{\partial K_{t_0}} \langle \partial_t X(t_0, p), \nu(p) \rangle\, d\mu^n,
$$
$$
\left.\frac{d}{dt}\right|_{t=t_0} I_k(K_t)
  = (n - k) \int_{\partial K_{t_0}} E_{k+1}(\kappa(p))
      \langle \partial_t X(t_0, p), \nu(p) \rangle\, d\mu^n.
$$

## References

* R. C. Reilly, *Variational properties of functions of the mean curvatures for hypersurfaces in
  space forms*, *J. Differential Geom.* **8** (1973), 465–477, `doi:10.4310/jdg/1214431802`.
* J. L. Barbosa, M. do Carmo, and J. Eschenburg, *Stability of hypersurfaces of constant mean
  curvature in Riemannian manifolds*, *Math. Z.* **197** (1988), 123–138,
  `doi:10.1007/BF01161634`.
-/

namespace LeanEval.Geometry.ReillyEuclideanVariation

open Filter Function MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

/-- A smooth ($C^\infty$) orthonormal-at-0 outward boundary chart of a domain
`K ⊆ ℝ^{n+1}` at a boundary point `p`. -/
def IsEuclideanBoundaryChart {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (p : EuclideanSpace ℝ (Fin (n + 1)))
    (φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∃ r > 0, ∃ δ > 0, ∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))),
    IsOpen U ∧ p ∈ U ∧ φ 0 = p ∧
    ContDiffOn ℝ ∞ φ (Metric.ball 0 r) ∧ ContDiffOn ℝ ∞ ν (Metric.ball 0 r) ∧
    (∀ y ∈ Metric.ball 0 r, ‖ν y‖ = 1 ∧ ∀ v, ⟪fderiv ℝ φ y v, ν y⟫ = 0) ∧
    (∀ v w, ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ = ⟪v, w⟫) ∧
    InjOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ q.1 + q.2 • ν q.1)
      (Metric.ball 0 r ×ˢ Ioo (-δ) δ) ∧
    (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ q.1 + q.2 • ν q.1) ''
      (Metric.ball 0 r ×ˢ Ioo (-δ) δ) = U ∧
    ∀ y ∈ Metric.ball 0 r, ∀ s ∈ Ioo (-δ) δ, (φ y + s • ν y ∈ K ↔ s ≤ 0)

/-- A compact smooth ($C^\infty$) domain `K ⊆ ℝ^{n+1}` with nonempty interior. -/
def IsSmoothEuclideanDomain {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧ ∀ p ∈ frontier K, ∃ φ ν, IsEuclideanBoundaryChart K p φ ν

/-- Outward unit normal of `K ⊆ ℝ^{n+1}` at a smooth boundary point `p ∈ frontier K`
(totalized to `0` off smooth boundary points). -/
noncomputable def euclideanUnitNormal {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (p : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) := by
  classical
  exact if h : ∃ φ ν, IsEuclideanBoundaryChart K p φ ν
    then h.choose_spec.choose 0 else 0

/-- Principal curvatures `(κ₁, …, κₙ)` (sorted in decreasing order) of `K ⊆ ℝ^{n+1}` at a smooth
boundary point `p ∈ frontier K` with respect to the inward normal `-ν`, so that the boundary of a
round ball of radius `R` has `κᵢ = 1 / R` (totalized to `0` off smooth boundary points). -/
noncomputable def euclideanPrincipalCurvatures {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (p : EuclideanSpace ℝ (Fin (n + 1))) : Fin n → ℝ := by
  classical
  exact if h : ∃ φ ν, IsEuclideanBoundaryChart K p φ ν then
    let φ := h.choose
    let ν := h.choose_spec.choose
    let hc := h.choose_spec.choose_spec
    let htup := hc.choose_spec.2.choose_spec.2.choose_spec
    have hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric := by
      intro v w
      have h1 := ((htup.2.2.2.1.contDiffAt
        (Metric.ball_mem_nhds 0 hc.choose_spec.1)).of_le (by simp)).inner_fderiv_shapeOperator_apply_comm
        (-ν 0) v w
      rwa [htup.2.2.2.2.2.2.1, htup.2.2.2.2.2.2.1] at h1
    hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  else 0

/-- Volume `Vol(K)` of `K ⊆ ℝ^{n+1}`. -/
noncomputable def euclideanVol {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  (volume K).toReal

/-- Normalized `k`-th curvature integral `∫_{∂K} E_k(κ) dμ^n` of `K ⊆ ℝ^{n+1}`, where
`E_k(κ) = TauCeti.normalizedEsymm k κ = σ_k(κ) / binom(n, k)`. -/
noncomputable def euclideanCurvIntegral {n : ℕ} (k : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  ∫ p in frontier K, TauCeti.normalizedEsymm k (euclideanPrincipalCurvatures K p)
    ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1))))

/-- Smooth 1-parameter family of compact smooth domains `K t ⊆ ℝ^{n+1}` for `t ∈ I`, whose
boundaries `frontier (K t)` are smoothly parametrized from `frontier (K t₀)` by `X t`. -/
def IsSmoothEuclideanFamily {n : ℕ} (I : Set ℝ) (t₀ : ℝ)
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (n + 1))))
    (X : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  t₀ ∈ I ∧ (∀ t ∈ I, IsSmoothEuclideanDomain (K t)) ∧
    (∀ p ∈ frontier (K t₀), X t₀ p = p) ∧
    (∀ t ∈ I, BijOn (X t) (frontier (K t₀)) (frontier (K t))) ∧
    (∀ t ∈ I, ∀ p ∈ frontier (K t₀), ContDiffAt ℝ ∞ (Function.uncurry X) (t, p)) ∧
    ∀ t ∈ I, ∀ p ∈ frontier (K t₀), ∀ φ ν,
      IsEuclideanBoundaryChart (K t₀) p φ ν → Injective (fderiv ℝ (X t ∘ φ) 0)

/-- **Reilly's Euclidean first variation formula** (R. C. Reilly, *J. Differential Geom.* **8**
(1973), 465–477, Theorem A; J. L. Barbosa, M. do Carmo, and J. Eschenburg, *Math. Z.* **197**
(1988), 123–138): along any smooth 1-parameter family `K t ⊆ ℝ^{n+1}` (`n ≥ 1`) of compact smooth
domains parametrized on the boundary by `X t` with continuous interior/exterior persistence at
`t₀ ∈ I`, the first variations at `t₀` of the enclosed volume and the normalized `k`-th curvature
integrals (`0 ≤ k ≤ n`) are given by
`Vol'(K_{t₀}) = ∫_{∂K_{t₀}} ⟪∂_t X(t₀, p), ν(p)⟫ dμ^n` and
`I_k'(K_{t₀}) = (n - k) ∫_{∂K_{t₀}} E_{k+1}(κ(p)) ⟪∂_t X(t₀, p), ν(p)⟫ dμ^n`. -/
@[eval_problem]
theorem reilly_euclidean_variation {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {X : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hfam : IsSmoothEuclideanFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t)) :
    HasDerivWithinAt (fun t ↦ euclideanVol (K t))
      (∫ p in frontier (K t₀),
        ⟪derivWithin (fun t ↦ X t p) I t₀, euclideanUnitNormal (K t₀) p⟫
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1))))) I t₀ ∧
    ∀ k : ℕ, k ≤ n → HasDerivWithinAt (fun t ↦ euclideanCurvIntegral k (K t))
      (((n : ℝ) - k) * ∫ p in frontier (K t₀),
        TauCeti.normalizedEsymm (k + 1) (euclideanPrincipalCurvatures (K t₀) p) *
          ⟪derivWithin (fun t ↦ X t p) I t₀, euclideanUnitNormal (K t₀) p⟫
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1))))) I t₀ := by
  sorry

end LeanEval.Geometry.ReillyEuclideanVariation
