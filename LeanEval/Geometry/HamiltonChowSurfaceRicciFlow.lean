import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import EvalTools.Markers

/-!
# Hamilton–Chow Global Existence and Convergence of Normalized Ricci Flow on Surfaces

For every smooth (`C^∞`) Riemannian metric `g₀` on a compact, connected, boundaryless smooth
`2`-manifold `M`, there exist a global smooth normalized Ricci flow `g(t)` on `[0, ∞)` with
`g(0) = g₀`, solving `∂_t g = -2 Ric_g + (2 / n) r_g g` (with `n = 2` and `r_g` the average scalar
curvature), and a smooth limiting Riemannian metric `g_bar` of constant scalar curvature equal to
the initial average scalar curvature `r_{g₀}`, such that `g(t)` converges uniformly in metric ratio
to `g_bar` as `t → ∞`.

This theorem was proved by R. S. Hamilton (1988) for surfaces with nonpositive Euler characteristic
and for metrics of positive curvature on `S²`, and completed by B. Chow (1991) for arbitrary smooth
metrics on `S²` (with non-orientable surfaces covered via their orientable double cover); see also
B. Chow and D. Knopf (2004), Chapter 5, Theorem 5.1.

The Riemannian metric, smooth metric family, Ricci tensor, scalar curvature, and Riemannian volume
definitions are reused directly from Mathlib and TauCeti (`Bundle.ContMDiffRiemannianMetric`,
`TauCeti.IsSmoothMetricFamilyOn`, `Bundle.ContMDiffRiemannianMetric.ricciTensor`,
`Bundle.ContMDiffRiemannianMetric.scalarCurvature`, `TauCeti.riemannianVolume`, and
`TauCeti.riemannianTotalVolume`), with only `averageScalarCurvature` and `IsNormalizedRicciFlowOn`
defined locally (the latter following `TauCeti.IsRicciFlowOn`).

## References

* R. S. Hamilton, *The Ricci flow on surfaces*, in *Mathematics and General Relativity*,
  *Contemp. Math.* **71**, Amer. Math. Soc., Providence, RI, 1988, pp. 237–262,
  `doi:10.1090/conm/071/954419`.
* B. Chow, *The Ricci flow on the 2-sphere*, *J. Differential Geom.* **33** (1991), no. 2,
  325–334, `doi:10.4310/jdg/1214446319`.
* B. Chow and D. Knopf, *The Ricci Flow: An Introduction*, *Math. Surveys Monogr.* **110**,
  Amer. Math. Soc., Providence, RI, 2004, Chapter 5, Theorem 5.1, `doi:10.1090/surv/110`.
-/

namespace LeanEval.Geometry.HamiltonChowSurfaceRicciFlow

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

variable (I M) in
/-- The average scalar curvature `r_g = (∫_M R_g dV_g) / Vol(M, g)` of a smooth Riemannian metric
`g` on a compact smooth manifold `M`. -/
noncomputable def averageScalarCurvature
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : ℝ :=
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  (∫ x : M, g.scalarCurvature x ∂TauCeti.riemannianVolume I M) /
    TauCeti.riemannianTotalVolume I M

/-- A smooth `1`-parameter family of Riemannian metrics `g` satisfies the **normalized Ricci flow**
equation `∂_t g = -2 Ric_g + (2 / n) r_g g` on a time set `s : Set ℝ`, where `n = finrank ℝ E` and
`r_g` is the average scalar curvature `averageScalarCurvature I M (g t)`. -/
structure IsNormalizedRicciFlowOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop where
  /-- Joint `C^∞` smoothness of `(t, x) ↦ g(t)_x` on `s ×ˢ Set.univ`. -/
  isSmoothMetricFamilyOn : TauCeti.IsSmoothMetricFamilyOn g s
  /-- Pointwise normalized Ricci flow PDE within `s`. -/
  hasDerivWithinAt (t : ℝ) (ht : t ∈ s) (x : M) (u v : TangentSpace I x) :
    HasDerivWithinAt (fun q ↦ (g q).inner x u v)
      (-2 * (g t).ricciTensor x u v +
        (2 / (Module.finrank ℝ E : ℝ)) * averageScalarCurvature I M (g t) *
          (g t).inner x u v) s t

end Defs

/-- **Hamilton–Chow global existence and constant-curvature convergence of normalized Ricci flow
on closed surfaces** (R. S. Hamilton, *Contemp. Math.* **71** (1988), 237–262,
`doi:10.1090/conm/071/954419`; B. Chow, *J. Differential Geom.* **33** (1991), 325–334,
`doi:10.4310/jdg/1214446319`; B. Chow and D. Knopf, *The Ricci Flow: An Introduction*, AMS (2004),
Chapter 5, Theorem 5.1, `doi:10.1090/surv/110`): for every smooth Riemannian metric `g₀` on a
compact, connected, boundaryless smooth `2`-manifold `M`, there exist a global smooth normalized
Ricci flow `g` on `[0, ∞)` with `g(0) = g₀` and a smooth limiting Riemannian metric `g_bar` of
constant scalar curvature `averageScalarCurvature I M g₀` to which `g(t)` converges uniformly in
metric ratio as `t → ∞`. -/
@[eval_problem]
theorem hamilton_chow_surface_normalizedRicciFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (hdim : Module.finrank ℝ E = 2)
    (g0 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (g_bar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)),
      g 0 = g0 ∧
      IsNormalizedRicciFlowOn g (Ici 0) ∧
      (∀ x : M, g_bar.scalarCurvature x = averageScalarCurvature I M g0) ∧
      (∀ eps > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
        (1 + eps)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
          (g t).inner x v v ≤ (1 + eps) * g_bar.inner x v v) := by
  sorry

end LeanEval.Geometry.HamiltonChowSurfaceRicciFlow
