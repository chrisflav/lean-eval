import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
import EvalTools.Markers

/-!
# Hopf's Theorem for Simply Connected Constant-Mean-Curvature Surfaces

Every `C^2` isometric immersion `f : M → ℝ³` of a compact, Hausdorff, simply connected,
boundaryless `2`-manifold `M` whose mean curvature vector has constant norm is an injective
embedding onto a round Euclidean sphere `Metric.sphere p r` (`r > 0`).

Since `M` is simply connected, it is nonempty, connected, and any `C^2` immersion `f : M → ℝ³`
admits a global `C^1` unit normal field `ν`; the mean curvature vector `H_vec = H · ν` is
continuous along `f`, so constancy of `‖H_vec‖` is equivalent to constancy of the scalar mean
curvature `H = ⟪H_vec, ν⟫`.

All underlying definitions (`SimplyConnectedSpace`, `IsManifold`, `ModelWithCorners.Boundaryless`,
`Bundle.RiemannianBundle`, `CovariantDerivative.leviCivitaConnection`,
`TauCeti.immersionMeanCurvatureVector`, and `Metric.sphere`) are reused directly from Mathlib and
TauCeti, with no custom helper definitions.

## References

* H. Hopf, *Über Flächen mit einer Relation zwischen den Hauptkrümmungen. Meinem Lehrer Erhard
  Schmidt in Verehrung und Freundschaft zum 75. Geburtstag gewidmet*, *Math. Nachr.* **4** (1951),
  232–249, `doi:10.1002/mana.3210040122`.
* H. Hopf, *Differential Geometry in the Large*, *Lecture Notes in Math.* **1000**,
  Springer-Verlag, Berlin, 1983, Chapter VI, Theorem 2.1, ISBN 978-3-540-12004-9.
-/

namespace LeanEval.Geometry.HopfCMCSphere

open Bundle CovariantDerivative TauCeti
open scoped ContDiff InnerProductSpace Manifold

/-- **Hopf's theorem for simply connected constant-mean-curvature surfaces** (H. Hopf,
*Math. Nachr.* **4** (1951), 232–249, `doi:10.1002/mana.3210040122`): every `C^2` isometric
immersion `f : M → ℝ³` of a compact, Hausdorff, simply connected, boundaryless `2`-manifold `M`
with constant mean curvature (i.e., constant Euclidean norm of its mean curvature vector) is
injective and has a round Euclidean sphere `Metric.sphere p r` (`r > 0`) as its image. -/
@[eval_problem]
theorem hopf_cmc_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 2)
    {f : M → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff I (𝓡 3) 2 f)
    (hmetric : ∀ (x : M) (v w : TangentSpace I x),
      ⟪mfderiv I (𝓡 3) f x v, mfderiv I (𝓡 3) f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hcmc : ∃ c : ℝ, ∀ x : M,
      ‖immersionMeanCurvatureVector (I := I)
        (leviCivitaConnection (𝓡 3) (EuclideanSpace ℝ (Fin 3))) f x‖ = c) :
    Function.Injective f ∧
      ∃ (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ Set.range f = Metric.sphere p r := by
  sorry

end LeanEval.Geometry.HopfCMCSphere
