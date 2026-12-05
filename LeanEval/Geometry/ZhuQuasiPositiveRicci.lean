import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import EvalTools.Markers

/-!
# Diffeomorphism Theorem for Open 3-Manifolds of Quasi-Positive Ricci Curvature

Every complete, connected, noncompact, smooth (`C^∞`) boundaryless Riemannian `3`-manifold `(M, g)`
with nonnegative Ricci curvature (`Ric(v, v) ≥ 0` everywhere) and strictly positive Ricci curvature
at some point `p ∈ M` (`Ric_p(v, v) > 0` for all `0 ≠ v ∈ T_p M`) is smoothly diffeomorphic to
`ℝ³`.

This theorem extends the positive-Ricci diffeomorphism theorem of R. Schoen and S.-T. Yau (1982)
to quasi-positive Ricci curvature (S.-H. Zhu 1994; see also G. Liu 2013, who proved the full
dichotomy for complete noncompact `3`-manifolds with `Ric ≥ 0`: either `M` is diffeomorphic to
`ℝ³` or its universal cover splits isometrically as `N² × ℝ`, the latter being excluded by strict
Ricci positivity at a single point).

All underlying definitions (`IsManifold`, `RiemannianBundle`, `IsContMDiffRiemannianBundle`,
`IsRiemannianManifold`, `CovariantDerivative.leviCivitaConnection`, `Diffeomorph`, and
`CovariantDerivative.ricciTensor` together with the smoothness instance for the Levi-Civita
connection) are reused directly from Mathlib and TauCeti, with no custom helper definitions.

## References

* R. Schoen and S.-T. Yau, *Complete three dimensional manifolds with positive Ricci curvature and
  scalar curvature*, in *Seminar on Differential Geometry*, *Ann. of Math. Stud.* **102**,
  Princeton Univ. Press, 1982, pp. 209–228, ISBN 978-0-691-08296-7.
* S.-H. Zhu, *On open three manifolds of quasi-positive Ricci curvature*,
  *Proc. Amer. Math. Soc.* **120** (1994), no. 2, 569–572,
  `doi:10.1090/S0002-9939-1994-1166362-2`.
* G. Liu, *3-manifolds with nonnegative Ricci curvature*, *Invent. Math.* **193** (2013), no. 2,
  367–375, `doi:10.1007/s00222-012-0428-x`.
-/

namespace LeanEval.Geometry.ZhuQuasiPositiveRicci

open Bundle CovariantDerivative
open scoped ContDiff Manifold

/-- **Schoen–Yau–Zhu diffeomorphism theorem for open `3`-manifolds of quasi-positive Ricci
curvature** (R. Schoen and S.-T. Yau, *Ann. of Math. Stud.* **102** (1982), 209–228; S.-H. Zhu,
*Proc. Amer. Math. Soc.* **120** (1994), no. 2, 569–572, `doi:10.1090/S0002-9939-1994-1166362-2`;
G. Liu, *Invent. Math.* **193** (2013), no. 2, 367–375, `doi:10.1007/s00222-012-0428-x`): every
complete, connected, noncompact, smooth (`C^∞`) boundaryless Riemannian `3`-manifold `(M, g)` with
nonnegative Ricci curvature everywhere and strictly positive Ricci curvature at some point `p : M`
is smoothly diffeomorphic to `ℝ³`. -/
@[eval_problem]
theorem zhu_diffeomorph_euclideanSpace_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (hnc : ¬ CompactSpace M)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (hpos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v) :
    Nonempty (Diffeomorph I (𝓡 3) M (EuclideanSpace ℝ (Fin 3)) ∞) := by
  sorry

end LeanEval.Geometry.ZhuQuasiPositiveRicci
