import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Dynamics.Flow.ClosedOrbit
import TauCeti.Dynamics.Flow.Generator
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import EvalTools.Markers

/-!
# Epstein's Periodic Flow Theorem on Compact Three-Manifolds

This file formalizes D. B. A. Epstein's theorem (*Periodic flows on three-manifolds*, Ann. of Math.
(2) **95** (1972), 66–82): every smooth `ℝ`-flow on a compact Hausdorff boundaryless `C^∞`
`3`-manifold whose orbits are all periodic circles (i.e., every point has positive minimal period)
arises, up to a strictly positive orbit-preserving smooth reparametrization of time, from a smooth
circle action of `S¹ = ℝ ⧸ ℤ` (`UnitAddCircle`) without fixed points.

All concepts in the statement use canonical `Mathlib` and `TauCeti` definitions:
- `Flow ℝ M` and `Flow UnitAddCircle M` (`Mathlib.Dynamics.Flow`) for continuous real flows and
  circle actions, together with `Flow.orbit`;
- `Flow.minimalPeriod` and `Flow.periods` (`TauCeti.Dynamics.Flow.ClosedOrbit`), where on a `T2Space`
  the condition `0 < ϕ.minimalPeriod x` is equivalent to `x` being periodic and not a rest point;
- `Flow.generator` (`TauCeti.Dynamics.Flow.Generator`) and `TauCeti.Manifold.curveVelocity`
  (`TauCeti.Geometry.Manifold.MFDeriv.Curve`) for infinitesimal generators;
- `AddCircle.instChartedSpace` (`TauCeti.Geometry.Manifold.Instances.AddCircle`) for the smooth
  manifold structure on `UnitAddCircle = AddCircle (1 : ℝ)`.
-/

namespace LeanEval.Dynamics.EpsteinPeriodicFlow

open scoped ContDiff Manifold

/-- **Epstein's periodic flow theorem on compact three-manifolds** (D. B. A. Epstein, *Periodic
flows on three-manifolds*, Ann. of Math. (2) **95** (1972), 66–82): every smooth `ℝ`-flow `ϕ` on a
compact Hausdorff boundaryless `C^∞` `3`-manifold `M` whose orbits all have positive minimal period
admits a smooth action `α` of the circle `UnitAddCircle = ℝ ⧸ ℤ` on `M` with no fixed points,
positively proportional infinitesimal generator at every point, and the same orbits as `ϕ`. -/
@[eval_problem]
theorem epstein_periodic_flow_three
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (ϕ : Flow ℝ M)
    (hsm : ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry ϕ))
    (hper : ∀ x : M, 0 < ϕ.minimalPeriod x) :
    ∃ α : Flow UnitAddCircle M,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry α) ∧
      (∀ x : M, α.periods x ≠ ⊤) ∧
      (∀ x : M, ∃ c : ℝ, 0 < c ∧
        TauCeti.Manifold.curveVelocity I (fun t : ℝ ↦ α (t : UnitAddCircle) x) 0 =
          c • ϕ.generator I x) ∧
      (∀ x : M, Flow.orbit α x = Flow.orbit ϕ x) := by
  sorry

end LeanEval.Dynamics.EpsteinPeriodicFlow
