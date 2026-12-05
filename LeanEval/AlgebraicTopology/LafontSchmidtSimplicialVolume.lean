import TauCeti.AlgebraicTopology.Singular.LocalHomology.SimplicialVolume
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import EvalTools.Markers

/-!
# Positivity of Simplicial Volume for Closed Locally Symmetric Spaces of Non-Compact Type

Every closed, connected, oriented smooth Riemannian manifold `(M, g)` of dimension `n ≥ 2` that is
locally symmetric of non-compact type has strictly positive simplicial volume `0 < ‖M‖`.

A closed connected smooth Riemannian manifold `(M, g)` is locally symmetric if and only if its
Levi-Civita connection has parallel Riemann curvature tensor (`∇R = 0`, Cartan's characterization).
Since `M` is compact, `(M, g)` is geodesically complete, so its Riemannian universal cover `M̃` is a
globally symmetric space decomposing via Cartan–de Rham into Euclidean, compact-type, and
non-compact-type factors. Requiring non-positive sectional curvature (`K ≤ 0`) and strictly negative
Ricci curvature (`Ric(v, v) < 0` for all `v ≠ 0`) excludes Euclidean and compact-type factors,
characterizing locally symmetric spaces of non-compact type purely in terms of the curvature tensor.

This theorem was proved by J.-F. Lafont and B. Schmidt (2006), resolving a conjecture of M. Gromov
(1982).

## References

* J.-F. Lafont and B. Schmidt, *Simplicial volume of closed locally symmetric spaces of non-compact
  type*, *Acta Math.* **197** (2006), no. 1, 129–143, Main Theorem,
  `doi:10.1007/s11511-006-0009-1`, `MR2285319`.
* M. Gromov, *Volume and bounded cohomology*, *Publ. Math. Inst. Hautes Études Sci.* **56**
  (1982), 5–99, §0.2, `doi:10.5802/pmihes.3`.
* R. Frigerio, *Bounded Cohomology of Discrete Groups*, *Math. Surveys Monogr.* **227**, AMS
  (2017), Theorem 7.4, `doi:10.1090/surv/227`.
-/

namespace LeanEval.AlgebraicTopology.LafontSchmidtSimplicialVolume

open Bundle CovariantDerivative
open scoped ContDiff Manifold

/-- **Lafont–Schmidt Simplicial Volume Positivity Theorem** (Lafont and Schmidt 2006,
*Acta Math.* **197**, no. 1, 129–143, Main Theorem): every closed, connected, oriented smooth
Riemannian manifold `(M, g)` of dimension `n ≥ 2` with parallel curvature tensor (`∇R = 0`),
non-positive sectional curvature (`K ≤ 0`), and strictly negative Ricci curvature (`Ric(v, v) < 0`
for all `v ≠ 0`) has strictly positive simplicial volume `0 < ‖M‖`. -/
@[eval_problem]
theorem lafont_schmidt_simplicial_volume
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {n : ℕ} (hn : 2 ≤ n) (hE : Module.finrank ℝ E = n)
    (o : TauCeti.HomologicalOrientation M E n)
    (hpar : (leviCivitaConnection 𝓘(ℝ, E) M).HasParallelCurvature)
    (hsec : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection 𝓘(ℝ, E) M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v ≤ 0)
    (hric : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 →
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x v v < 0) :
    0 < o.simplicialVolume hE := by
  sorry

end LeanEval.AlgebraicTopology.LafontSchmidtSimplicialVolume
