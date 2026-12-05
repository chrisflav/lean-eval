import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Homotopy.Equiv
import TauCeti.Geometry.Manifold.Instances.HalfSpace
import TauCeti.Geometry.Manifold.Orientation.Basic
import EvalTools.Markers

/-!
# Turaev–Perelman Closed Orientable 3-Manifold Topological `h`-Cobordism Rigidity

Any two closed, connected, orientable, Hausdorff, second-countable smooth `3`-manifolds without
boundary that are topologically `h`-cobordant are homeomorphic.

We reuse `TauCeti.modelWithCornersHalfSpace` from `TauCeti.Geometry.Manifold.Instances.HalfSpace`,
`TauCeti.Orientable` from `TauCeti.Geometry.Manifold.Orientation.Basic`, and Mathlib's
`ModelWithCorners.boundary`, `IsManifold`, `ContinuousMap.HomotopyEquiv`, and `Homeomorph`.

## References

* T. A. Chapman, *Topological invariance of Whitehead torsion*, Amer. J. Math. 96 (1974),
  488–497, `doi:10.2307/2373556`.
* V. G. Turaev, *Towards the topological classification of geometric 3-manifolds*, in
  *Topology and Geometry—Rohlin Seminar*, Lecture Notes in Math. 1346, Springer, Berlin, 1988,
  291–323, Theorem 1.4, `doi:10.1007/BFb0082783`.
* G. Perelman, *Ricci flow with surgery on three-manifolds*, arXiv:math/0303109, 2003.
* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12 (2008), 2587–2855,
  `doi:10.2140/gt.2008.12.2587`.
-/

namespace LeanEval.Topology.TuraevPerelmanHCobordismRigidity

open Set TauCeti
open scoped ContDiff ContinuousMap Manifold

universe u

/-- Two continuous maps `ι₀ : C(M, W)` and `ι₁ : C(N, W)` exhibit `W` as a **topological
`h`-cobordism** between `M` and `N` (with respect to the model with corners `J`) when `W` is a
compact Hausdorff topological manifold modelled on `J`, `ι₀` and `ι₁` are closed topological
embeddings with disjoint images whose union is the manifold boundary `J.boundary W`, and both
`ι₀` and `ι₁` are the forward maps of homotopy equivalences into `W`. -/
structure IsTopologicalHCobordism
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
    (J : ModelWithCorners ℝ F G)
    {M N W : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]
    [ChartedSpace G W]
    (ι₀ : C(M, W)) (ι₁ : C(N, W)) : Prop where
  /-- A topological `h`-cobordism is compact. -/
  compactSpace : CompactSpace W
  /-- A topological `h`-cobordism is Hausdorff. -/
  t2Space : T2Space W
  /-- A topological `h`-cobordism is a topological (`C^0`) manifold modelled on `J`. -/
  isManifold : IsManifold J 0 W
  /-- The left boundary map is a closed topological embedding. -/
  isClosedEmbedding_left : Topology.IsClosedEmbedding ι₀
  /-- The right boundary map is a closed topological embedding. -/
  isClosedEmbedding_right : Topology.IsClosedEmbedding ι₁
  /-- The two boundary components have disjoint images. -/
  disjoint_range : Disjoint (range ι₀) (range ι₁)
  /-- The two boundary components cover the manifold boundary of `W`. -/
  range_union_range : range ι₀ ∪ range ι₁ = J.boundary W
  /-- The left boundary inclusion is a homotopy equivalence. -/
  isHomotopyEquiv_left : ∃ e : M ≃ₕ W, e.toFun = ι₀
  /-- The right boundary inclusion is a homotopy equivalence. -/
  isHomotopyEquiv_right : ∃ e : N ≃ₕ W, e.toFun = ι₁

/-- Two topological spaces `M` and `N` in universe `u` are **topologically `h`-cobordant in
dimension `n`** when there exists a compact Hausdorff topological `(n + 1)`-manifold with boundary
`W : Type u` modelled on `TauCeti.modelWithCornersHalfSpace (EuclideanSpace ℝ (Fin n))` exhibiting
a topological `h`-cobordism between `M` and `N`. -/
def AreTopologicallyHCobordant (n : ℕ) (M N : Type u) [TopologicalSpace M]
    [TopologicalSpace N] : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W)
    (_ : ChartedSpace {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ q.2} W)
    (ι₀ : C(M, W)) (ι₁ : C(N, W)),
    IsTopologicalHCobordism (modelWithCornersHalfSpace (EuclideanSpace ℝ (Fin n))) ι₀ ι₁

/-- **Turaev–Perelman closed orientable `3`-manifold topological `h`-cobordism rigidity.**
Any two closed, connected, orientable, Hausdorff, second-countable smooth `3`-manifolds without
boundary that are topologically `h`-cobordant are homeomorphic. -/
@[eval_problem]
theorem turaev_perelman_hcobordism_rigidity
    (M N : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [Orientable (𝓡 3) N]
    (h : AreTopologicallyHCobordant 3 M N) :
    Nonempty (M ≃ₜ N) := by
  sorry

end LeanEval.Topology.TuraevPerelmanHCobordismRigidity
