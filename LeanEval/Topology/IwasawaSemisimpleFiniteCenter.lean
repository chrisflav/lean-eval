import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.Solvable
import EvalTools.Markers

namespace LeanEval.Topology.IwasawaSemisimpleFiniteCenter

open scoped ContDiff Manifold

/-!
# Global Iwasawa Decomposition for Connected Semisimple Lie Groups with Finite Center

Every connected Hausdorff finite-dimensional smooth real Lie group `G` that is semisimple (in the
intrinsic sense that its connected solvable radical `lieRadical G` is trivial) and has finite center
admits a global Iwasawa decomposition `G ≃ₜ K × S`, where `K` is a maximal compact subgroup of `G`,
`S` is a closed simply connected solvable subgroup of `G`, multiplication `(k, s) ↦ k * s` is a
homeomorphism `K × S → G`, and `K` and `S` carry smooth real Lie group structures (compatible with
their subspace topologies) whose dimensions sum to the dimension of `G`.

Both connectedness and finiteness of the center are essential:
* Dropping connectedness fails for an infinite discrete non-solvable group with trivial center such
  as `PSL₂(ℤ)` (equipped with its `0`-dimensional Lie group structure), where any compact subgroup
  is finite and any path-connected subgroup is trivial.
* Dropping finiteness of the center fails for the universal cover of `SL₂(ℝ)`, which is a connected
  `3`-dimensional semisimple real Lie group with infinite cyclic center whose only compact subgroup
  is trivial, yet the group itself is not solvable.

## References

* K. Iwasawa, "On some types of topological groups", *Ann. of Math.* (2) 50 (1949), 507–558,
  Theorem 6, DOI `10.2307/1969548`.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics 34, American Mathematical Society, Providence, RI, 2001 (reprint of the 1978 Academic
  Press edition), Chapter VI, Theorems 1.1 and 5.1, DOI `10.1090/gsm/034`.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, Boston, 2002, Theorems 6.31 and 6.46, ISBN `978-0-8176-4259-4` (1st ed. 1996,
  DOI `10.1007/978-1-4757-2453-0`).
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, Theorems 13.3.8 and 14.1.3,
  DOI `10.1007/978-0-387-84794-8`.
-/

/-- A subgroup `K ≤ G` is *maximal compact* if `(K : Set G)` is compact and maximal under inclusion
among compact subgroups of `G`. -/
def IsMaximalCompact {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∀ K' : Subgroup G, IsCompact (K' : Set G) → K ≤ K' → K = K'

/-- A subgroup `N ≤ G` is *connected solvable closed normal* if it is normal, closed, preconnected
(hence connected, as `1 ∈ N`), and solvable as a group. -/
def IsConnSolvableClosedNormal {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G) : Prop :=
  N.Normal ∧ IsClosed (N : Set G) ∧ IsPreconnected (N : Set G) ∧ Group.IsSolvable N

/-- The *connected solvable radical* of a group `G` equipped with a topology: the supremum of all
connected solvable closed normal subgroups of `G`. For a connected finite-dimensional Hausdorff
smooth real Lie group `G`, `lieRadical G = ⊥` holds if and only if the Lie algebra of `G` is
semisimple. -/
def lieRadical (G : Type*) [Group G] [TopologicalSpace G] : Subgroup G :=
  sSup { N : Subgroup G | IsConnSolvableClosedNormal N }

/-- **Global Iwasawa Decomposition for Connected Semisimple Lie Groups with Finite Center**
(Iwasawa 1949, Theorem 6; Helgason 1978/2001, Chapter VI, Theorem 5.1; Knapp 2002, Theorems 6.31
and 6.46; Hilgert–Neeb 2012, Theorems 13.3.8 and 14.1.3): if `G` is a connected Hausdorff
`d`-dimensional smooth real Lie group with trivial connected solvable radical (`lieRadical G = ⊥`)
and finite center, then `G` admits a maximal compact subgroup `K` and a closed simply connected
solvable subgroup `S` such that `(k, s) ↦ k * s` is a homeomorphism `K × S → G`, and `K` and `S`
carry smooth real Lie group structures of dimensions `dK` and `dS` with `d = dK + dS`. -/
@[eval_problem]
theorem knapp_iwasawa_semisimple_finite_center
    {d : ℕ} (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [ConnectedSpace G]
    (hss : lieRadical G = ⊥) (hZ : Finite (Subgroup.center G)) :
    ∃ (K S : Subgroup G) (dK dS : ℕ)
      (csK : ChartedSpace (EuclideanSpace ℝ (Fin dK)) K)
      (csS : ChartedSpace (EuclideanSpace ℝ (Fin dS)) S),
      IsClosed (S : Set G) ∧
      IsMaximalCompact K ∧
      Group.IsSolvable S ∧
      SimplyConnectedSpace S ∧
      IsHomeomorph (fun p : K × S ↦ (p.1 : G) * (p.2 : G)) ∧
      (let _ := csK; LieGroup (𝓡 dK) ∞ K) ∧
      (let _ := csS; LieGroup (𝓡 dS) ∞ S) ∧
      d = dK + dS := by
  sorry

end LeanEval.Topology.IwasawaSemisimpleFiniteCenter
