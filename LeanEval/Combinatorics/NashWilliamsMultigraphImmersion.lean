import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Order.WellQuasiOrder
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import EvalTools.Markers

/-!
# Nash–Williams Multigraph Immersion Well-Quasi-Ordering Theorem

Conjectured by C. St. J. A. Nash-Williams (1965) and proved by N. Robertson and P. D. Seymour
(*Graph Minors. XXIII. Nash-Williams' immersion conjecture*, *J. Combin. Theory Ser. B* **100**
(2010), no. 2, 181–205): finite loopless multigraphs are well-quasi-ordered under the (weak)
immersion relation.

This file reuses Mathlib's `Graph`, `Graph.Loopless`, and `WellQuasiOrdered`, together with
TauCeti's edge-labelled multigraph walks `Graph.Walk` (`TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic`).
A multigraph `G` contains an immersion of a loopless multigraph `H` (`HasImmersion G H`) if there
exists an injective vertex map `f : V(H) → V(G)` and an unoriented family of pairwise edge-disjoint
trails in `G` connecting `f(x)` and `f(y)` for each edge `e` of `H` with ends `x, y` (equivalently,
by bypassing repeated vertices, pairwise edge-disjoint simple paths). The canonical carrier
`FinLooplessGraph` parametrizes all finite loopless multigraphs up to isomorphism via `Fin n` and
`Fin m` with full vertex and edge sets.

## References

* N. Robertson and P. D. Seymour, *Graph Minors. XXIII. Nash-Williams' immersion conjecture*,
  *J. Combin. Theory Ser. B* **100** (2010), no. 2, 181–205,
  DOI: `10.1016/j.jctb.2009.07.003`.
* C. St. J. A. Nash-Williams, *On well-quasi-ordering infinite trees*,
  *Proc. Cambridge Philos. Soc.* **61** (1965), 697–720,
  DOI: `10.1017/S0305004100039062`.
-/

namespace LeanEval.Combinatorics.NashWilliamsMultigraphImmersion

open scoped Graph

/-- Canonical finite loopless multigraph skeleton on `Fin numVerts` and `Fin numEdges` with full
vertex and edge sets (`V(graph) = Set.univ`, `E(graph) = Set.univ`). Every finite loopless
multigraph is isomorphic to an element of `FinLooplessGraph`. -/
structure FinLooplessGraph where
  /-- Number of vertices. -/
  numVerts : ℕ
  /-- Number of edges. -/
  numEdges : ℕ
  /-- Underlying multigraph on `Fin numVerts` and `Fin numEdges`. -/
  graph : Graph (Fin numVerts) (Fin numEdges)
  /-- Every element of `Fin numVerts` is an actual vertex of `graph`. -/
  vertexSet_eq : V(graph) = Set.univ
  /-- Every element of `Fin numEdges` is an actual edge of `graph`. -/
  edgeSet_eq : E(graph) = Set.univ
  /-- The multigraph has no loops. -/
  loopless : graph.Loopless

/-- An injective vertex map `f : V(H) → V(G)` extends to a (weak) *immersion* of `H` in `G` if
there is an unoriented family of pairwise edge-disjoint trails in `G` realizing every edge of `H`
between the images of its endpoints. For loopless `H`, every realizing trail has positive length,
and bypassing repeated vertices shows equivalence with pairwise edge-disjoint simple paths. -/
def IsImmersion {α₁ β₁ α₂ β₂ : Type*} (H : Graph α₁ β₁) (G : Graph α₂ β₂)
    (f : V(H) → V(G)) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ (e : E(H)) (x y : V(H)), H.IsLink e.1 x.1 y.1 → G.Walk (f x).1 (f y).1,
      (∀ e x y h, P e y x h.symm = (P e x y h).reverse) ∧
      (∀ e x y h, (P e x y h).IsTrail) ∧
      ∀ (e₁ e₂ : E(H)), e₁ ≠ e₂ → ∀ x₁ y₁ x₂ y₂ h₁ h₂,
        List.Disjoint (P e₁ x₁ y₁ h₁).edges (P e₂ x₂ y₂ h₂).edges

/-- A host multigraph `G` *contains an immersion* of `H` if some vertex map `f : V(H) → V(G)`
extends to an immersion of `H` in `G`. -/
def HasImmersion {α₁ β₁ α₂ β₂ : Type*} (G : Graph α₂ β₂) (H : Graph α₁ β₁) : Prop :=
  ∃ f : V(H) → V(G), IsImmersion H G f

/-- The multigraph immersion preorder on canonical finite loopless multigraphs:
`finMultigraphImmersionRel H G` holds when `G` contains an immersion of `H`. -/
def finMultigraphImmersionRel (H G : FinLooplessGraph) : Prop :=
  HasImmersion G.graph H.graph

/-- **Nash–Williams Multigraph Immersion Well-Quasi-Ordering Theorem** (conjectured by
C. St. J. A. Nash-Williams, 1965; proved by N. Robertson and P. D. Seymour, *Graph Minors. XXIII.
Nash-Williams' immersion conjecture*, *J. Combin. Theory Ser. B* **100** (2010), no. 2, 181–205,
DOI: `10.1016/j.jctb.2009.07.003`): the immersion relation `finMultigraphImmersionRel` on finite
loopless multigraphs `FinLooplessGraph` is a well-quasi-order. That is, in every infinite sequence
`G₀, G₁, …` of finite loopless multigraphs, there exist indices `m < n` such that `Gₙ` contains an
immersion of `Gₘ`. -/
@[eval_problem]
theorem wellQuasiOrdered_finMultigraphImmersionRel :
    WellQuasiOrdered finMultigraphImmersionRel := by
  sorry

end LeanEval.Combinatorics.NashWilliamsMultigraphImmersion
