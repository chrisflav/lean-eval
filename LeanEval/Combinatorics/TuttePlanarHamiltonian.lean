import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import EvalTools.Markers

namespace LeanEval.Combinatorics.TuttePlanarHamiltonian

/-!
# Tutte's Planar Hamiltonian Theorem

Every finite `4`-vertex-connected planar simple graph is Hamiltonian.

Proved by W. T. Tutte (*A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99–116),
building on his strengthened bridge-decomposition theorem for `2`-connected planar graphs: for any
facial cycle `C`, edge `e` on `C`, and vertex `v` of a `2`-connected planar graph `G`, there exists
a cycle through `e` and `v` whose bridges each attach to at most three vertices (and at most two for
bridges containing edges of `C`). In a `4`-vertex-connected planar graph, no nontrivial bridge can
have at most three attachments, so such a cycle must visit every vertex of `G`.

Planarity is stated combinatorially via Wagner's characterization (`IsWagnerPlanar`: excluding
`K₅` and `K_{3,3}` as connected branch-set graph minors), which is equivalent to topological
planarity for all finite simple graphs by Wagner's theorem (1937). Vertex connectivity uses
TauCeti's canonical `SimpleGraph.IsVertexConnected` and Hamiltonicity uses Mathlib's
`SimpleGraph.IsHamiltonian`.
-/

/-- A family of vertex subsets `B : W → Set V` is a *minor model* of `H` in `G` if every branch
set `B u` is nonempty and induces a connected subgraph of `G`, the branch sets are pairwise
disjoint, and every edge of `H` between `u` and `v` is witnessed by at least one edge of `G`
between `B u` and `B v`. -/
def IsMinorModel {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y

/-- A simple graph `H` is a *minor* of a simple graph `G` if there exists a connected branch-set
minor model of `H` in `G`. -/
def IsMinor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsMinorModel H G B

/-- A simple graph `G` is *Wagner-planar* if neither the complete graph `K₅`
(`SimpleGraph.completeGraph (Fin 5)`) nor the complete bipartite graph `K_{3,3}`
(`completeBipartiteGraph (Fin 3) (Fin 3)`) is a minor of `G`. By Wagner's theorem (1937), this is
equivalent to topological planarity for all finite simple graphs. -/
def IsWagnerPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (SimpleGraph.completeGraph (Fin 5)) G ∧
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- **Tutte's Planar Hamiltonian Theorem** (W. T. Tutte, *A theorem on planar graphs*, Trans.
Amer. Math. Soc. 82 (1956), 99–116): every finite `4`-vertex-connected Wagner-planar simple graph
is Hamiltonian. -/
@[eval_problem]
theorem tutte_planar_hamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hpl : IsWagnerPlanar G) (h4 : G.IsVertexConnected 4) :
    G.IsHamiltonian := by
  sorry

end LeanEval.Combinatorics.TuttePlanarHamiltonian
