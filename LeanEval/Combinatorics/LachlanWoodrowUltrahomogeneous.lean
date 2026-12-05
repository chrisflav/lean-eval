import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.ModelTheory.Fraisse
import Mathlib.ModelTheory.Graph
import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty
import EvalTools.Markers

/-!
# Lachlan–Woodrow Classification of Countable Ultrahomogeneous Graphs

A simple graph `G` on a vertex type `V` is *ultrahomogeneous* (in the first-order language
`FirstOrder.Language.graph`) if every isomorphism between finite induced subgraphs of `G` extends
to an automorphism of `G`.

The Lachlan–Woodrow classification theorem (A. H. Lachlan and R. E. Woodrow, *Transactions of the
American Mathematical Society* 262 (1980), no. 1, 51–94) classifies all countably infinite
ultrahomogeneous simple graphs: up to isomorphism and graph complementation, every such graph is
one of:
1. the empty graph `⊥ : SimpleGraph ℕ` (complement: the complete graph `⊤ : SimpleGraph ℕ`),
2. the complete `ω`-partite graph with parts of finite size `m ≥ 2`,
   `SimpleGraph.completeMultipartiteGraph (fun _ : ℕ ↦ Fin m)` (complement: a disjoint union of
   `ω` cliques `K_m`),
3. the complete `n`-partite graph (`n ≥ 2`) with countably infinite parts,
   `SimpleGraph.completeMultipartiteGraph (fun _ : Fin n ↦ ℕ)` (complement: a disjoint union of
   `n` infinite cliques `K_ω`),
4. the complete `ω`-partite graph with countably infinite parts,
   `SimpleGraph.completeMultipartiteGraph (fun _ : ℕ ↦ ℕ)` (complement: a disjoint union of `ω`
   infinite cliques `K_ω`),
5. Henson's universal `K_n`-free graph `H_n` for some `n ≥ 3` (uniquely characterized among
   countable graphs by `IsUniversalCliqueFree n`), or
6. the Rado graph `TauCeti.radoGraph` (which is self-complementary).
-/

namespace LeanEval.Combinatorics.LachlanWoodrowUltrahomogeneous

open FirstOrder FirstOrder.Language SimpleGraph

universe u

/-- A simple graph `G : SimpleGraph V` is *universal `K_n`-free* if `G` is
`FirstOrder.Language.graph`-ultrahomogeneous, `K_n`-free (`G.CliqueFree n`), and embeds every
finite `K_n`-free simple graph as an induced subgraph. For countable `V` and `n ≥ 3`, this uniquely
characterizes Henson's universal `K_n`-free graph `H_n` up to graph isomorphism (by Fraïssé
uniqueness). -/
def IsUniversalCliqueFree {V : Type*} (n : ℕ) (G : SimpleGraph V) : Prop :=
  @Language.IsUltrahomogeneous Language.graph V G.structure ∧ G.CliqueFree n ∧
    ∀ {W : Type} [Finite W] (H : SimpleGraph W), H.CliqueFree n → Nonempty (H ↪g G)

/-- **Lachlan–Woodrow Classification Theorem** (A. H. Lachlan and R. E. Woodrow, *Countable
ultrahomogeneous undirected graphs*, Trans. Amer. Math. Soc. 262 (1980), no. 1, 51–94,
DOI: 10.1090/s0002-9947-1980-0583847-2): every countably infinite
`FirstOrder.Language.graph`-ultrahomogeneous simple graph `G` on `V` is isomorphic (either directly
or after taking complements) to one of:
1. the empty graph `⊥ : SimpleGraph ℕ`,
2. `SimpleGraph.completeMultipartiteGraph (fun _ : ℕ ↦ Fin m)` for some `m ≥ 2` (complement of
   `ω` disjoint cliques `K_m`),
3. `SimpleGraph.completeMultipartiteGraph (fun _ : Fin n ↦ ℕ)` for some `n ≥ 2` (complement of
   `n` disjoint infinite cliques `K_ω`),
4. `SimpleGraph.completeMultipartiteGraph (fun _ : ℕ ↦ ℕ)` (complement of `ω` disjoint infinite
   cliques `K_ω`),
5. Henson's universal `K_n`-free graph `H_n` for some `n ≥ 3` (`IsUniversalCliqueFree n`), or
6. the Rado graph `TauCeti.radoGraph`. -/
@[eval_problem]
theorem lachlan_woodrow_ultrahomogeneous_classification
    {V : Type u} [Countable V] [Infinite V] (G : SimpleGraph V)
    (hG : @Language.IsUltrahomogeneous Language.graph V G.structure) :
    (Nonempty (G ≃g (⊥ : SimpleGraph ℕ)) ∨ Nonempty (Gᶜ ≃g (⊥ : SimpleGraph ℕ))) ∨
    (∃ m : ℕ, 2 ≤ m ∧
      (Nonempty (G ≃g completeMultipartiteGraph (fun _ : ℕ ↦ Fin m)) ∨
       Nonempty (Gᶜ ≃g completeMultipartiteGraph (fun _ : ℕ ↦ Fin m)))) ∨
    (∃ n : ℕ, 2 ≤ n ∧
      (Nonempty (G ≃g completeMultipartiteGraph (fun _ : Fin n ↦ ℕ)) ∨
       Nonempty (Gᶜ ≃g completeMultipartiteGraph (fun _ : Fin n ↦ ℕ)))) ∨
    (Nonempty (G ≃g completeMultipartiteGraph (fun _ : ℕ ↦ ℕ)) ∨
     Nonempty (Gᶜ ≃g completeMultipartiteGraph (fun _ : ℕ ↦ ℕ))) ∨
    (∃ n : ℕ, 3 ≤ n ∧ (IsUniversalCliqueFree n G ∨ IsUniversalCliqueFree n Gᶜ)) ∨
    Nonempty (G ≃g TauCeti.radoGraph) := by
  sorry

end LeanEval.Combinatorics.LachlanWoodrowUltrahomogeneous
