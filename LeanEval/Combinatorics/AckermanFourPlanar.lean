import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.PathConnected
import EvalTools.Markers

/-!
# Ackerman's $4$-Planar Topological Graph Edge Bound

A finite simple graph $G$ is **simply topologically $k$-planar** if it admits a simple topological
drawing in the plane ($\mathbb{C}$) in which:
- vertices are mapped injectively to points in $\mathbb{C}$;
- edges are represented by reversal-symmetric Jordan arcs avoiding all non-incident vertices;
- distinct incident edges have disjoint open interiors;
- any two distinct edges intersect in at most one interior point;
- no three distinct edges share a common interior crossing point;
- every edge participates in at most $k$ crossings.

**Ackerman's $4$-planar edge bound** (E. Ackerman, *Computational Geometry* **85** (2019), article
101574, Theorem 1) proves that every finite simple graph on $n \ge 3$ vertices admitting a simple
topological $4$-planar drawing has at most $6n - 12$ edges. This settles a conjecture of
Pach, Radoičić, Tardos, and Tóth (2006) and yields the improved $1/29$ constant in the Crossing
Lemma.
-/

namespace LeanEval.Combinatorics.AckermanFourPlanar

open SimpleGraph
open scoped unitInterval

/-- A **simple topological drawing** of a simple graph `G` in `ℂ` consists of an injective vertex
placement `ν : V → ℂ` and injective, reversal-symmetric paths `γ h : Path (ν u) (ν v)` for all
adjacent pairs `h : G.Adj u v` such that:
1. no placed vertex lies in the open interior of any edge;
2. distinct incident edges have disjoint open interiors;
3. any two distinct edges intersect in at most one interior point;
4. no three distinct edges share a common interior crossing point. -/
def IsSimpleTopologicalDrawing {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)) : Prop :=
  Function.Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Function.Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Set.range (γ h.symm) = Set.range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Set.Ioo (0 : I) 1) ∧
    (∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → (∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
        Disjoint (γ h '' Set.Ioo (0 : I) 1) (γ h' '' Set.Ioo (0 : I) 1)) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
        ((γ h₁ '' Set.Ioo (0 : I) 1) ∩ (γ h₂ '' Set.Ioo (0 : I) 1)).Subsingleton) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃),
      s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        (γ h₁ '' Set.Ioo (0 : I) 1) ∩ (γ h₂ '' Set.Ioo (0 : I) 1) ∩
          (γ h₃ '' Set.Ioo (0 : I) 1) = ∅)

/-- The number of distinct edges `e'` of `G` whose open interior intersects the open interior of
edge `e` in the drawing `(ν, γ)`. In a simple topological drawing (where every pair of distinct
edges meets in at most one interior point and no three edges share an interior crossing point),
this equals the number of crossings on `e`. -/
noncomputable def edgeCrossingCount {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)) (e : Sym2 V) : ℕ :=
  {e' : Sym2 V | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    e = s(u, v) ∧ e' = s(u', v') ∧ e ≠ e' ∧
      ((γ h '' Set.Ioo (0 : I) 1) ∩ (γ h' '' Set.Ioo (0 : I) 1)).Nonempty}.ncard

/-- A simple topological drawing `(ν, γ)` of `G` in `ℂ` is **`k`-planar** if every edge of `G`
participates in at most `k` crossings. -/
def IsKPlanarDrawing {V : Type*} (G : SimpleGraph V) (k : ℕ) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)) : Prop :=
  IsSimpleTopologicalDrawing G ν γ ∧ ∀ e ∈ G.edgeSet, edgeCrossingCount G ν γ e ≤ k

/-- A simple graph `G` is **simply topologically `k`-planar** if it admits a `k`-planar simple
topological drawing in `ℂ`. -/
def IsKPlanar {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)),
    IsKPlanarDrawing G k ν γ

/-- **Ackerman's $4$-planar topological graph edge bound** (E. Ackerman, *Comput. Geom.* **85**
(2019), article 101574, Theorem 1): every finite simple graph `G` with `3 ≤ Nat.card V` that admits
a simple topological drawing in `ℂ` with at most `4` crossings per edge has at most
`6 * Nat.card V - 12` edges, i.e. `G.edgeSet.ncard + 12 ≤ 6 * Nat.card V`. -/
@[eval_problem]
theorem ackerman_four_planar_edge_bound
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : IsKPlanar G 4) (hV : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 12 ≤ 6 * Nat.card V := by
  sorry

end LeanEval.Combinatorics.AckermanFourPlanar
