import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Complex
import EvalTools.Markers

/-!
# Pach–Radoičić–Tardos–Tóth Linear Crossing Bound

Every finite simple graph `G` on `n ≥ 3` vertices with `m` edges has topological crossing number
at least `4 * m - (103 / 6) * (n - 2)`, equivalently in natural-number arithmetic:

`24 * |E(G)| ≤ 6 * cr(G) + 103 * (|V| - 2)`.

Proved by J. Pach, R. Radoičić, G. Tardos, and G. Tóth (*Improving the Crossing Lemma by finding
more crossings in sparse graphs*, Discrete Comput. Geom. **36** (2006), no. 4, 527–552,
Lemma 2.5 / Corollary 1.2). Combined with the probabilistic method, this linear lower bound yields
the improved Crossing Lemma `cr(G) ≥ (1024 / 31827) * m^3 / n^2` for `m ≥ (103 / 16) * n`, and
also serves as a key ingredient in Ackerman's `1 / 29` Crossing Lemma (2019).
-/

namespace LeanEval.Combinatorics.PachRadoicicTardosTothCrossing

open Function Set
open scoped unitInterval

/-- A **good topological drawing** of a simple graph `G` in `ℂ` consists of an injective vertex
placement `ν : V → ℂ` and injective, reversal-symmetric Jordan arcs `γ h : Path (ν u) (ν v)`
whose open interiors avoid all placed vertices and are pairwise disjoint across distinct incident
edges. -/
def IsGoodDrawing {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : I) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → (∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)

/-- A good drawing `(ν, γ)` of `G` in `ℂ` is a **simple (general-position) drawing** when every
pair of distinct edges meets in finitely many interior points and no three distinct edges share a
common interior crossing point. -/
def IsSimpleDrawing {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)) : Prop :=
  IsGoodDrawing G ν γ ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Finite) ∧
    ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃),
      s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) ∩ (γ h₃ '' Ioo (0 : I) 1) = ∅

/-- Number of interior crossing incidences `(p, z)` between unordered pairs `p` of distinct edges
of `G` at interior points `z ∈ ℂ` in a drawing `(ν, γ)`. -/
noncomputable def crossingCount {V : Type*} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)) : ℕ :=
  {q : Sym2 (Sym2 V) × ℂ | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.ncard

/-- **Classical topological crossing number** `cr(G) : ℕ` of a simple graph `G`, defined as the
infimum of `crossingCount G ν γ` over all simple topological drawings `(ν, γ)` of `G` in `ℂ`. -/
noncomputable def topologicalCrossingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)),
    IsSimpleDrawing G ν γ ∧ crossingCount G ν γ = c}

/-- **Pach–Radoičić–Tardos–Tóth linear crossing bound** (J. Pach, R. Radoičić, G. Tardos, and
G. Tóth, *Discrete Comput. Geom.* **36** (2006), no. 4, 527–552): every finite simple graph `G`
with `3 ≤ Nat.card V` satisfies `cr(G) ≥ 4 * |E(G)| - (103 / 6) * (|V| - 2)`, i.e.
`24 * |E(G)| ≤ 6 * cr(G) + 103 * (|V| - 2)`. -/
@[eval_problem]
theorem pach_radoicic_tardos_toth_linear_crossing_le
    {V : Type*} [Finite V] (G : SimpleGraph V) (hV : 3 ≤ Nat.card V) :
    24 * G.edgeSet.ncard ≤ 6 * topologicalCrossingNumber G + 103 * (Nat.card V - 2) := by
  sorry

end LeanEval.Combinatorics.PachRadoicicTardosTothCrossing
