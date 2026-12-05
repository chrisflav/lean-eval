import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.GroupAction.Basic
import EvalTools.Markers

/-!
# Weiss's Theorem on `s`-Arc-Transitive Graphs

Richard Weiss (*The nonexistence of 8-transitive graphs*, *Combinatorica* **1** (1981), 309–311)
proved that if `Γ` is a finite connected `d`-regular simple graph of valency `d ≥ 3` that is
`(G, s)`-arc-transitive for some subgroup `G ≤ Aut(Γ)`, then `s ≤ 7`; moreover, if `s = 7`, then
`d = 3 ^ f + 1` for some `f ≥ 1`.

Both main hypotheses are sharp:
- Dropping `3 ≤ d`: every finite cycle `Cₙ` (`n ≥ 3`) is connected, `2`-regular, and
  `s`-arc-transitive for every `s ≥ 1`.
- Dropping `[Finite V]`: the infinite `d`-regular tree `T_d` is connected, `d`-regular, and
  `s`-arc-transitive for every `s ≥ 1`.
- Equality `s = 7` is achieved for every `d = 3 ^ f + 1` (`f ≥ 1`) by the point–line incidence
  graph of the split Cayley generalized hexagon associated with `G₂(3^f)`.
-/

namespace LeanEval.GroupTheory.WeissSArcBound

/-- A tuple `γ : Fin (s + 1) → V` is an `s`-arc in a simple graph `Γ` if consecutive vertices
are adjacent and no two-step segment backtracks (`γ i ≠ γ j` whenever `i + 2 = j`). -/
def IsSArc {V : Type*} (Γ : SimpleGraph V) (s : ℕ) (γ : Fin (s + 1) → V) : Prop :=
  (∀ i : Fin s, Γ.Adj (γ i.castSucc) (γ i.succ)) ∧
    ∀ i j : Fin (s + 1), (i : ℕ) + 2 = (j : ℕ) → γ i ≠ γ j

/-- The type of `s`-arcs `(v₀, v₁, …, vₛ)` in a simple graph `Γ`. -/
def SArc {V : Type*} (Γ : SimpleGraph V) (s : ℕ) : Type _ :=
  {γ : Fin (s + 1) → V // IsSArc Γ s γ}

/-- Induced left action of the graph automorphism group `Γ ≃g Γ` on `SArc Γ s`. -/
instance instMulActionIsoSArc {V : Type*} (Γ : SimpleGraph V) (s : ℕ) :
    MulAction (Γ ≃g Γ) (SArc Γ s) where
  smul φ γ :=
    ⟨fun i ↦ φ (γ.1 i),
      ⟨fun i ↦ φ.map_rel_iff.mpr (γ.2.1 i),
        fun i j hij ↦ φ.injective.ne (γ.2.2 i j hij)⟩⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- A simple graph `Γ` is `(G, s)`-arc-transitive if `s ≥ 1`, `Γ` has an `s`-arc, and
`G ≤ (Γ ≃g Γ)` acts pretransitively on `V` and on `SArc Γ s`. -/
def IsGroupSArcTransitive {V : Type*} (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ))
    (s : ℕ) : Prop :=
  1 ≤ s ∧ Nonempty (SArc Γ s) ∧ MulAction.IsPretransitive G V ∧
    MulAction.IsPretransitive G (SArc Γ s)

/-- **Weiss's Theorem on `s`-Arc-Transitive Graphs** (R. Weiss, *The nonexistence of 8-transitive
graphs*, *Combinatorica* **1** (1981), 309–311): for any finite connected `d`-regular simple
graph `Γ` with `d ≥ 3` that is `(G, s)`-arc-transitive for some `G ≤ (Γ ≃g Γ)`, we have `s ≤ 7`,
and `s = 7` implies `d = 3 ^ f + 1` for some `f ≥ 1`. -/
@[eval_problem]
theorem weiss_sArc_bound {V : Type*} [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {d s : ℕ}
    (hd : 3 ≤ d) (hconn : Γ.Connected) (hreg : Γ.IsRegularOfDegree d)
    (hG : IsGroupSArcTransitive Γ G s) :
    s ≤ 7 ∧ (s = 7 → ∃ f : ℕ, 1 ≤ f ∧ d = 3 ^ f + 1) := by
  sorry

end LeanEval.GroupTheory.WeissSArcBound
