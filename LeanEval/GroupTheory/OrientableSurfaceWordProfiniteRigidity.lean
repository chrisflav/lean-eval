import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.SurfaceGroup.Basic
import EvalTools.Markers

/-!
# Profinite Rigidity of Orientable Surface Words

For a word `w` in a finitely generated free group `F = FreeGroup α` (`[Finite α]`), every finite
group `G` inherits a word measure on `G` by pushing forward the uniform distribution on
`Hom(F, G) ≃ (α → G)` along evaluation at `w`. Equivalently, two words `u, w ∈ F` induce the same
word measures on all finite groups if and only if for every finite group `G` and every `g ∈ G`,
the homomorphism fibers `{φ : F →* G // φ u = g}` and `{φ : F →* G // φ w = g}` have the same
cardinality.

A word `w ∈ F` is *profinitely rigid* (or determined by word measures on finite groups) if every
word `u ∈ F` inducing the same word measures as `w` on all finite groups lies in the
`Aut(F)`-orbit of `w`.

This file formalizes the profinite rigidity of the standard closed orientable surface word
`∏_{i=1}^g a_i⁻¹ b_i⁻¹ a_i b_i` in the free group `FreeGroup (Fin g ⊕ Fin g)` of rank `2g` for
every genus `g ≥ 1`.

## References

* H. Wilton, "On the profinite rigidity of surface groups and surface words",
  *C. R. Math. Acad. Sci. Paris* 359(2) (2021), 119–122, doi:10.5802/crmath.121.
* A. Jaikin-Zapirain and I. Morales, "Prosolvable rigidity of surface groups",
  *Selecta Math. (N.S.)* 31 (2025), article no. 86, doi:10.1007/s00029-025-01082-1.
* M. Magee and D. Puder, "Surface words are determined by word measures on groups",
  *Israel J. Math.* 241 (2021), 749–774, doi:10.1007/s11856-021-2113-5.
-/

set_option autoImplicit false

namespace LeanEval.GroupTheory.OrientableSurfaceWordProfiniteRigidity

/-- Two words `u, w` in a finitely generated free group `FreeGroup α` induce the **same word
measures on finite groups** if, for every finite group `G` and every `g : G`, the number of
homomorphisms sending `u` to `g` equals the number of homomorphisms sending `w` to `g`. -/
def SameWordMeasures {α : Type*} [Finite α] (u w : FreeGroup α) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (g : G),
    Nat.card { φ : FreeGroup α →* G // φ u = g } =
      Nat.card { φ : FreeGroup α →* G // φ w = g }

/-- A word `w` in a finitely generated free group `FreeGroup α` is **profinitely rigid** if every
word inducing the same word measures on all finite groups lies in its `MulAut (FreeGroup α)`-orbit.
-/
def IsWordProfinitelyRigid {α : Type*} [Finite α] (w : FreeGroup α) : Prop :=
  ∀ u : FreeGroup α, SameWordMeasures u w → ∃ φ : MulAut (FreeGroup α), φ w = u

/-- **Profinite rigidity of orientable surface words.** For every genus `g ≥ 1`, the standard
closed orientable surface word `∏_{i=1}^g a_i⁻¹ b_i⁻¹ a_i b_i` is profinitely rigid in the free
group `FreeGroup (Fin g ⊕ Fin g)` of rank `2g`: any word inducing the same word measures on all
finite groups lies in its `MulAut`-orbit. -/
@[eval_problem]
theorem orientableSurfaceWord_isWordProfinitelyRigid {g : ℕ} (hg : 1 ≤ g) :
    IsWordProfinitelyRigid (TauCeti.SurfaceGroup.orientableWord
      (fun i : Fin g ↦ FreeGroup.of (Sum.inl i))
      (fun i : Fin g ↦ FreeGroup.of (Sum.inr i)) Fin.elim0) := by
  sorry

end LeanEval.GroupTheory.OrientableSurfaceWordProfiniteRigidity
