import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import EvalTools.Markers

/-!
# Hanany–Meiri–Puder Commutator-Power Word Profinite Rigidity

For a finitely generated free group `FreeGroup α`, every word `w : FreeGroup α` induces a
*word measure* on each finite group `G`: pushing forward the uniform distribution on
`Hom(FreeGroup α, G) ≃ (α → G)` along evaluation at `w` assigns to `g : G` the probability
`|{φ : FreeGroup α →* G | φ w = g}| / |G|^{|α|}`. Two words `u, w : FreeGroup α` induce the
same word measure on every finite group if and only if these homomorphism fiber cardinalities
coincide for every finite group `G` and every `g : G`.

A word `w : FreeGroup α` is *profinitely rigid* if every word `u : FreeGroup α` inducing the
same word measures on all finite groups lies in the `MulAut (FreeGroup α)`-orbit of `w`.

In *Some orbits of free words that are determined by measures on finite groups*
(*J. Algebra* **555** (2020), 305–324, Theorem 1.4, doi:10.1016/j.jalgebra.2020.03.013),
Liam Hanany, Chen Meiri, and Doron Puder proved that for every nonzero integer `d`, the
commutator power `[x, y]^d` is profinitely rigid in the rank-2 free group `F₂`.
-/

namespace LeanEval.GroupTheory.HananyMeiriPuderCommutatorPowerRigidity

open scoped commutatorElement

/-- Two words `u, w` in a finitely generated free group `FreeGroup α` induce the same word
measures on finite groups if, for every finite group `G` and every `g : G`, the number of
homomorphisms `FreeGroup α →* G` sending `u` to `g` equals the number sending `w` to `g`. -/
def SameWordMeasures {α : Type*} [Finite α] (u w : FreeGroup α) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (g : G),
    Nat.card { φ : FreeGroup α →* G // φ u = g } =
      Nat.card { φ : FreeGroup α →* G // φ w = g }

/-- A word `w` in a finitely generated free group `FreeGroup α` is profinitely rigid if every
word inducing the same word measures on all finite groups lies in its
`MulAut (FreeGroup α)`-orbit. -/
def IsWordProfinitelyRigid {α : Type*} [Finite α] (w : FreeGroup α) : Prop :=
  ∀ u : FreeGroup α, SameWordMeasures u w → ∃ φ : MulAut (FreeGroup α), φ w = u

/-- The commutator word `⁅x₀, x₁⁆ = x₀ * x₁ * x₀⁻¹ * x₁⁻¹` in the rank-2 free group
`FreeGroup (Fin 2)`. -/
def commutatorWord : FreeGroup (Fin 2) :=
  ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆

/-- **Hanany–Meiri–Puder Commutator-Power Rigidity** (L. Hanany, C. Meiri, and D. Puder,
"Some orbits of free words that are determined by measures on finite groups", *J. Algebra* 555
(2020), 305–324, Theorem 1.4, doi:10.1016/j.jalgebra.2020.03.013): for every nonzero integer `d`,
the commutator power `[x, y]^d` is profinitely rigid in `F₂`. -/
@[eval_problem]
theorem hanany_meiri_puder_commutator_power_rigidity
    (d : ℤ) (hd : d ≠ 0) :
    IsWordProfinitelyRigid (commutatorWord ^ d) := by
  sorry

end LeanEval.GroupTheory.HananyMeiriPuderCommutatorPowerRigidity
