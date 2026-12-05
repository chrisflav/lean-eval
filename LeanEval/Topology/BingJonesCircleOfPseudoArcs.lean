import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import EvalTools.Markers

/-!
# Bing–Jones Circle of Pseudo-Arcs

Formalization of the existence of the Bing–Jones circle of pseudo-arcs (R. H. Bing and
F. Burton Jones, *"Another homogeneous plane continuum"*, Transactions of the American
Mathematical Society **90**(1) (1959), 171–192, Theorem 1 and Section 4): there exists a
homogeneous plane continuum `P ⊆ ℝ × ℝ` admitting a terminal monotone open surjection
`f : P → Circle` onto the unit circle with nondegenerate fibers.
-/

namespace LeanEval.Topology.BingJonesCircleOfPseudoArcs

open Set

section Definitions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `K` of a topological space `X` is a *continuum* if `K` is nonempty, compact, and
connected. -/
def IsContinuum (K : Set X) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ IsConnected K

/-- A map `f : X → Y` between topological spaces is a *monotone surjection* if `f` is continuous,
surjective, and every point fiber `f ⁻¹' {y}` is connected. -/
def IsMonotoneSurjection (f : X → Y) : Prop :=
  Continuous f ∧ Function.Surjective f ∧ ∀ y : Y, IsConnected (f ⁻¹' {y})

/-- A map `f : X → Y` between topological spaces is a *terminal decomposition map* if `f` is a
monotone surjection, an open map, and every continuum `K ⊆ X` either projects to a subsingleton in
`Y` or is saturated (`K = f ⁻¹' (f '' K)`). Equivalently, `f` is a continuous, open, monotone
surjection whose point fibers are terminal subcontinua of `X`. -/
def IsTerminalDecompositionMap (f : X → Y) : Prop :=
  IsMonotoneSurjection f ∧ IsOpenMap f ∧
    ∀ K : Set X, IsContinuum K → (f '' K).Subsingleton ∨ K = f ⁻¹' (f '' K)

end Definitions

/-- **Bing–Jones Existence of the Circle of Pseudo-Arcs** (R. H. Bing and F. Burton Jones,
*"Another homogeneous plane continuum"*, Transactions of the American Mathematical Society
**90**(1) (1959), 171–192, Theorem 1 and Section 4): there exists a plane continuum
`P ⊆ ℝ × ℝ` admitting a terminal decomposition map `f : P → Circle` onto the unit circle such
that `P` is homogeneous under self-homeomorphisms and every fiber `f ⁻¹' {z}` is nondegenerate. -/
@[eval_problem]
theorem exists_circleOfPseudoArcs :
    ∃ (P : Set (ℝ × ℝ)) (f : P → Circle),
      IsContinuum P ∧
      IsTerminalDecompositionMap f ∧
      (∀ x y : P, ∃ h : P ≃ₜ P, h x = y) ∧
      ∀ z : Circle, (f ⁻¹' {z}).Nontrivial := by
  sorry

end LeanEval.Topology.BingJonesCircleOfPseudoArcs
