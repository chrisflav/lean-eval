import EvalTools.Markers
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Set.Finite.Basic
import TauCeti.Computability.Jump.Basic

/-!
# Blass–Hirst–Simpson $(\omega + 1)$-Jump Upper Bound for Hindman's Theorem

This file formalizes the effective upper bound for Hindman's Finite Sums Theorem due to
Andreas R. Blass, Jeffry L. Hirst, and Stephen G. Simpson (*Logical analysis of some theorems of
combinatorics and topological dynamics*, Contemporary Mathematics **65**, AMS, 1987, pp. 125–156):
every finite coloring `c : ℕ → Fin r` admits an infinite set `H ⊆ ℕ` of strictly positive integers
whose finite-sums set `FS(H)` is monochromatic for `c` and whose characteristic oracle is Turing
reducible to the $(\omega + 1)$-th Turing jump `c⁽ω⁺¹⁾` of `c`.
-/

namespace LeanEval.Computability.BlassHirstSimpsonHindman

open scoped _root_.Computability

/-- The set `FS(H)` of all sums `∑ y ∈ F, y` over nonempty finite subsets `F ⊆ H` of an additive
commutative monoid `M`. -/
def finiteSums {M : Type*} [AddCommMonoid M] (H : Set M) : Set M :=
  {x : M | ∃ F : Finset M, (F : Set M) ⊆ H ∧ F.Nonempty ∧ ∑ y ∈ F, y = x}

/-- An infinite subset `H ⊆ M` is a Hindman solution for a coloring `c : M → κ` if `c` is constant
on the entire finite-sums set `finiteSums H`. -/
def IsHindmanSolution {M κ : Type*} [AddCommMonoid M] (c : M → κ) (H : Set M) : Prop :=
  H.Infinite ∧ ∃ col : κ, ∀ x ∈ finiteSums H, c x = col

/-- The $\omega$-jump `Z⁽ω⁾` of a set `Z : Set ℕ`: the uniform countable join
`{p | p.unpair.2 ∈ Set.jump^[p.unpair.1] Z}` of its finite iterated Turing jumps. -/
def omegaJump (Z : Set ℕ) : Set ℕ :=
  {p | p.unpair.2 ∈ Set.jump^[p.unpair.1] Z}

/-- **Blass–Hirst–Simpson $(\omega + 1)$-Jump Upper Bound for Hindman's Theorem.**
For every finite palette size `r : ℕ` and every coloring `c : ℕ → Fin r`, there exists an infinite
subset `H : Set ℕ` of strictly positive integers that is a Hindman solution for `c` and is Turing
reducible to the $(\omega + 1)$-th Turing jump of the graph coding
`Nat.unpair ⁻¹' Function.graph fun n ↦ (c n).val` of `c`.

Reference:
* A. R. Blass, J. L. Hirst, and S. G. Simpson (1987), *Logical analysis of some theorems of
  combinatorics and topological dynamics*, Contemporary Mathematics **65**, American Mathematical
  Society, pp. 125–156, DOI: 10.1090/conm/065/891245. -/
@[eval_problem]
theorem blassHirstSimpson_omegaPlusOne_upperBound (r : ℕ) (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ IsHindmanSolution c H ∧
      H.oracle ≤ᵀ
        (omegaJump (Nat.unpair ⁻¹' Function.graph fun n ↦ (c n).val)).jump.oracle := by
  sorry

end LeanEval.Computability.BlassHirstSimpsonHindman
