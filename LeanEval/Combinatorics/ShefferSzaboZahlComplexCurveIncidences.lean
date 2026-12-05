import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.RingTheory.Nullstellensatz
import EvalTools.Markers

/-!
# Sheffer–Szabó–Zahl Complex Algebraic Plane-Curve Incidence Bound

This file formalizes the complex point–curve incidence bound for irreducible affine algebraic plane
curves of bounded degree with `K_{2, M}`-free incidence graph, due to Adam Sheffer, Endre Szabó,
and Joshua Zahl, *Point-Curve Incidences in the Complex Plane*, Combinatorica **38** (2018), no. 2,
487–499 (DOI `10.1007/s00493-016-3441-7`).

For every degree bound `d : ℕ`, multiplicity bound `M : ℕ`, and `ε > 0`, there exists `C > 0` such
that every finite point set `P ⊆ ℂ²` and finite family `𝒞` of irreducible complex algebraic plane
curves of degree at most `d` whose incidence graph contains no `K_{2, M}` satisfies
`I(P, 𝒞) ≤ C · (|P|^{2/3 + ε} |𝒞|^{2/3} + |P| + |𝒞|)`.
-/

namespace LeanEval.Combinatorics.ShefferSzaboZahlComplexCurveIncidences

/-- Number of incidences `|{(p, C) ∈ P ×ˢ 𝒞 | p ∈ C}|` between a finite point set `P` and a finite
family `𝒞` of subsets of `α`. -/
noncomputable def curveIncidences {α : Type*} (P : Finset α) (𝒞 : Finset (Set α)) : ℕ :=
  let _ := Classical.decPred fun pc : α × Set α ↦ pc.1 ∈ pc.2
  ((P ×ˢ 𝒞).filter fun pc ↦ pc.1 ∈ pc.2).card

/-- Existence of a complete bipartite incidence configuration `K_{s, t}` in `P × 𝒞`: there exist
subsets `A ⊆ P` of cardinality `s` and `B ⊆ 𝒞` of cardinality `t` with `p ∈ C` for all `p ∈ A`
and `C ∈ B`. -/
def HasCompleteBipartiteIncidences {α : Type*} (P : Finset α) (𝒞 : Finset (Set α))
    (s t : ℕ) : Prop :=
  ∃ (A : Finset α) (B : Finset (Set α)),
    A ⊆ P ∧ B ⊆ 𝒞 ∧ A.card = s ∧ B.card = t ∧ ∀ p ∈ A, ∀ C ∈ B, p ∈ C

/-- Predicate asserting that `C ⊆ K²` is the affine zero locus of an irreducible bivariate
polynomial `g ∈ K[X₀, X₁]` of total degree at most `d`. -/
def IsIrreduciblePlaneCurveDegLe (K : Type*) [Field K] (d : ℕ) (C : Set (Fin 2 → K)) : Prop :=
  ∃ g : MvPolynomial (Fin 2) K,
    Irreducible g ∧ g.totalDegree ≤ d ∧ C = MvPolynomial.zeroLocus K (Ideal.span {g})

/-- **Sheffer–Szabó–Zahl complex algebraic plane-curve incidence theorem.** For every degree bound
`d : ℕ`, multiplicity bound `M : ℕ`, and `ε > 0`, there exists `C > 0` such that every finite
point set `P ⊆ ℂ²` and finite family `𝒞` of irreducible complex algebraic plane curves of degree
at most `d` whose incidence graph contains no `K_{2, M}` satisfies
`I(P, 𝒞) ≤ C · (|P|^{2/3 + ε} |𝒞|^{2/3} + |P| + |𝒞|)`.

Published reference: A. Sheffer, E. Szabó, and J. Zahl, "Point-Curve Incidences in the Complex
Plane," *Combinatorica* **38** (2018), no. 2, 487–499. -/
@[eval_problem]
theorem sheffer_szabo_zahl_complex_irr_curve_incidences
    (d M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (Fin 2 → ℂ)) (𝒞 : Finset (Set (Fin 2 → ℂ))),
        (∀ γ ∈ 𝒞, IsIrreduciblePlaneCurveDegLe ℂ d γ) →
        ¬ HasCompleteBipartiteIncidences P 𝒞 2 M →
        (curveIncidences P 𝒞 : ℝ) ≤
          C * ((P.card : ℝ) ^ (2 / 3 + ε) * (𝒞.card : ℝ) ^ (2 / 3 : ℝ) +
            (P.card : ℝ) + (𝒞.card : ℝ)) := by
  sorry

end LeanEval.Combinatorics.ShefferSzaboZahlComplexCurveIncidences
