import Mathlib
import EvalTools.Markers

namespace LeanEval.Topology.PoorRinotShelahGroup

/-!
# Poór–Rinot ZFC Shelah-Group Existence Theorem

A group $G$ is called an **$n$-Shelah group** (for a positive integer $n$) if $A^n = G$ for every
subset $A \subseteq G$ of full cardinality $|A| = |G|$, where $A^n$ denotes the $n$-fold pointwise
product $\{a_1 \cdots a_n \mid a_1, \dots, a_n \in A\}$.

In 1980, Saharon Shelah constructed an uncountable $6640$-Shelah group under the Continuum
Hypothesis ($\mathrm{CH}$). Márk Poór and Assaf Rinot (*A Shelah group in ZFC*, *Forum of
Mathematics, Pi*, 2025, Vol. 13, e13, DOI: 10.1017/fmp.2025.5; Main Theorem / Theorem A and
Lemma 5.11) eliminated $\mathrm{CH}$ and proved in ZFC that there exists a $10120$-Shelah group $G$
of cardinality $\aleph_1$ satisfying two additional structural properties:

1. every countable subgroup $H \le G$ admits a conjugate $g H g^{-1}$ intersecting $H$ trivially
   (via a continuous filtration of malnormal countable subgroups), which together with the
   $10120$-Shelah property implies that $G$ admits no non-discrete $T_1$ group topology; and
2. every finite family of one-variable group polynomials over $G$ not vanishing at $1$ admits a
   non-identity common non-root, meaning that $G \setminus \{1\}$ is not closed in the Zariski
   topology on $G$ (a nonalgebraic unconditionally closed set).
-/

open scoped Cardinal Pointwise

universe u

/-- A group `G` is **$n$-Shelah** if `n > 0` and for every subset `A ⊆ G` of the same cardinality
as `G` (`#A = #G`), the `n`-fold pointwise subset product `A ^ n` equals `Set.univ`. -/
def IsShelahGroup (G : Type*) [Group G] (n : ℕ) : Prop :=
  0 < n ∧ ∀ A : Set G, #A = #G → A ^ n = Set.univ

/-- A one-variable polynomial over a group `G`, representing the word
$x \mapsto a_0 x^{\varepsilon_1} a_1 x^{\varepsilon_2} \cdots a_{k-1} x^{\varepsilon_k} a_k$.
Each entry `(a, s)` in `factors` contributes `a * x` when `s = true` and `a * x⁻¹` when
`s = false`, followed by the trailing constant `last`. -/
structure GroupPolynomial (G : Type*) where
  /-- Prefix factors `(a_i, ε_{i+1})` giving `a_i * x^(±1)`. -/
  factors : List (G × Bool)
  /-- Trailing constant coefficient `a_k : G`. -/
  last : G

namespace GroupPolynomial

/-- Auxiliary evaluation of the prefix factors `(a_i, s_i)` at `x : G`. -/
def evalFactors {G : Type*} [Group G] (x : G) : List (G × Bool) → G
  | [] => 1
  | (a, true) :: rest => a * x * evalFactors x rest
  | (a, false) :: rest => a * x⁻¹ * evalFactors x rest

/-- Evaluation of a `GroupPolynomial G` at `x : G`. -/
def eval {G : Type*} [Group G] (p : GroupPolynomial G) (x : G) : G :=
  evalFactors x p.factors * p.last

end GroupPolynomial

/-- **Poór–Rinot ZFC Shelah-group existence theorem** (M. Poór and A. Rinot, *A Shelah group in
ZFC*, *Forum of Mathematics, Pi* **13** (2025), e13, Main Theorem and Lemma 5.11): in every
universe `u`, there exists a `10120`-Shelah group `G : Type u` of cardinality `ℵ₁` such that every
countable subgroup `H ≤ G` has a conjugate `g * H * g⁻¹` intersecting `H` trivially and every
finite family of group polynomials not vanishing at `1` admits a non-identity common non-root. -/
@[eval_problem]
theorem exists_poor_rinot_shelah_group :
    ∃ (G : Type u) (_ : Group G),
      #G = Cardinal.aleph 1 ∧
      IsShelahGroup G 10120 ∧
      (∀ H : Subgroup G, Countable H →
        ∃ g : G, H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H = ⊥) ∧
      (∀ (n : ℕ) (ps : Fin n → GroupPolynomial G),
        (∀ i : Fin n, (ps i).eval 1 ≠ 1) →
        ∃ x : G, x ≠ 1 ∧ ∀ i : Fin n, (ps i).eval x ≠ 1) := by
  sorry

end LeanEval.Topology.PoorRinotShelahGroup
