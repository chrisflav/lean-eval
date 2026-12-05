import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import TauCeti.NumberTheory.Chebyshev.ResidueClass
import EvalTools.Markers

/-!
# Baker's Bombieri–Vinogradov Theorem for Pairwise Coprime Moduli

This module formalizes Roger C. Baker's Bombieri–Vinogradov-type equidistribution theorem for
pairwise coprime moduli in a dyadic interval with few exceptional moduli: for every real
$A > 0$, there exists $C > 0$ such that for all $x \ge 2$, all $Q \le x^{9/40}$, and every finite
set $S \subset (Q, 2Q] \cap \mathbb{N}$ of pairwise coprime moduli, the number of $q \in S$
satisfying
\[
  \sup_{2 \le y \le x} \max_{u \in (\mathbb{Z}/q\mathbb{Z})^\times}
    \left|\psi(y; q, u) - \frac{y}{\varphi(q)}\right|
    > \frac{x}{\varphi(q)\,(\log x)^A}
\]
is at most $C (\log x)^{34 + A}$.

Reference: Roger C. Baker, *A theorem of Bombieri–Vinogradov type with few exceptional moduli*,
Acta Arith. **195** (2020), no. 3, 313–325, Theorem 1.
<https://doi.org/10.4064/aa190527-7-1>
-/

namespace LeanEval.NumberTheory.BakerPairwiseCoprimeModuli

/-- The maximal coprime progression Chebyshev discrepancy
$E(x; q) = \max_{u \in (\mathbb{Z}/q\mathbb{Z})^\times} |\psi(x; q, u) - x / \varphi(q)|$
for a nonzero modulus $q$. -/
noncomputable def psiModError (q : ℕ) [NeZero q] (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u : (ZMod q)ˣ ↦
    |Chebyshev.psiAP q (u : ZMod q) x - x / (q.totient : ℝ)|

/-- Supremum progression Chebyshev discrepancy
$\sup_{2 \le y \le x} \max_{u \in (\mathbb{Z}/q\mathbb{Z})^\times}
|\psi(y; q, u) - y / \varphi(q)|$, returning $0$ when $q = 0$ or $x < 2$. -/
noncomputable def supPsiModError (q : ℕ) (x : ℝ) : ℝ :=
  if hq : q = 0 then 0
  else sSup ((fun y : ℝ ↦ @psiModError q ⟨hq⟩ y) '' Set.Icc 2 x)

/-- Predicate stating that a finite set $S \subset \mathbb{N}$ consists of pairwise coprime moduli
in the dyadic interval $(Q, 2Q]$. -/
def IsPairwiseCoprimeDyadicModuliSet (S : Finset ℕ) (Q : ℝ) : Prop :=
  (∀ q ∈ S, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q) ∧ Set.Pairwise (S : Set ℕ) Nat.Coprime

/-- Baker's exceptional modulus set within $S$: the moduli $q \in S$ satisfying
$\sup_{2 \le y \le x} E(y; q) > x / (\varphi(q)(\log x)^A)$. -/
noncomputable def psiLinearExceptionalSet (S : Finset ℕ) (x A : ℝ) : Finset ℕ :=
  open scoped Classical in
  S.filter fun q : ℕ ↦ x / ((q.totient : ℝ) * (Real.log x) ^ A) < supPsiModError q x

/-- **Baker's Bombieri–Vinogradov theorem for pairwise coprime moduli**: for every $A > 0$,
there exists $C > 0$ such that for all $x \ge 2$, all $Q \le x^{9/40}$, and every finite set $S$
of pairwise coprime moduli in $(Q, 2Q]$, the number of $q \in S$ satisfying
$\sup_{2 \le y \le x} \max_{u \in (\mathbb{Z}/q\mathbb{Z})^\times}
|\psi(y; q, u) - y / \varphi(q)| > x / (\varphi(q)(\log x)^A)$ is at most $C (\log x)^{34 + A}$.

Reference: Roger C. Baker, *A theorem of Bombieri–Vinogradov type with few exceptional moduli*,
Acta Arith. **195** (2020), no. 3, 313–325, Theorem 1.
<https://doi.org/10.4064/aa190527-7-1> -/
@[eval_problem]
theorem bakerPairwiseCoprimeModuli (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x ≥ (2 : ℝ), ∀ Q : ℝ, Q ≤ x ^ (9 / 40 : ℝ) →
      ∀ S : Finset ℕ, IsPairwiseCoprimeDyadicModuliSet S Q →
        ((psiLinearExceptionalSet S x A).card : ℝ) ≤ C * (Real.log x) ^ (34 + A) := by
  sorry

end LeanEval.NumberTheory.BakerPairwiseCoprimeModuli
