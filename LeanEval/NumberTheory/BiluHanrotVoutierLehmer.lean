import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Prime.Defs
import EvalTools.Markers

/-!
# Bilu–Hanrot–Voutier and Abouzaid Primitive Divisor Theorem for Lehmer Sequences

This module states the complete classification of primitive prime divisors of Lehmer sequences
for all indices $k \ge 5$ with $k \ne 6$, due to Bilu, Hanrot, and Voutier (2001) and completed
by Abouzaid (2006) (building on earlier work of Ward (1955), Stewart (1977), and Voutier (1995)).

Given a Lehmer pair $(\zeta, \eta) \in \mathbb{C}^2$ with coprime nonzero integer parameters
$c_1 = (\zeta + \eta)^2$ and $c_2 = \zeta \eta$ such that $\zeta / \eta$ is not a root of unity,
the associated integer Lehmer sequence $(\widetilde{u}_k(c_1, c_2))_{k \ge 0}$ is defined by
$\widetilde{u}_0 = 0$, $\widetilde{u}_1 = 1$,
$\widetilde{u}_{n + 2} = \widetilde{u}_{n + 1} - c_2 \widetilde{u}_n$ for even $n$, and
$\widetilde{u}_{n + 2} = c_1 \widetilde{u}_{n + 1} - c_2 \widetilde{u}_n$ for odd $n$
(equivalently, $\widetilde{u}_k = (\zeta^k - \eta^k)/(\zeta - \eta)$ for odd $k$ and
$\widetilde{u}_k = (\zeta^k - \eta^k)/(\zeta^2 - \eta^2)$ for even $k$).
A prime $p$ is a *primitive prime divisor* of $\widetilde{u}_k(c_1, c_2)$ if
$p \mid \widetilde{u}_k(c_1, c_2)$, $p \nmid c_1 (c_1 - 4 c_2) = (\zeta^2 - \eta^2)^2$, and
$p \nmid \widetilde{u}_j(c_1, c_2)$ for all $1 \le j < k$.

Because replacing $(c_1, c_2)$ by $(-c_1, -c_2)$ leaves $|\widetilde{u}_k|$ and the set of
primitive prime divisors invariant, the classification is expressed in terms of the
sign-normalized pair $(a, b) = (c_1, c_2)$ if $c_1 > 0$ and $(a, b) = (-c_1, -c_2)$ if $c_1 \le 0$.
For every $k \ge 5$ with $k \ne 6$, $\widetilde{u}_k(c_1, c_2)$ admits a primitive prime divisor
if and only if $(k, a, b)$ does not satisfy `IsBhvDefectiveLehmer`:
* for $k \ge 7$ with $k \notin \{8, 10, 12\}$, there are exactly $26$ sporadic sign-normalized
  defective triples (all with $7 \le k \le 30$, and in particular none for $k > 30$);
* for $k \in \{5, 8, 10, 12\}$ and $a$ a perfect square (the Lucas case $a = P^2$), there are
  finitely many exceptional pairs $(a, b)$ ($7$ for $k = 5$, $2$ for $k = 8$, $3$ for $k = 10$,
  and $6$ for $k = 12$);
* for $k \in \{5, 8, 10, 12\}$ and $a$ non-square, defectiveness is equivalent to the exact
  cyclotomic-factor value condition on $\Phi_k(a, b)$.

## References

* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, Theorem 1.4 and Tables 1, 2, 4.
  DOI: `10.1515/crll.2001.080`.
* M. Abouzaid, *Les nombres de Lucas et Lehmer sans diviseur primitif*, J. Théor. Nombres
  Bordeaux **18** (2006), no. 2, 299–313, Theorem 1.1.
  DOI: `10.5802/jtnb.545`.
* P. M. Voutier, *Primitive divisors of Lucas and Lehmer sequences*, Math. Comp. **64** (1995),
  no. 210, 869–888. DOI: `10.1090/S0025-5718-1995-1284673-6`.
-/

namespace LeanEval.NumberTheory.BiluHanrotVoutierLehmer

/-- A non-degenerate coprime Lehmer pair: complex roots $(\zeta, \eta) \in \mathbb{C}^2$ with
coprime nonzero integer parameters $c_1 = (\zeta + \eta)^2$ and $c_2 = \zeta \eta$ such that
$\zeta / \eta$ is not a root of unity. -/
structure IsLehmerPair (ζ η : ℂ) (c₁ c₂ : ℤ) : Prop where
  /-- Square-sum parameter identity $(\zeta + \eta)^2 = c_1$. -/
  add_sq_eq : (ζ + η) ^ 2 = (c₁ : ℂ)
  /-- Product parameter identity $\zeta \eta = c_2$. -/
  mul_eq : ζ * η = (c₂ : ℂ)
  /-- Non-vanishing of the first integer parameter $c_1 \ne 0$. -/
  c1_ne_zero : c₁ ≠ 0
  /-- Non-vanishing of the second integer parameter $c_2 \ne 0$. -/
  c2_ne_zero : c₂ ≠ 0
  /-- Coprimality $\gcd(|c_1|, |c_2|) = 1$ of the integer parameters. -/
  coprime_c1_c2 : Nat.Coprime c₁.natAbs c₂.natAbs
  /-- Non-degeneracy: $(\zeta / \eta)^m \ne 1$ for every $m \ge 1$. -/
  div_pow_ne_one : ∀ {m : ℕ}, 1 ≤ m → (ζ / η) ^ m ≠ 1

/-- The integer Lehmer sequence $(\widetilde{u}_k(c_1, c_2))_{k \ge 0}$, defined by
$\widetilde{u}_0 = 0$, $\widetilde{u}_1 = 1$,
$\widetilde{u}_{n + 2} = \widetilde{u}_{n + 1} - c_2 \widetilde{u}_n$ for even $n$, and
$\widetilde{u}_{n + 2} = c_1 \widetilde{u}_{n + 1} - c_2 \widetilde{u}_n$ for odd $n$. -/
def lehmerSeqInt (c₁ c₂ : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (if Even n then 1 else c₁) * lehmerSeqInt c₁ c₂ (n + 1) - c₂ * lehmerSeqInt c₁ c₂ n

/-- Predicate asserting that $p$ is a primitive prime divisor of the integer Lehmer number
$\widetilde{u}_k(c_1, c_2)$: $p$ is prime, $(p : \mathbb{Z}) \mid \widetilde{u}_k(c_1, c_2)$,
$(p : \mathbb{Z}) \nmid c_1 (c_1 - 4 c_2)$, and $(p : \mathbb{Z}) \nmid \widetilde{u}_j(c_1, c_2)$
for every $1 \le j < k$. -/
def IsLehmerPrimitiveDivisor (c₁ c₂ : ℤ) (k p : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ k ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j

/-- The $26$ sign-normalized sporadic defective Lehmer triples $(k, a, b)$ for $7 \le k \le 30$
with $k \notin \{8, 10, 12\}$ and $a = |c_1| > 0$, classified by Bilu, Hanrot, and Voutier
(2001), Table 2. -/
def bhvSporadicLehmerTriplesGeSeven : Finset (ℕ × ℤ × ℤ) :=
  {(7, 1, 2), (7, 1, 5), (7, 3, 2), (7, 5, 3), (7, 13, 4), (7, 14, 9),
    (9, 5, 2), (9, 7, 2), (9, 7, 3),
    (13, 1, 2), (14, 3, 4), (14, 5, 2), (14, 7, 2), (14, 7, 3), (14, 19, 5), (14, 22, 9),
    (15, 7, 2), (15, 10, 3), (18, 1, 2), (18, 3, 2), (18, 5, 3), (24, 3, 2), (24, 5, 2),
    (26, 7, 2), (30, 1, 2), (30, 2, 3)}

/-- Complete Bilu–Hanrot–Voutier (2001) and Abouzaid (2006) classification predicate for
$k$-defective sign-normalized Lehmer parameter triples $(k, a, b)$ ($a = |c_1| > 0$, $k \ge 5$,
$k \ne 6$):
* for $k \ge 7$ with $k \notin \{8, 10, 12\}$, $(k, a, b)$ belongs to the $26$-element sporadic set
  `bhvSporadicLehmerTriplesGeSeven` (BHV 2001, Table 2);
* for $k \in \{5, 8, 10, 12\}$ and $a$ a perfect square (the Lucas case $a = P^2$), $(a, b)$
  belongs to the finite exceptional list of BHV (2001), Table 1, and Abouzaid (2006), Theorem 1.1;
* for $k \in \{5, 8, 10, 12\}$ and $a$ non-square, the $k$-th cyclotomic factor $\Phi_k(a, b)$
  satisfies the exact finite-value condition characterizing non-existence of a primitive prime
  divisor. -/
def IsBhvDefectiveLehmer (k : ℕ) (a b : ℤ) : Prop :=
  (k, a, b) ∈ bhvSporadicLehmerTriplesGeSeven ∨
  (k = 5 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = -1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
      (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 11) ∨ (a = 144 ∧ b = 55) ∨ (a = 144 ∧ b = 377))) ∨
    (¬ IsSquare a ∧ ((a ^ 2 - 3 * a * b + b ^ 2).natAbs = 1 ∨
      (a ^ 2 - 3 * a * b + b ^ 2).natAbs = 5)))) ∨
  (k = 8 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 7))) ∨
    (¬ IsSquare a ∧ ((a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 1 ∨
      (a ^ 2 - 4 * a * b + 2 * b ^ 2).natAbs = 2)))) ∨
  (k = 10 ∧ ((IsSquare a ∧ ((a = 4 ∧ b = 3) ∨ (a = 25 ∧ b = 7) ∨ (a = 25 ∧ b = 18))) ∨
    (¬ IsSquare a ∧ ((a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 1 ∨
      (a ^ 2 - 5 * a * b + 5 * b ^ 2).natAbs = 5)))) ∨
  (k = 12 ∧ ((IsSquare a ∧ ((a = 1 ∧ b = -1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
      (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨ (a = 4 ∧ b = 15))) ∨
    (¬ IsSquare a ∧ ((a ^ 2 - 4 * a * b + b ^ 2).natAbs = 1 ∨
      (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 2 ∨
      (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 3 ∨
      (a ^ 2 - 4 * a * b + b ^ 2).natAbs = 6))))

/-- **Unified Bilu–Hanrot–Voutier and Abouzaid Primitive Divisor Theorem** for all indices
$k \ge 5$ with $k \ne 6$: for any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every integer
$k \ge 5$ with $k \ne 6$, the $k$-th integer Lehmer number $\widetilde{u}_k(c_1, c_2)$ admits a
primitive prime divisor if and only if the sign-normalized triple $(k, a, b)$ (with
$(a, b) = (c_1, c_2)$ when $c_1 > 0$ and $(a, b) = (-c_1, -c_2)$ when $c_1 \le 0$) does not
satisfy `IsBhvDefectiveLehmer`.

References:
* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, Theorem 1.4 and Tables 1, 2, 4.
  DOI: `10.1515/crll.2001.080`.
* M. Abouzaid, *Les nombres de Lucas et Lehmer sans diviseur primitif*, J. Théor. Nombres
  Bordeaux **18** (2006), no. 2, 299–313, Theorem 1.1.
  DOI: `10.5802/jtnb.545`.
* P. M. Voutier, *Primitive divisors of Lucas and Lehmer sequences*, Math. Comp. **64** (1995),
  no. 210, 869–888. DOI: `10.1090/S0025-5718-1995-1284673-6`. -/
@[eval_problem]
theorem bilu_hanrot_voutier_lehmer_ge_five
    {ζ η : ℂ} {c₁ c₂ : ℤ} (h : IsLehmerPair ζ η c₁ c₂)
    {k : ℕ} (hk5 : 5 ≤ k) (hk6 : k ≠ 6) :
    (∃ p : ℕ, IsLehmerPrimitiveDivisor c₁ c₂ k p) ↔
      ¬ IsBhvDefectiveLehmer k (if 0 < c₁ then c₁ else -c₁) (if 0 < c₁ then c₂ else -c₂) := by
  sorry

end LeanEval.NumberTheory.BiluHanrotVoutierLehmer
