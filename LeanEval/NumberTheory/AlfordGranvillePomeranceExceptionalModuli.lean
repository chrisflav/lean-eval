import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.PrimeCounting
import EvalTools.Markers

/-!
# Alford–Granville–Pomerance Exceptional-Modulus Prime Theorem

This module formalizes the Alford–Granville–Pomerance (1994) uniform lower bound for primes in
arithmetic progressions outside a bounded set of exceptional moduli: for every real exponent
$0 < B < 5/12$, there exist $D \in \mathbb{N}$ and $x_0 \ge e^2$ such that for every $x \ge x_0$,
there exists a finite set $\mathcal{D}$ of at most $D$ exceptional moduli exceeding $\log x$ such
that for every modulus $1 \le n \le x^B$ not divisible by any $d \in \mathcal{D}$, every integer
$b$ coprime to $n$, and every real $z \ge n x^{1 - B}$,
\[
  \frac{\pi(\lfloor z \rfloor_+)}{2 \varphi(n)} < \pi(z; n, b).
\]

Reference: W. R. Alford, A. Granville, and C. Pomerance, *There are infinitely many Carmichael
numbers*, Ann. of Math. (2) **139** (1994), no. 3, 703–722, Theorem 2.1 and (0.3).
<https://doi.org/10.2307/2118576>
-/

namespace LeanEval.NumberTheory.AlfordGranvillePomeranceExceptionalModuli

/-- The finite set of primes $p \le \lfloor z \rfloor_+$ satisfying $p \equiv b \pmod n$. -/
noncomputable def primesMod (n : ℕ) (b : ℤ) (z : ℝ) : Finset ℕ :=
  (Nat.primesBelow (⌊z⌋₊ + 1)).filter (fun p : ℕ ↦ (p : ℤ) ≡ b [ZMOD (n : ℤ)])

/-- The Alford–Granville–Pomerance exceptional-modulus prime lower-bound property at exponent
$B \in \mathbb{R}$: there exist $D \in \mathbb{N}$ and $x_0 \ge e^2$ such that for every
$x \ge x_0$, outside a finite set $\mathcal{D}$ of at most $D$ exceptional moduli exceeding
$\log x$, every modulus $1 \le n \le x^B$ not divisible by any $d \in \mathcal{D}$, every integer
$b$ coprime to $n$, and every real $z \ge n x^{1 - B}$ satisfy
$\pi(\lfloor z \rfloor_+) / (2 \varphi(n)) < \#\mathrm{primesMod}(n, b, z)$. -/
def HasExceptionalModulusPrimes (B : ℝ) : Prop :=
  ∃ D : ℕ, ∃ x₀ : ℝ, Real.exp 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∃ calD : Finset ℕ, calD.card ≤ D ∧ (∀ d ∈ calD, Real.log x < (d : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ B → (∀ d ∈ calD, ¬ d ∣ n) →
        ∀ b : ℤ, Int.gcd b n = 1 → ∀ z : ℝ, (n : ℝ) * x ^ (1 - B) ≤ z →
          (Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) <
            ((primesMod n b z).card : ℝ)

/-- **Alford–Granville–Pomerance Exceptional-Modulus Prime Theorem**:
for every real exponent $0 < B < 5 / 12$, `HasExceptionalModulusPrimes B` holds.

Reference: W. R. Alford, A. Granville, and C. Pomerance, *There are infinitely many Carmichael
numbers*, Ann. of Math. (2) **139** (1994), no. 3, 703–722, Theorem 2.1 and (0.3). -/
@[eval_problem]
theorem alfordGranvillePomerance_primesMod {B : ℝ} (hB_pos : 0 < B)
    (hB_lt : B < 5 / 12) : HasExceptionalModulusPrimes B := by
  sorry

end LeanEval.NumberTheory.AlfordGranvillePomeranceExceptionalModuli
