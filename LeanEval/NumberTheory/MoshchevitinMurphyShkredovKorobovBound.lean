import Mathlib.Algebra.ContinuedFractions.Computation.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Floor
import EvalTools.Markers

namespace LeanEval.NumberTheory.MoshchevitinMurphyShkredovKorobovBound

/-!
# Moshchevitin–Murphy–Shkredov Korobov Bound for Zaremba's Conjecture

Zaremba's conjecture (1972) predicts that there exists an absolute constant `M` (conjecturally
`M = 5`) such that every denominator `q ≥ 2` admits a coprime numerator `1 ≤ a < q` whose regular
continued-fraction expansion `a / q = [0; c₁, …, cₛ]` has all partial quotients bounded by `M`.
Korobov (1963) proved the classical bound `max cᵢ ≪ log q` for prime denominators.

Moshchevitin, Murphy, and Shkredov (*On Korobov Bound Concerning Zaremba's Conjecture*,
*International Mathematics Research Notices (IMRN)*, Vol. 2026, Issue 6 (2026), rnag048,
DOI `10.1093/imrn/rnag048`) improve Korobov's bound to `O(log q / log log q)` for:
1. every sufficiently large denominator `q` whose prime factors are all sufficiently large;
2. every sufficiently large squarefree denominator `q`; and
3. every sufficiently high prime power `p ^ n` for any fixed prime `p`.

We express the partial-quotient bound directly via Mathlib's regular continued fraction
`GenContFract.of ((a : ℚ) / q)` and its partial denominator stream `partDens`.
-/

/-- Existence of a reduced numerator `1 ≤ a < q` with `gcd(a, q) = 1` such that every partial
quotient in the canonical regular continued-fraction expansion of `a / q` is at most `B`. -/
def HasBoundedZarembaNumerator (q : ℕ) (B : ℝ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧
    ∀ (k : ℕ) (b : ℚ), (GenContFract.of ((a : ℚ) / q)).partDens.get? k = some b →
      (b : ℝ) ≤ B

/-- **Moshchevitin–Murphy–Shkredov Korobov Bound**
(N. Moshchevitin, B. Murphy, and I. Shkredov, *On Korobov Bound Concerning Zaremba's Conjecture*,
*International Mathematics Research Notices (IMRN)*, Vol. 2026, Issue 6 (2026), rnag048,
DOI: `10.1093/imrn/rnag048`):
there exist an absolute constant `C > 0` and thresholds `P₀, Q₀ ≥ 3` such that the improved
Korobov partial-quotient bound `HasBoundedZarembaNumerator q (C * (log q / log log q))` holds for:
1. every denominator `q ≥ Q₀` whose prime factors all satisfy `p ≥ P₀`;
2. every squarefree denominator `q ≥ Q₀`; and
3. for each fixed prime `p`, every prime power `p ^ n ≥ 3` with `n ≥ N₀(p)`. -/
@[eval_problem]
theorem moshchevitin_murphy_shkredov_korobov_bound :
    ∃ C > (0 : ℝ), ∃ P₀ Q₀ : ℕ, 3 ≤ P₀ ∧ 3 ≤ Q₀ ∧
      (∀ q : ℕ, Q₀ ≤ q → (∀ p ∈ q.primeFactors, P₀ ≤ p) →
        HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q)))) ∧
      (∀ q : ℕ, Q₀ ≤ q → Squarefree q →
        HasBoundedZarembaNumerator q (C * (Real.log q / Real.log (Real.log q)))) ∧
      (∀ p : ℕ, p.Prime → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → 3 ≤ p ^ n →
        HasBoundedZarembaNumerator (p ^ n)
          (C * (Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ))))) := by
  sorry

end LeanEval.NumberTheory.MoshchevitinMurphyShkredovKorobovBound
