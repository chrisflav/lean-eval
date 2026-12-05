import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import EvalTools.Markers

/-!
# Robin's Conditional Divisor-Sum Inequality

Under the Riemann Hypothesis, every integer $n > 5040$ satisfies Robin's inequality:
\[
  \sigma(n) < e^{\gamma} \, n \log \log n,
\]
equivalently $G(n) := \sigma(n) / (n \log \log n) < e^{\gamma}$, where $\sigma(n) = \sum_{d \mid n} d$
is the sum-of-divisors function (`σ 1 n`) and $\gamma$ is the Euler–Mascheroni constant
(`Real.eulerMascheroniConstant`).

The threshold $5040 < n$ is sharp: $n = 5040 = 2^4 \cdot 3^2 \cdot 5 \cdot 7$ satisfies
$\sigma(5040) = 19344 > 19237.06 \approx e^{\gamma} \cdot 5040 \cdot \log \log 5040$.

## References

- Guy Robin (1984), *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*,
  J. Math. Pures Appl. (9) 63, no. 2, 187–213 (MR0774171), Théorème 1.
- Jeffrey C. Lagarias (2002), *An Elementary Problem Equivalent to the Riemann Hypothesis*,
  Amer. Math. Monthly 109, no. 6, 534–543 (DOI: 10.1080/00029890.2002.11919883).
- YoungJu Choie, Nicolas Lichiardopol, Pieter Moree, and Patrick Solé (2007), *On Robin's
  criterion for the Riemann hypothesis*, J. Théor. Nombres Bordeaux 19, no. 2, 357–372
  (DOI: 10.5802/jtnb.591).
-/

namespace LeanEval.NumberTheory.RobinDivisorSumInequality

open scoped ArithmeticFunction.sigma

/-- **Robin's conditional divisor-sum inequality** (Robin 1984, Théorème 1): assuming
`RiemannHypothesis`, every integer $n > 5040$ satisfies
$\sigma(n) < e^{\gamma} n \log \log n$, where $\sigma(n) = \sum_{d \mid n} d$ is the
sum-of-divisors function and $\gamma$ is the Euler–Mascheroni constant. -/
@[eval_problem]
theorem robin_divisor_sum_inequality (hRH : RiemannHypothesis) {n : ℕ} (hn : 5040 < n) :
    (σ 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  sorry

end LeanEval.NumberTheory.RobinDivisorSumInequality
