import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ExponentialSum.Interval
import EvalTools.Markers

/-!
# Bourgain's Exponent Pair

This module states Bourgain's decoupling exponent pair theorem: for every
$0 < \varepsilon \le 29 / 84$, the pair $(13 / 84 + \varepsilon, 55 / 84 + \varepsilon)$ is a
finite-order Graham--Kolesnik exponent pair.

## Main definitions

* `HasMonomialSmoothScaleOrder`: the finite-order Graham--Kolesnik $s$-monomial phase condition
  on $[B, B + h]$ requiring $g \in C^\infty([B, B + h])$ and derivative approximations
  $|g^{(p + 1)}(x) - \sigma (-1)^p (s)_p A B^s x^{-(s + p)}| \le \varepsilon (s)_p A B^s x^{-(s + p)}$
  for all $0 \le p < P$ and $x \in [B, B + h]$.
* `IsGKExponentPair`: the finite-order Graham--Kolesnik exponent pair predicate for
  $(\kappa, \lambda) \in [0, 1/2] \times [1/2, 1]$, using `TauCeti.intervalExpSum`.

## References

* J. Bourgain, *Decoupling, exponential sums and the Riemann zeta function*,
  J. Amer. Math. Soc. **30** (2017), no. 1, 205–224, Theorem 6,
  <https://doi.org/10.1090/jams/860>.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*,
  London Mathematical Society Lecture Note Series **126**, Cambridge University Press, 1991,
  Chapter 3, Section 3.2.
-/

namespace LeanEval.NumberTheory.BourgainExponentPair

/-- Finite-order Graham--Kolesnik $s$-monomial phase condition of derivative order $P$ on
$[B, B + h]$: $s > 0$, $g$ is $C^\infty$ on $[B, B + h]$, and there exists a sign
$\sigma \in \{1, -1\}$ such that for every $0 \le p < P$ and every $x \in [B, B + h]$,
$$\left|g^{(p + 1)}(x) - \sigma (-1)^p \Bigl(\prod_{i = 0}^{p - 1} (s + i)\Bigr) A B^s
x^{-(s + p)}\right| \le \varepsilon \Bigl(\prod_{i = 0}^{p - 1} (s + i)\Bigr) A B^s x^{-(s + p)}.$$
-/
def HasMonomialSmoothScaleOrder (P : ℕ) (g : ℝ → ℝ) (B h s A ε : ℝ) : Prop :=
  0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
        |iteratedDeriv (p + 1) g x -
            σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
              (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
          ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ)))

/-- Finite-order Graham--Kolesnik exponent pair predicate: $(\kappa, \lambda) \in [0, 1/2] \times
[1/2, 1]$ is a *Graham--Kolesnik exponent pair* if for every monomial parameter $s > 0$ there exist
a finite derivative order $P \ge 2$, a relative tolerance $\varepsilon \in (0, 1/2)$, and a
constant $C > 0$ such that for all $B \ge 1$, $1 \le h \le B$, $A > 0$, and every phase $g$
satisfying `HasMonomialSmoothScaleOrder P g B h s A ε`,
$$\left|\sum_{B \le n \le B + h} e(g(n))\right| \le C\bigl(A^\kappa B^\lambda + A^{-1}\bigr).$$ -/
def IsGKExponentPair (κ lam : ℝ) : Prop :=
  0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
    ∀ s : ℝ, 0 < s →
      ∃ P : ℕ, 2 ≤ P ∧
        ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
          ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
            1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialSmoothScaleOrder P g B h s A ε →
              ‖TauCeti.intervalExpSum g B (B + h)‖ ≤ C * (A ^ κ * B ^ lam + A⁻¹)

/-- **Bourgain's exponent pair** (J. Bourgain, *Decoupling, exponential sums and the Riemann zeta
function*, J. Amer. Math. Soc. 30 (2017), no. 1, 205–224, Theorem 6): for every
$0 < \varepsilon \le 29 / 84$, $(13 / 84 + \varepsilon, 55 / 84 + \varepsilon)$ is a
finite-order Graham--Kolesnik exponent pair. -/
@[eval_problem]
theorem bourgain_exponent_pair (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 29 / 84) :
    IsGKExponentPair (13 / 84 + ε) (55 / 84 + ε) := by
  sorry

end LeanEval.NumberTheory.BourgainExponentPair
