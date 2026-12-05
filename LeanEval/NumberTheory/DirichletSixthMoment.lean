import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import EvalTools.Markers

/-!
# Uniform Sixth Moment of Dirichlet $L$-Functions on $\mathrm{Re}(s) = 7/12$

This file formalizes the statement of the uniform sixth-moment bound for Dirichlet $L$-functions
along the vertical line $\mathrm{Re}(s) = 7/12$: for every $\varepsilon > 0$, there exist
$\delta > 0$ and $C > 0$ such that for all moduli $q \ge 1$, all Dirichlet characters
$\chi \bmod q$, and all real numbers $N > 1$ and $T \ge 1$ with $q \le N^\delta$,
$$\int_{-T}^T \|L(\chi, 7 / 12 + it)\|^6\,dt \le C\,T\,(N T)^\varepsilon.$$

For $q = 1$ (and $N = 2$), this specializes to Ivić's sixth-moment theorem
$\int_{-T}^T \|\zeta(7/12 + it)\|^6\,dt \ll_\varepsilon T^{1 + \varepsilon}$
(Ivić 1985, Chapter 8, Theorem 8.4 and Eq. (8.80)). The uniform extension to Dirichlet
$L$-functions combines Ivić's large-values method with Meurman's generalization of Atkinson's
formula and critical-line twelfth-moment estimate for Dirichlet $L$-functions
(Meurman 1984, 1986).

## References

- A. Ivić, *The Riemann Zeta-Function: The Theory of the Riemann Zeta-Function with Applications*,
  John Wiley & Sons, 1985 (Chapter 8, Theorem 8.4 and Eq. (8.80); Dover reprint, 2003).
- T. Meurman, *The Mean Twelfth Power of Dirichlet $L$-functions on the Critical Line*,
  Ann. Acad. Sci. Fenn. Ser. A I Math. Dissertationes 52 (1984), 44 pp.
- T. Meurman, *A generalization of Atkinson's formula to $L$-functions*,
  Acta Arith. 47 (1986), no. 4, 351–370.
-/

namespace LeanEval.NumberTheory.DirichletSixthMoment

open Complex

/-- **Uniform Sixth-Moment Theorem for Dirichlet $L$-Functions on $\mathrm{Re}(s) = 7/12$**
(Ivić 1985; Meurman 1984, 1986).

For every $\varepsilon > 0$, there exist $\delta > 0$ and $C > 0$ such that for every modulus
$q \ge 1$, every Dirichlet character $\chi$ modulo $q$, and all real numbers $N > 1$ and $T \ge 1$
satisfying $q \le N^\delta$,
$$\int_{-T}^T \|L(\chi, 7 / 12 + it)\|^6\,dt \le C\,T\,(N T)^\varepsilon.$$ -/
@[eval_problem]
theorem exists_integral_norm_LFunction_seven_twelfths_pow_six_le
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N T : ℝ),
        1 < N → 1 ≤ T → (q : ℝ) ≤ N ^ δ →
          (∫ t in (-T)..T,
            ‖DirichletCharacter.LFunction χ ((7 / 12 : ℂ) + (t : ℂ) * I)‖ ^ 6) ≤
            C * T * (N * T) ^ ε := by
  sorry

end LeanEval.NumberTheory.DirichletSixthMoment
