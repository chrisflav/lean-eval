import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import EvalTools.Markers

/-!
# Fujii–Tsang Second Moment of Zeta Argument Increments

This file formalizes the unconditional Fujii–Tsang asymptotic second-moment theorem for
short-interval increments $S(t + h) - S(t)$ of the argument function
$S(t) = \frac{1}{\pi} \arg \zeta(\frac{1}{2} + it)$ of the Riemann zeta function on the critical
line.

For $t > 0$ such that $\zeta(s)$ has no zeros on the horizontal half-line
$\{\sigma + it : \sigma \ge \frac{1}{2}\}$, the argument function is given by the horizontal
logarithmic-derivative integral
$$S_{\mathrm{horiz}}(t) = -\frac{1}{\pi} \int_{1/2}^{\infty}
  \operatorname{Im}\!\left(\frac{\zeta'}{\zeta}(\sigma + it)\right) d\sigma,$$
and $S(T)$ is defined everywhere as the right-hand limit
$S(T) = \lim_{t \to T^+} S_{\mathrm{horiz}}(t)$ (which agrees with $S_{\mathrm{horiz}}(T)$
outside the countable set of zero ordinates and satisfies the exact Riemann–von Mangoldt identity
$N(T) = \vartheta(T)/\pi + 1 + S(T)$ for all $T \ge 0$).

With the logarithmic zero-density scale $L(T) = \frac{\log T}{2\pi}$, the theorem asserts that
there exists an absolute constant $C > 0$ such that for all $T \ge 3$ and all $0 < h \le 1$,
$$\left| \int_0^T (S(t + h) - S(t))^2 \, dt - \frac{T}{\pi^2} \log(2 + h L(T)) \right|
  \le C T \sqrt{\log(2 + h L(T))}.$$

## References

- A. Fujii, *On the Zeros of Dirichlet $L$-Functions. I*, Trans. Amer. Math. Soc. **196** (1974),
  225–235, DOI: 10.2307/1997025.
- A. Fujii, *On the Zeros of Dirichlet $L$-Functions. II (With Corrections to "On the Zeros of
  Dirichlet $L$-Functions. I" and the Subsequent Papers)*, Trans. Amer. Math. Soc. **267** (1981),
  no. 1, 33–40, DOI: 10.2307/1998566.
- K.-M. Tsang, *The Distribution of the Values of the Riemann Zeta-Function*, Ph.D. Thesis,
  Princeton University (1984), Chapter 13.
- K.-M. Tsang, *Some $\Omega$-theorems for the Riemann zeta-function*, Acta Arith. **46** (1986),
  no. 4, 369–395, DOI: 10.4064/aa-46-4-369-395.
-/

namespace LeanEval.NumberTheory.FujiiZetaArgSecondMoment

open Filter MeasureTheory
open scoped Topology

/-- Horizontal logarithmic-derivative integral
`-(1 / π) ∫_{1/2}^∞ Im(ζ'/ζ(σ + i t)) dσ` defining `(1 / π) arg ζ(1 / 2 + i t)` on zero-free
horizontal lines `Im s = t`. -/
noncomputable def riemannZetaHorizontalArg (t : ℝ) : ℝ :=
  -(Real.pi⁻¹ *
    ∫ σ in Set.Ioi (1 / 2 : ℝ), (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im)

/-- Right-continuous argument function `S(T) = lim_{t → T⁺} riemannZetaHorizontalArg t` of the
Riemann zeta function on the critical line. -/
noncomputable def riemannZetaArg (T : ℝ) : ℝ :=
  limUnder (𝓝[>] T) riemannZetaHorizontalArg

/-- The logarithmic zero-density scale `L(T) = log T / (2 * π)`. -/
noncomputable def logScale (T : ℝ) : ℝ := Real.log T / (2 * Real.pi)

/-- **Fujii–Tsang Second Moment of `S(t)`** (A. Fujii, *Trans. Amer. Math. Soc.* **196** (1974),
225–235 and **267** (1981), no. 1, 33–40; K.-M. Tsang, Ph.D. Thesis, Princeton University (1984),
Chapter 13; *Acta Arith.* **46** (1986), no. 4, 369–395).

There exists an absolute constant `C > 0` such that for all `T ≥ 3` and all `0 < h ≤ 1`, the
short-interval second moment `∫ t in 0..T, (S(t + h) - S(t)) ^ 2` differs from
`(T / π ^ 2) * log (2 + h * L(T))` by at most `C * T * √(log (2 + h * L(T)))`. -/
@[eval_problem]
theorem fujii_riemannZetaArg_second_moment :
    ∃ C > 0, ∀ T : ℝ, 3 ≤ T → ∀ h : ℝ, 0 < h → h ≤ 1 →
      |(∫ t in (0 : ℝ)..T, (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2) -
        (T / Real.pi ^ 2) * Real.log (2 + h * logScale T)| ≤
        C * T * Real.sqrt (Real.log (2 + h * logScale T)) := by
  sorry

end LeanEval.NumberTheory.FujiiZetaArgSecondMoment
