import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.CircleMethod.RamanujanSum
import TauCeti.NumberTheory.Harmonic.StieltjesGammaOne
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import EvalTools.Markers

/-!
# Milinovich–Ng Conditional Off-Diagonal Zero-Moment Asymptotic

This file formalizes Milinovich and Ng's conditional asymptotic formula for twisted discrete
moments of the derivative of the Riemann zeta function at its nontrivial zeros:
$$\sum_{0 < \operatorname{Im} \rho \le T} m_\rho \zeta'(\rho) A(\rho) B(1 - \rho),$$
where $A(s) = \sum_{1 \le m \le M} \alpha_m m^{-s}$ and
$B(s) = \sum_{1 \le n \le N} \beta_n n^{-s}$ are Dirichlet polynomials of lengths
$M, N \le T^{1/2 - \delta}$ ($0 < \delta < 1/2$) with coefficients satisfying
$\|\alpha_m\|, \|\beta_n\| \le A T^\varepsilon$.

Assuming the Riemann Hypothesis, contour integration of
$\frac{\zeta'}{\zeta}(s)\zeta'(s) A(s) B(1 - s)$ combined with the functional equation of $\zeta$
and a stationary-phase evaluation of the resulting oscillatory Mellin integrals splits the zero sum
into a diagonal main term (`mainRight - mainLeftConj`, involving Euler's constant $\gamma_0$, the
first Stieltjes constant $\gamma_1$, and the convolution $\Lambda * \log$) plus an error controlled
by $(1 + A^2) T^{1 - \delta/2 + 2\varepsilon}$, the $L \ge 2$ principal-character residue bound
`offDiagErr` (weighted by $\Lambda_2(L) + \Lambda(L) \log T$), and the non-principal character
exponential-sum remainder `nonPrincipalErr` (weighted by the kernel
$e(k N_0 / L) - c_L(k) / \varphi(L)$).

## References

* M. B. Milinovich and N. Ng, *Lower bounds for moments of $\zeta'(\rho)$*,
  Int. Math. Res. Not. IMRN **2014**, no. 12, 3190–3216, Proposition 5.3,
  <https://doi.org/10.1093/imrn/rnt028>.
* S. M. Gonek, *Mean values of the Riemann zeta function and its derivatives*,
  Invent. Math. **75** (1984), no. 1, 123–141, <https://doi.org/10.1007/BF01403094>.
* J. B. Conrey, A. Ghosh, and S. M. Gonek, *Simple zeros of the Riemann zeta-function*,
  Proc. London Math. Soc. (3) **76** (1998), no. 3, 497–522,
  <https://doi.org/10.1112/S0024611598000306>.
-/

namespace LeanEval.NumberTheory.MilinovichNgOffDiagonalZeroMoment

/-- The finite set of nontrivial zeros `ρ` of `riemannZeta` with imaginary part in `(0, T]`,
obtained by filtering `TauCeti.LFunctions.zetaZerosWithinHeight T` to the upper half-plane. -/
noncomputable def zetaZerosIoc (T : ℝ) : Finset ℂ := by
  classical
  exact (TauCeti.LFunctions.zetaZerosWithinHeight T).filter (fun ρ ↦ 0 < ρ.im)

/-- The second von Mangoldt function `Λ₂(n) = ∑_{d ∣ n} μ(d) (log (n / d)) ^ 2`. -/
noncomputable def vonMangoldtTwo (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (Real.log ((n / d : ℕ) : ℝ)) ^ 2

/-- The non-principal Dirichlet character exponential kernel modulo `L`:
`e(k N₀ / L) - c_L(k) / φ(L)` for `L ≥ 1` (and `0` for `L = 0`), where `c_L(k)` is the Ramanujan
sum `TauCeti.ramanujanSum L k`. When `L ≥ 1` and `Nat.Coprime L N₀`, character orthogonality
identifies this with
`φ(L)⁻¹ ∑_{ψ ≠ 1 (mod L)} ψ(N₀) ∑_{u ∈ (ℤ / L ℤ)ˣ} conj(ψ(u)) e(k u / L)`. -/
noncomputable def nonPrincipalExpKernel (L N₀ k : ℕ) : ℂ :=
  if L = 0 then 0
  else
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k * N₀ : ℕ) : ℂ) / (L : ℂ)) -
      TauCeti.ramanujanSum L k / (L.totient : ℂ)

/-- **Milinovich–Ng conditional off-diagonal zero-moment asymptotic**
(M. B. Milinovich and N. Ng, *Int. Math. Res. Not. IMRN* **2014**, no. 12, 3190–3216,
Proposition 5.3).

Assuming `RiemannHypothesis`, for any `0 < δ < 1 / 2` and `ε > 0`, there exists `C > 0` such that
for all `T ≥ 2 π`, `A ≥ 0`, and Dirichlet polynomials
`A(s) = ∑_{1 ≤ m ≤ M} α m * m ^ (-s)` and `B(s) = ∑_{1 ≤ n ≤ N} β n * n ^ (-s)` of lengths
`M, N ≤ T ^ (1 / 2 - δ)` with `‖α m‖, ‖β n‖ ≤ A * T ^ ε`, the multiplicity-weighted zero sum
`∑_{0 < Im ρ ≤ T} m_ρ * ζ'(ρ) * A(ρ) * B(1 - ρ)` equals `mainRight - mainLeftConj` up to
`C * ((1 + A ^ 2) * T ^ (1 - δ / 2 + 2 * ε) + offDiagErr + nonPrincipalErr)`. -/
@[eval_problem]
theorem milinovich_ng_off_diagonal_zero_moment (hRH : RiemannHypothesis) :
    ∀ {δ ε : ℝ}, 0 < δ → δ < 1 / 2 → 0 < ε → ∃ C > 0, ∀ {T A : ℝ} {M N : ℕ} (α β : ℕ → ℂ),
      2 * Real.pi ≤ T → 0 ≤ A → (M : ℝ) ≤ T ^ (1 / 2 - δ) → (N : ℝ) ≤ T ^ (1 / 2 - δ) →
      (∀ m ∈ Finset.Icc 1 M, ‖α m‖ ≤ A * T ^ ε) → (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ A * T ^ ε) →
      let L_T : ℝ := Real.log (T / (2 * Real.pi))
      let γ₀ : ℝ := Real.eulerMascheroniConstant
      let γ₁ : ℝ := TauCeti.stieltjesGammaOne
      let mainRight : ℂ := ((T / (2 * Real.pi) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 (N / m), (α m * β (m * r) / ((m * r : ℕ) : ℂ)) *
          ((((L_T ^ 2 - 2 * L_T + 2) - 2 * (L_T - 1) * Real.log r + (∑ d ∈ r.divisors,
            ArithmeticFunction.vonMangoldt d * Real.log ((r / d : ℕ) : ℝ))) : ℝ) : ℂ)
      let mainLeftConj : ℂ := ((T / (4 * Real.pi) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 (N / m), (α m * β (m * r) / ((m * r : ℕ) : ℂ)) *
          ((((L_T - Real.log r) ^ 2 - 2 * (1 + γ₀) * (L_T - Real.log r) +
            2 * (1 + γ₀ + γ₀ ^ 2 + 3 * γ₁) : ℝ) : ℂ))
      let offDiagErr : ℝ := T * ∑ L ∈ Finset.Icc 2 M,
        ∑ N₀ ∈ (Finset.Icc 1 N).filter (Nat.Coprime L),
          ((vonMangoldtTwo L + ArithmeticFunction.vonMangoldt L * Real.log T) /
            ((L : ℝ) * (N₀ : ℝ))) *
            ‖∑ d ∈ Finset.Icc 1 (min (M / L) (N / N₀)), α (d * L) * β (d * N₀) / (d : ℂ)‖
      let nonPrincipalErr : ℝ := ‖∑ L ∈ Finset.Icc 2 M,
        ∑ N₀ ∈ (Finset.Icc 1 N).filter (Nat.Coprime L),
          ((∑ d ∈ Finset.Icc 1 (min (M / L) (N / N₀)), α (d * L) * β (d * N₀) / (d : ℂ)) /
            (L : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊(L : ℝ) * T / (2 * Real.pi * (N₀ : ℝ))⌋₊,
            (((∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d *
                Real.log ((k / d : ℕ) : ℝ)) : ℝ) : ℂ) *
              nonPrincipalExpKernel L N₀ k‖
      ‖(∑ ρ ∈ zetaZerosIoc T,
          (TauCeti.LFunctions.zetaZeroMult ρ : ℂ) * deriv riemannZeta ρ *
            (∑ m ∈ Finset.Icc 1 M, α m * (m : ℂ) ^ (-ρ)) *
            (∑ n ∈ Finset.Icc 1 N, β n * (n : ℂ) ^ (-(1 - ρ)))) - (mainRight - mainLeftConj)‖ ≤
        C * ((1 + A ^ 2) * T ^ (1 - δ / 2 + 2 * ε) + offDiagErr + nonPrincipalErr) := by
  sorry

end LeanEval.NumberTheory.MilinovichNgOffDiagonalZeroMoment
