import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import EvalTools.Markers

/-!
# Kunrui Yu's Sharp $p$-Adic Valuation Bound for Multiplicative Forms

This file states Kunrui Yu's sharp explicit upper bound for the $\mathfrak{P}$-adic valuation of
multiplicative forms $\Lambda = \prod_{j=1}^n \alpha_j^{b_j} - 1 \ne 0$ over a number field $L$.

## Main definitions

* `LeanEval.NumberTheory.YuPadicSharp.padicOrder`: the additive $\mathfrak{P}$-adic valuation
  $\mathrm{ord}_{\mathfrak{P}}(x) = -\log(v_{\mathfrak{P}}(x)) \in \mathbb{Z}$ at a height-one
  prime $\mathfrak{P}$ of $\mathcal{O}_L$.
* `LeanEval.NumberTheory.YuPadicSharp.yuSharpHeight`: Kunrui Yu's sharp modified logarithmic height
  $h^\star_D(\alpha) = \max\bigl(h(\alpha), \frac{1}{16 e^2 D^2}\bigr)$, where $h(\alpha)$ is the
  absolute logarithmic Weil height `NumberField.absLogHeight₁ α`.
* `LeanEval.NumberTheory.YuPadicSharp.yuSharpConst`: Kunrui Yu's sharp structural constant
  $C^\star_{\mathrm{Yu}}(n, D, e, f, p) =
  (16 e D)^{2n+2} n^{3/2} \log(2 n D) \log(2 D) e_{\mathfrak{P}}^n \frac{p^f}{(f \log p)^2}$.

## Main results

* `LeanEval.NumberTheory.YuPadicSharp.yu_padic_logarithms_sharp_bound`: Kunrui Yu's sharp
  $\mathfrak{P}$-adic valuation upper bound over arbitrary number fields $L$ and height-one primes
  $\mathfrak{P}$.

## References

* K. Yu, *$p$-adic logarithmic forms and group varieties III*, Forum Math. **19** (2007),
  187–280, p. 190, `doi:10.1515/forum.2007.009`.
* K. Yu, *$p$-adic logarithmic forms and group varieties II*, Acta Arith. **89** (1999),
  337–378, `doi:10.4064/aa-89-4-337-378`.
* A. Baker and G. Wüstholz, *Logarithmic forms and group varieties*, J. reine angew. Math.
  **442** (1993), 19–62, `doi:10.1515/crll.1993.442.19`.
-/

namespace LeanEval.NumberTheory.YuPadicSharp

open IsDedekindDomain
open scoped NumberField

/-- Additive $\mathfrak{P}$-adic valuation $\mathrm{ord}_{\mathfrak{P}}(x) \in \mathbb{Z}$ at a
height-one prime `𝔓` of `𝓞 L`, defined as `-WithZero.log (𝔓.valuation L x)` (with convention
`padicOrder 𝔓 0 = 0`). For nonzero `x : L`, `padicOrder 𝔓 x` equals the exponent of `𝔓` in the
fractional ideal factorization of `(x)`. -/
noncomputable def padicOrder {L : Type*} [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L)) (x : L) : ℤ :=
  -WithZero.log (𝔓.valuation L x)

/-- Kunrui Yu's sharp modified logarithmic height at degree `D`:
$h^\star_D(\alpha) = \max\bigl(h(\alpha), \frac{1}{16 e^2 D^2}\bigr)$, where $h(\alpha)$ is the
absolute logarithmic Weil height `NumberField.absLogHeight₁ α`. -/
noncomputable def yuSharpHeight {L : Type*} [Field L] [CharZero L] (D : ℕ) (α : L) : ℝ :=
  max (NumberField.absLogHeight₁ α) (1 / (16 * Real.exp 1 ^ 2 * (D : ℝ) ^ 2))

/-- Kunrui Yu's sharp $p$-adic structural constant:
$C^\star_{\mathrm{Yu}}(n, D, e, f, p) =
(16 e D)^{2 n + 2} n^{3/2} \log(2 n D) \log(2 D) e^n \frac{p^f}{(f \log p)^2}$,
where `e` is the ramification index and `f` is the inertia degree of $\mathfrak{P}$ over `p`. -/
noncomputable def yuSharpConst (n D e f p : ℕ) : ℝ :=
  (16 * Real.exp 1 * (D : ℝ)) ^ (2 * n + 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
    Real.log (2 * (n : ℝ) * (D : ℝ)) * Real.log (2 * (D : ℝ)) * (e : ℝ) ^ n *
    ((p : ℝ) ^ f / ((f : ℝ) * Real.log (p : ℝ)) ^ 2)

/-- **Kunrui Yu's Sharp $p$-Adic Valuation Bound**: for every number field `L` of degree
$D = [L : \mathbb{Q}]$, height-one prime ideal $\mathfrak{P}$ of $\mathcal{O}_L$ lying above a
rational prime `p` with ramification index $e$ and inertia degree $f$, $n \ge 1$, nonzero bases
$\alpha_1, \dots, \alpha_n \in L^\times$, integer exponents $b_1, \dots, b_n \in \mathbb{Z}$ with
$\Lambda = \prod_{j=1}^n \alpha_j^{b_j} - 1 \ne 0$, and $B \ge 3$ with $\lvert b_j \rvert \le B$,
$$
  \mathrm{ord}_{\mathfrak{P}}(\Lambda)
  < n\, C^\star_{\mathrm{Yu}}(n, D, e, f, p)\, (\log B)\, \prod_{j=1}^n h^\star_D(\alpha_j).
$$

Reference: K. Yu, *$p$-adic logarithmic forms and group varieties III*, Forum Math. **19** (2007),
187–280, p. 190, `doi:10.1515/forum.2007.009`. -/
@[eval_problem]
theorem yu_padic_logarithms_sharp_bound
    {L : Type*} [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ 𝔓.asIdeal = Ideal.span {(p : ℤ)})
    {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → L) (hα : ∀ j, α j ≠ 0)
    (b : Fin n → ℤ) (hΛ : (∏ j, α j ^ b j) - 1 ≠ 0)
    {B : ℝ} (h3B : 3 ≤ B) (hB : ∀ j, |(b j : ℝ)| ≤ B) :
    (padicOrder 𝔓 ((∏ j, α j ^ b j) - 1) : ℝ) <
      (n : ℝ) * yuSharpConst (n := n) (D := Module.finrank ℚ L)
        (e := 𝔓.asIdeal.ramificationIdx ℤ) (f := 𝔓.asIdeal.inertiaDeg ℤ) (p := p) *
      (∏ j, yuSharpHeight (Module.finrank ℚ L) (α j)) * Real.log B := by
  sorry

end LeanEval.NumberTheory.YuPadicSharp
