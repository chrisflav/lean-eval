import Mathlib.NumberTheory.Height.NumberField
import EvalTools.Markers

/-!
# Matveev's Theorem for Linear Forms in Three Logarithms

This module states Matveev's explicit lower bound (Matveev 2000, Theorem 2.1 specialized to
$n = 3$; Mignotte–Voutier 2024, Theorem 3.1) for nonvanishing homogeneous linear forms
\[
  \Lambda = b_0 \ell_0 + b_1 \ell_1 + b_2 \ell_2
\]
in three $\mathbb{Q}$-linearly independent complex logarithms $\ell_j \in \mathbb{C}$
($\exp(\ell_j) = \alpha_j$) of nonzero algebraic numbers $\alpha_0, \alpha_1, \alpha_2$ lying in
a finite-degree intermediate field $K \subseteq \mathbb{C}$ of degree $D = [K : \mathbb{Q}]$ and
real-embedding index $\chi = [\mathbb{R}(K) : \mathbb{R}] \in \{1, 2\}$.

## References

- E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms
  of algebraic numbers. II*, Izvestiya: Mathematics **64** (2000), no. 6, 1217–1269, Theorem 2.1
  ($n = 3$, using $20.2 + \log(3^{5.5}) \le 26.25$).
  DOI: `10.1070/IM2000v064n06ABEH000314`.
- M. Mignotte and P. Voutier, *A kit for linear forms in three logarithms*, Mathematics of
  Computation **93** (2024), no. 348, 1903–1951, Theorem 3.1.
  DOI: `10.1090/mcom/3908`.
-/

namespace LeanEval.NumberTheory.MatveevThreeLogs

/-- Structural constant
\[
  \kappa_1(D, \chi) = \frac{5 \cdot 16^5}{6\chi} e^3 (7 + 2\chi) \left(\frac{3e}{2}\right)^\chi
    \bigl(26.25 + \log(D^2 \log(e D))\bigr)
\]
in Matveev's Theorem 2.1 for three logarithms over a number field of degree $D$ and real-embedding
index $\chi \in \{1, 2\}$. -/
noncomputable def matveevThreeKappa (D χ : ℕ) : ℝ :=
  ((5 * (16 : ℝ) ^ 5) / (6 * (χ : ℝ))) * (Real.exp 1) ^ 3 * (7 + 2 * (χ : ℝ)) *
    ((3 * Real.exp 1 / 2) ^ χ) *
    (26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))))

/-- Explicit magnitude
\[
  M_3(D, \chi, A, B) = \kappa_1(D, \chi)\, D^2 A_0 A_1 A_2 \log\bigl(1.5 e D B \log(e D)\bigr)
\]
in Matveev's Theorem 2.1 for three logarithms. -/
noncomputable def matveevThreeLowerBoundRHS (D χ : ℕ) (A : Fin 3 → ℝ) (B : ℝ) : ℝ :=
  matveevThreeKappa D χ * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 *
    Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)))

open scoped Classical in
/-- Real-embedding index $\chi = [\mathbb{R}(K) : \mathbb{R}] \in \{1, 2\}$ of a complex
intermediate field $K \subseteq \mathbb{C}$: `1` when $K \subseteq \mathbb{R}$, and `2`
otherwise. -/
noncomputable def matveevRealIndex (K : IntermediateField ℚ ℂ) : ℕ :=
  if ∀ x ∈ K, (x : ℂ).im = 0 then 1 else 2

/-- **Matveev's Theorem 2.1 for linear forms in three logarithms**: for any finite-degree
intermediate field $K \subseteq \mathbb{C}$ of degree $D = [K : \mathbb{Q}]$ and real-embedding
index $\chi = [\mathbb{R}(K) : \mathbb{R}] \in \{1, 2\}$, nonzero elements
$\alpha_0, \alpha_1, \alpha_2 \in K \setminus \{0\}$, $\mathbb{Q}$-linearly independent complex
logarithms $\ell_j \in \mathbb{C}$ with $\exp(\ell_j) = \alpha_j$, integer exponents
$b_0, b_1, b_2 \in \mathbb{Z}$ with $b_0 \ne 0$, and real parameters $A_0, A_1, A_2, B$
satisfying $A_j \ge \max\{D\, h(\alpha_j), \lVert \ell_j \rVert, 0.16\}$ and
$B \ge \max_j \lvert b_j \rvert A_j / A_0$, one has
\[
  \log \lVert \Lambda \rVert > -M_3(D, \chi, A, B),
  \qquad \Lambda = b_0 \ell_0 + b_1 \ell_1 + b_2 \ell_2.
\]

References:
- E. M. Matveev (2000), *An explicit lower bound for a homogeneous rational linear form in
  logarithms of algebraic numbers. II*, Izv. Math. 64(6), 1217–1269, Theorem 2.1 ($n = 3$, using
  $20.2 + \log(3^{5.5}) \le 26.25$).
- M. Mignotte and P. Voutier (2024), *A kit for linear forms in three logarithms*,
  Math. Comp. 93(348), 1903–1951, Theorem 3.1. -/
@[eval_problem]
theorem matveev_three_logs
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (α : Fin 3 → K) (ℓ : Fin 3 → ℂ) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hα₀ : ∀ j : Fin 3, (α j : ℂ) ≠ 0)
    (hℓ : ∀ j : Fin 3, Complex.exp (ℓ j) = (α j : ℂ))
    (hℓ_li : LinearIndependent ℚ ℓ)
    (hb₀ : b 0 ≠ 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (α j : ℂ))
        (max ‖ℓ j‖ 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ B) :
    -matveevThreeLowerBoundRHS (Module.finrank ℚ K) (matveevRealIndex K) A B <
      Real.log ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖ := by
  sorry

end LeanEval.NumberTheory.MatveevThreeLogs
