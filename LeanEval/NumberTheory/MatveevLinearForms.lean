import Mathlib.NumberTheory.Height.NumberField
import EvalTools.Markers

/-!
# Matveev's Theorem on Linear Forms in Logarithms

This module states Corollary 2.3 of E. M. Matveev (2000, *Izvestiya: Mathematics* **64**, no. 6,
1217–1269, p. 1221), giving a fully explicit lower bound for nonvanishing homogeneous
$\mathbb{Z}$-linear forms
\[
  \Lambda = \sum_{i=1}^n b_i \ell_i
\]
in fixed complex logarithms $\ell_i \in \mathbb{C}$ ($\exp(\ell_i) = \sigma(\alpha_i)$) of nonzero
elements $\alpha_1, \dots, \alpha_n \in L^\times$ of a number field $L$ of degree
$D = [L : \mathbb{Q}]$ under a complex embedding $\sigma : L \hookrightarrow \mathbb{C}$, with
real-embedding index $\kappa(\sigma) = [\mathbb{R}(\sigma(L)) : \mathbb{R}] \in \{1, 2\}$.

## References

- E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms
  of algebraic numbers. II*, Izvestiya: Mathematics **64** (2000), no. 6, 1217–1269, Corollary 2.3
  (p. 1221). DOI: `10.1070/IM2000v064n06ABEH000314`.
  (Russian original: *Izv. Ross. Akad. Nauk Ser. Mat.* **64** (2000), no. 6, 125–180.)
- Y. Bugeaud, M. Mignotte, and S. Siksek, *Classical and modular approaches to exponential
  Diophantine equations I. Fibonacci and Lucas perfect powers*, Annals of Mathematics **163**
  (2006), no. 3, 969–1018, Theorem 9.4 (p. 990). DOI: `10.4007/annals.2006.163.969`.
-/

namespace LeanEval.NumberTheory.MatveevLinearForms

open scoped Classical in
/-- Real-embedding index $\kappa(\sigma) = [\mathbb{R}(\sigma(L)) : \mathbb{R}] \in \{1, 2\}$ of a
complex embedding $\sigma : L \hookrightarrow \mathbb{C}$: `1` when $\sigma(L) \subseteq \mathbb{R}$,
and `2` otherwise. -/
noncomputable def embeddingRealIndex {L : Type*} [Ring L] (σ : L →+* ℂ) : ℕ :=
  if ∀ x : L, (σ x).im = 0 then 1 else 2

/-- Matveev's (2000, Corollary 2.3) explicit structural constant
\[
  C_1(n, \kappa) = \min\left\{\frac{1}{\kappa}\left(\frac{e n}{2}\right)^\kappa 30^{n+3} n^{3.5},
    \; 2^{6n+20}\right\}.
\] -/
noncomputable def matveevConst (n κ : ℕ) : ℝ :=
  min ((κ : ℝ)⁻¹ * (Real.exp 1 * (n : ℝ) / 2) ^ κ * 30 ^ (n + 3) * (n : ℝ) ^ (3.5 : ℝ))
    ((2 : ℝ) ^ (6 * n + 20))

/-- Matveev's (2000, Corollary 2.3) explicit lower-bound magnitude
\[
  M(n, \kappa, D, B, A) = C_1(n, \kappa)\, D^2 \log(e D) \log(e B) \prod_{i=1}^n A_i.
\] -/
noncomputable def matveevLowerBoundRHS (n κ D : ℕ) (B : ℝ) (A : Fin n → ℝ) : ℝ :=
  matveevConst n κ * (D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)) *
    Real.log (Real.exp 1 * B) * ∏ i : Fin n, A i

/-- **Matveev's Theorem for Homogeneous Linear Forms in Logarithms** (Matveev 2000, Corollary 2.3):
for every number field `L` of degree $D = [L : \mathbb{Q}]$, every complex embedding
$\sigma : L \hookrightarrow \mathbb{C}$ with real-embedding index
$\kappa = [\mathbb{R}(\sigma(L)) : \mathbb{R}] \in \{1, 2\}$, every $n \ge 1$, nonzero elements
$\alpha_1, \dots, \alpha_n \in L^\times$, fixed complex logarithms $\ell_1, \dots, \ell_n \in
\mathbb{C}$ satisfying $\exp(\ell_i) = \sigma(\alpha_i)$, and integers $b_1, \dots, b_n \in
\mathbb{Z}$ whose linear form $\Lambda = \sum_{i=1}^n b_i \ell_i$ is nonzero, whenever
$\lvert b_i \rvert \le B$ and $\max\{D\, h(\alpha_i), \lVert \ell_i \rVert, 0.16\} \le A_i$ for
all $i$, one has
\[
  \log \lVert \Lambda \rVert >
    -\min\left\{\frac{1}{\kappa}\left(\frac{e n}{2}\right)^\kappa 30^{n+3} n^{3.5},
      \; 2^{6n+20}\right\}
      D^2 \log(e D) \log(e B) \prod_{i=1}^n A_i.
\]

Reference: E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the
logarithms of algebraic numbers. II*, Izvestiya: Mathematics **64** (2000), no. 6, 1217–1269,
Corollary 2.3 (p. 1221). DOI: `10.1070/IM2000v064n06ABEH000314`. -/
@[eval_problem]
theorem matveev_linear_forms_logarithms
    {L : Type*} [Field L] [NumberField L] (σ : L →+* ℂ)
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → L) (ℓ : Fin n → ℂ) (b : Fin n → ℤ)
    (B : ℝ) (A : Fin n → ℝ)
    (hα : ∀ i : Fin n, α i ≠ 0)
    (hℓ : ∀ i : Fin n, Complex.exp (ℓ i) = σ (α i))
    (hΛ : (∑ i : Fin n, (b i : ℂ) * ℓ i) ≠ 0)
    (hB : ∀ i : Fin n, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin n,
      max ((Module.finrank ℚ L : ℝ) * NumberField.absLogHeight₁ (α i))
        (max ‖ℓ i‖ 0.16) ≤ A i) :
    -matveevLowerBoundRHS n (embeddingRealIndex σ) (Module.finrank ℚ L) B A <
      Real.log ‖∑ i : Fin n, (b i : ℂ) * ℓ i‖ := by
  sorry

end LeanEval.NumberTheory.MatveevLinearForms
