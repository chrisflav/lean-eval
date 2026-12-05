import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Units.Regulator
import EvalTools.Markers

/-!
# Bugeaud–Győry Explicit Bound for Thue Equations

This module states the explicit upper bound of Bugeaud and Győry (1996, Theorem 3) for the integer
solutions of irreducible Thue equations $F(x, y) = m$ of degree $n \ge 3$ in terms of the unit rank
$r$ and regulator $R$ of the associated number field $K = \mathbb{Q}(\alpha)$.

Given a polynomial $f \in \mathbb{Z}[X]$ irreducible over $\mathbb{Q}$ of degree $n \ge 3$ and its
homogenization $F(X, Y) = Y^n f(X / Y) \in \mathbb{Z}[X, Y]$, a root $\alpha \in K$ generating
$K = \mathbb{Q}(\alpha)$, a coefficient height bound $H \ge \max(3, \max_i |f_i|)$, a nonzero
integer $m$, and $B \ge \max(|m|, e)$, every solution $(x, y) \in \mathbb{Z}^2$ of $F(x, y) = m$
satisfies
\[
  \max(|x|, |y|) \le
    \exp\Bigl(3^{r + 27} (r + 1)^{7 r + 19} n^{2 n + 6 r + 14}\,
      R \max(\log R, 1)\bigl(R + \log(H B)\bigr)\Bigr).
\]

Reference: Y. Bugeaud and K. Győry (1996), *Bounds for the solutions of Thue-Mahler equations and
norm form equations*, Acta Arith. 74(3), 273–292, Theorem 3.
<https://doi.org/10.4064/aa-74-3-273-292>
-/

namespace LeanEval.NumberTheory.BugeaudGyoryThue

open NumberField
open scoped Polynomial

/-- The Bugeaud–Győry structural constant
$c(r, n) = 3^{r + 27} (r + 1)^{7 r + 19} n^{2 n + 6 r + 14}$ for a Thue equation of degree $n$
over a number field of unit rank $r$. -/
noncomputable def bugeaudGyoryConst (r n : ℕ) : ℝ :=
  (3 : ℝ) ^ (r + 27) * (r + 1 : ℝ) ^ (7 * r + 19) * (n : ℝ) ^ (2 * n + 6 * r + 14)

/-- **Bugeaud–Győry explicit bound for Thue equations**: let $f \in \mathbb{Z}[X]$ be irreducible
over $\mathbb{Q}$ of degree $n \ge 3$ with homogenization $F(X, Y) = Y^n f(X / Y)$, let
$\alpha \in K$ be a root of $f$ generating the number field $K = \mathbb{Q}(\alpha)$, and let
$r = \mathrm{rank}(\mathcal{O}_K^\times)$ and $R$ be the unit rank and regulator of $K$. For any
real $H \ge 3$ bounding the absolute values of the coefficients of $f$, any nonzero integer
$m \in \mathbb{Z} \setminus \{0\}$, any real $B \ge \max(|m|, e)$, and every integer solution
$(x, y) \in \mathbb{Z}^2$ of $F(x, y) = m$,
\[
  \max(|x|, |y|) \le
    \exp\Bigl(c(r, n)\, R \max(\log R, 1)\bigl(R + \log(H B)\bigr)\Bigr),
\]
where $c(r, n) = 3^{r + 27} (r + 1)^{7 r + 19} n^{2 n + 6 r + 14}$.

Reference: Y. Bugeaud and K. Győry (1996), *Bounds for the solutions of Thue-Mahler equations and
norm form equations*, Acta Arith. 74(3), 273–292, Theorem 3 (DOI: `10.4064/aa-74-3-273-292`). -/
@[eval_problem]
theorem bugeaudGyory_thue_bound
    {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hn : 3 ≤ f.natDegree)
    (α : K) (hα : Polynomial.aeval α f = 0)
    (hK : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤)
    {H B : ℝ} (hH3 : 3 ≤ H) (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H)
    {m : ℤ} (hm : m ≠ 0) (hB : max |(m : ℝ)| (Real.exp 1) ≤ B)
    {x y : ℤ} (hxy : MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = m) :
    max |(x : ℝ)| |(y : ℝ)| ≤
      Real.exp (bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
        max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B))) := by
  sorry

end LeanEval.NumberTheory.BugeaudGyoryThue
