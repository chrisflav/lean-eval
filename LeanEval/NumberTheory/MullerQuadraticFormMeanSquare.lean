import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.PosDef
import EvalTools.Markers

/-!
# W. Müller's Mean-Square Theorem for Quadratic Form Representation Numbers (`m ≥ 3`)

This file formalizes the statement of Wolfgang Müller's higher-dimensional mean-square asymptotic
theorem for representation numbers of positive-definite integral quadratic forms
(*Monatsh. Math.* **113** (1992), 121–159, Theorem 6.1):

Let $Q \in \mathrm{M}_m(\mathbb{Z})$ be a primitive even positive-definite symmetric integer Gram
matrix in $m \ge 3$ variables, defining the integral quadratic form
$q_Q(x) = \frac{1}{2} x^{\mathsf{T}} Q x$, and let
$r_Q(n) = \#\{x \in \mathbb{Z}^m \mid q_Q(x) = n\}$ be its representation count.
Then there exists a constant $B > 0$ (depending on $Q$) such that as $x \to \infty$,
$$\sum_{1 \le n \le \lfloor x \rfloor} r_Q(n)^2
  = B x^{m - 1} + O\!\left(x^{\frac{(m - 1)(4 m - 5)}{4 m - 3}}\right).$$

## References

- W. Müller, *The mean square of Dirichlet series associated with automorphic forms*,
  Monatsh. Math. **113** (1992), no. 2, 121–159, Theorem 6.1,
  https://doi.org/10.1007/BF01303063.
-/

namespace LeanEval.NumberTheory.MullerQuadraticFormMeanSquare

open Asymptotics Filter Finset Matrix

/-- A square integer matrix `Q` of size `m` is an even positive-definite Gram matrix if it is
symmetric, positive-definite over `ℝ`, and has even diagonal entries. -/
def IsEvenPosDefGram {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  Q.IsSymm ∧ (Q.map (Int.cast : ℤ → ℝ)).PosDef ∧ ∀ i, Even (Q i i)

/-- The half-Gram integer quadratic form `q_Q(x) = (∑ i, ∑ j, x i * Q i j * x j) / 2` associated
to an `m × m` integer matrix `Q`. When `Q` is symmetric with even diagonal entries, the double sum
is even, so integer division by `2` is exact. -/
def intGramQuad {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℤ) : ℤ :=
  (∑ i, ∑ j, x i * Q i j * x j) / 2

/-- An integer matrix `Q` is a primitive even positive-definite Gram matrix if it is an even
positive-definite Gram matrix and no natural number `d ≠ 1` divides all values
`intGramQuad Q x`. -/
def IsPrimitiveEvenPosDefGram {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  IsEvenPosDefGram Q ∧ ∀ d : ℕ, (∀ x : Fin m → ℤ, (d : ℤ) ∣ intGramQuad Q x) → d = 1

/-- Half-Gram representation count `r_Q(n) = #{x ∈ ℤ^m | intGramQuad Q x = n}`.
For a positive-definite `Q`, each norm shell is finite. -/
noncomputable def gramReprCount {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (n : ℕ) : ℕ :=
  {x : Fin m → ℤ | intGramQuad Q x = (n : ℤ)}.ncard

/-- **W. Müller's mean-square theorem in dimension `m ≥ 3`** (*Monatsh. Math.* **113** (1992),
121–159, Theorem 6.1): for every primitive even positive-definite symmetric integer Gram matrix
`Q : Matrix (Fin m) (Fin m) ℤ` in `m ≥ 3` variables, there exists `B > 0` such that
`∑_{1 ≤ n ≤ ⌊x⌋₊} r_Q(n)^2 = B x^(m - 1) + O(x^((m - 1)(4 m - 5) / (4 m - 3)))` as `x → ∞`. -/
@[eval_problem]
theorem muller_gramReprCount_sq_sum_higher {m : ℕ} (hm : 3 ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsPrimitiveEvenPosDefGram Q) :
    ∃ B : ℝ, 0 < B ∧
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (gramReprCount Q n : ℝ) ^ 2) - B * x ^ (m - 1))
        =O[Filter.atTop]
          (fun x : ℝ ↦ x ^ (((m : ℝ) - 1) * (4 * (m : ℝ) - 5) / (4 * (m : ℝ) - 3))) := by
  sorry

end LeanEval.NumberTheory.MullerQuadraticFormMeanSquare
