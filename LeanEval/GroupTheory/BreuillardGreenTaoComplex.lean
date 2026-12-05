import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Combinatorics.Additive.ApproximateSubgroup
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import EvalTools.Markers

namespace LeanEval.GroupTheory.BreuillardGreenTaoComplex

open scoped Pointwise

/-!
# Breuillard–Green–Tao Linear Approximate Subgroup Theorem over `ℂ`

For every dimension `n ≥ 2`, there exist constants `c > 0` and `ε ∈ (0, 1)` depending only on `n`
such that every finite `k`-approximate subgroup `X ⊆ GL_n(ℂ)` intersects some left coset `g • H`
of a nilpotent subgroup `H ≤ GL_n(ℂ)` of nilpotency class at most `n - 1` in at least
`ε * |X| / k ^ c` elements.

## References

* E. Breuillard, B. Green, and T. Tao,
  *Approximate subgroups of linear groups*,
  Geom. Funct. Anal. **21** (2011), no. 4, 774–819, Theorem 2.5.
  DOI: 10.1007/s00039-011-0122-y.
* E. Breuillard and B. Green,
  *Approximate groups, II: the solvable linear case*,
  Q. J. Math. **62** (2011), no. 3, 513–521, Theorem 1.4.
  DOI: 10.1093/qmath/haq011.
-/

/-- **Breuillard–Green–Tao Linear Approximate Subgroup Theorem over `ℂ`**: for every dimension
`n ≥ 2`, there exist constants `c > 0` and `ε ∈ (0, 1)` such that every finite `k`-approximate
subgroup `X ⊆ GL_n(ℂ)` meets some left coset `g • H` of a nilpotent subgroup `H ≤ GL_n(ℂ)` of
nilpotency class at most `n - 1` in at least `ε * X.ncard / k ^ c` elements. -/
@[eval_problem]
theorem breuillard_green_tao_complex (n : ℕ) (hn : 2 ≤ n) :
    ∃ (c ε : ℝ), 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {k : ℝ} {X : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)},
        X.Finite → IsApproximateSubgroup k X →
        ∃ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
          (g : Matrix.GeneralLinearGroup (Fin n) ℂ),
          Group.IsNilpotent H ∧ Group.nilpotencyClass H ≤ n - 1 ∧
          ε * (X.ncard : ℝ) / k ^ c ≤
            ((X ∩ g • (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))).ncard : ℝ) := by
  sorry

end LeanEval.GroupTheory.BreuillardGreenTaoComplex
