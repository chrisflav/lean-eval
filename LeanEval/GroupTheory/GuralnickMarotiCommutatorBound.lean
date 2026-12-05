import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Commutator.Basic
import EvalTools.Markers

/-!
# Guralnick–Maróti Derived-Subgroup Bound for $n$-BFC Groups

A group $G$ is an *$n$-BFC group* if every conjugacy class of $G$ is finite of cardinality at most
$n$. By a classical theorem of B. H. Neumann (1954), every $n$-BFC group has a finite derived
subgroup $[G, G]$. Guralnick and Maróti (2011) established the quantitative upper bound
$|[G, G]| < n^{(7 + \log_2 n) / 2}$ for every $n$-BFC group with $n > 1$.

## References

* R. M. Guralnick and A. Maróti, *Average dimension of fixed point spaces with applications*,
  Adv. Math. **226** (2011), no. 1, 298–308, Theorem 1.8,
  doi:[10.1016/j.aim.2010.06.023](https://doi.org/10.1016/j.aim.2010.06.023).
-/

namespace LeanEval.GroupTheory.GuralnickMarotiCommutatorBound

/-- A group `G` is an *$n$-BFC group* if every conjugacy class in `G` is finite and has
cardinality at most `n`. -/
def IsNBFC (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∀ g : G, (ConjClasses.mk g).carrier.Finite ∧ (ConjClasses.mk g).carrier.ncard ≤ n

/-- **Guralnick–Maróti Derived-Subgroup Bound** (R. M. Guralnick and A. Maróti,
*Adv. Math.* **226** (2011), 298–308, Theorem 1.8): for every group `G` and every natural number
`n > 1` such that every conjugacy class of `G` is finite of cardinality at most `n`, the derived
subgroup `[G, G]` is finite and satisfies `|[G, G]| < n ^ ((7 + log₂ n) / 2)`. -/
@[eval_problem]
theorem guralnick_maroti_commutator_bound (G : Type*) [Group G] {n : ℕ} (hn : 1 < n)
    (hG : IsNBFC G n) :
    Finite ↥(commutator G) ∧
      (Nat.card ↥(commutator G) : ℝ) <
        (n : ℝ) ^ ((7 + Real.logb 2 (n : ℝ)) / 2) := by
  sorry

end LeanEval.GroupTheory.GuralnickMarotiCommutatorBound
