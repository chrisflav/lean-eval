import Mathlib.Data.Fintype.Card
import EvalTools.Markers

/-!
# Ge–Ling Existence Theorem for $4$-GDDs of Type $2^u m^1$

A *group divisible design* ($k$-GDD) on a finite point set `X` consists of a partition `groups` of
`X` into nonempty subsets (groups) and a family `blocks` of `k`-element subsets of `X` such that:
1. every block intersects every group in at most one point, and
2. every pair of distinct points from different groups belongs to a unique block.

A group partition has exponential *type* $2^u m^1$ if it consists of $u$ groups of size $2$ and one
distinguished group of size $m$ (so when $m = 2$, type $2^u 2^1$ coincides with uniform type
$2^{u+1}$).

Elementary counting shows that for $u \ge 1$, a $4$-GDD of type $2^u m^1$ can exist only if
$u \ge 6$, $u \equiv 0 \pmod 3$, $m \equiv 2 \pmod 3$, and $2 \le m \le u - 1$; moreover, no
$4$-GDD of type $2^6 5^1$ exists. Ge and Ling (2004) proved that these conditions are also
sufficient except for $(u, m) = (6, 5)$ and at most the five possible exceptions
$(21, 17)$, $(33, 23)$, $(33, 29)$, $(39, 35)$, and $(57, 44)$.

## References

* G. Ge and A. C. H. Ling, "Group divisible designs with block size four and group type
  $g^u m^1$ for small $g$," *Discrete Mathematics* **285** (2004), no. 1–3, 97–120,
  DOI: `10.1016/j.disc.2004.04.003`.
* G. Ge, "Group Divisible Designs," in *Handbook of Combinatorial Designs*, 2nd ed.,
  C. J. Colbourn and J. H. Dinitz (eds.), Chapman & Hall/CRC, Boca Raton, FL, 2007, pp. 255–260,
  DOI: `10.1201/9781420010541`.
-/

namespace LeanEval.Combinatorics.GeLingFourGDD

open Finset

/-- A finite family `P` of subsets of `X` is a *parallel class* (partition of `X`) if every member
is nonempty, distinct members are disjoint, and every point `x : X` belongs to some member of `P`.
-/
def IsParallelClass {X : Type*} (P : Finset (Finset X)) : Prop :=
  (∀ G ∈ P, G.Nonempty) ∧ (P : Set (Finset X)).PairwiseDisjoint id ∧ ∀ x : X, ∃ G ∈ P, x ∈ G

/-- A pair `(groups, blocks)` of finite subset families on `X` is a *set-theoretic group divisible
design* (GDD) if `groups` partitions `X`, every block meets every group in at most one point, and
every pair of distinct points from different groups lies in a unique block. -/
def IsSetGDD {X : Type*} (groups blocks : Finset (Finset X)) : Prop :=
  IsParallelClass groups ∧
    (∀ A ∈ blocks, ∀ G ∈ groups, ∀ ⦃x y : X⦄, x ∈ A → x ∈ G → y ∈ A → y ∈ G → x = y) ∧
    ∀ ⦃x y : X⦄, x ≠ y → (∀ G ∈ groups, ¬(x ∈ G ∧ y ∈ G)) →
      ∃! A, A ∈ blocks ∧ x ∈ A ∧ y ∈ A

/-- A set-theoretic GDD `(groups, blocks)` is a *uniform `k`-GDD* if every block `A ∈ blocks` has
cardinality `k`. -/
def IsUniformSetGDD {X : Type*} (k : ℕ) (groups blocks : Finset (Finset X)) : Prop :=
  IsSetGDD groups blocks ∧ ∀ A ∈ blocks, #A = k

/-- A group family `groups` has *mixed exponential type $2^u m^1$* if there exists a distinguished
group `G₀ ∈ groups` of size `m` such that the remaining `u` groups in `groups` each have size `2`.
-/
def HasGroupTypeTwoPowOne {X : Type*} (u m : ℕ) (groups : Finset (Finset X)) : Prop :=
  ∃ G₀ ∈ groups, #G₀ = m ∧ #groups = u + 1 ∧ ∀ G ∈ groups, G ≠ G₀ → #G = 2

/-- Admissible Ge–Ling parameter pairs `(u, m)` for $4$-GDDs of exponential type $2^u m^1$,
excluding the impossible case `(6, 5)` and the five possible exceptions from Ge–Ling (2004). -/
def IsAdmissibleFourGDDParam (u m : ℕ) : Prop :=
  6 ≤ u ∧ u % 3 = 0 ∧ m % 3 = 2 ∧ 2 ≤ m ∧ m ≤ u - 1 ∧
    (u, m) ≠ (6, 5) ∧ (u, m) ≠ (21, 17) ∧ (u, m) ≠ (33, 23) ∧
    (u, m) ≠ (33, 29) ∧ (u, m) ≠ (39, 35) ∧ (u, m) ≠ (57, 44)

/-- **Ge–Ling Existence Theorem for $4$-GDDs of Type $2^u m^1$**: for every admissible parameter
pair `(u, m)` satisfying `IsAdmissibleFourGDDParam u m` and any finite type `X` of cardinality
`2 * u + m`, there exists a uniform $4$-GDD `(groups, blocks)` on `X` whose group partition has
exponential type $2^u m^1$.

References: G. Ge and A. C. H. Ling, "Group divisible designs with block size four and group type
$g^u m^1$ for small $g$," *Discrete Mathematics* **285** (2004), no. 1–3, 97–120,
DOI: `10.1016/j.disc.2004.04.003`; G. Ge, "Group Divisible Designs," in *Handbook of Combinatorial
Designs*, 2nd ed., C. J. Colbourn and J. H. Dinitz (eds.), Chapman & Hall/CRC, Boca Raton, FL,
2007, pp. 255–260, DOI: `10.1201/9781420010541`. -/
@[eval_problem]
theorem exists_isUniformSetGDD_four_of_isAdmissibleFourGDDParam
    {X : Type*} [Fintype X] {u m : ℕ} (hcard : Fintype.card X = 2 * u + m)
    (hadm : IsAdmissibleFourGDDParam u m) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPowOne u m groups := by
  sorry

end LeanEval.Combinatorics.GeLingFourGDD
