import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Simple
import EvalTools.Markers

namespace LeanEval.GroupTheory.SubquadraticMinimalIndex

/-!
# Subquadratic Minimal Proper Subgroup Index of Finite Nonabelian Simple Groups

Every finite nonabelian simple group $G$ possesses a proper subgroup $H < G$ of index strictly
smaller than $\sqrt{|G|}$, i.e., $[G : H]^2 < |G|$ (equivalently, $|H| > \sqrt{|G|}$).

The noncommutativity hypothesis is sharp: a cyclic group of prime order $p$ is finite and simple,
yet its only proper subgroup is trivial of index $p$, where $p^2 > p$. Simplicity is also
essential: a cyclic group of order $p^2$ satisfies $[G : H]^2 \ge |G|$ for every proper subgroup
$H < G$.

This bound is established via the Classification of Finite Simple Groups by combining minimal
permutation degree bounds across the alternating groups ($[A_n : A_{n-1}] = n$ for $n \ge 5$),
classical groups (Patton 1972; Cooperstein 1978; Kleidman–Liebeck 1990, Theorem 5.2.2),
exceptional groups of Lie type (Guterman 1972; parabolic subgroup indices), and the 26 sporadic
simple groups. Kozma and Lev (1992, Lemma 4) used this bound as the simple-group base case to
prove that every finite group $G$ admits a product/difference basis of cardinality at most
$(4 / \sqrt{3}) \sqrt{|G|}$.

## References

- P. B. Kleidman and M. W. Liebeck, *The Subgroup Structure of the Finite Classical Groups*,
  LMS Lecture Note Series **129**, Cambridge Univ. Press, 1990, Theorem 5.2.2.
- G. Kozma and A. Lev, *Bases and decomposition numbers of finite groups*, Arch. Math. (Basel)
  **58** (1992), no. 5, 417–424, Lemma 4.
- B. N. Cooperstein, *Minimal degree for a permutation representation of a classical group*,
  Israel J. Math. **30** (1978), no. 3, 213–235.
- M. M. Guterman, *A characterization of the groups $F_4(2^n)$*, J. Algebra **20** (1972),
  no. 1, 1–23.
-/

/-- **Subquadratic minimal proper subgroup index for finite nonabelian simple groups.**
Every finite nonabelian simple group `G` contains a proper subgroup `H < ⊤` satisfying
`H.index ^ 2 < Nat.card G` (equivalently, `[G : H] < √|G|`). -/
@[eval_problem]
theorem subquadratic_minimal_proper_index
    (G : Type*) [Group G] [Finite G] [IsSimpleGroup G]
    (hG : ¬ IsMulCommutative G) :
    ∃ H : Subgroup G, H < ⊤ ∧ H.index ^ 2 < Nat.card G := by
  sorry

end LeanEval.GroupTheory.SubquadraticMinimalIndex
