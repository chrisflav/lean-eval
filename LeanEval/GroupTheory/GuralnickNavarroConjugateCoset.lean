import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Solvable
import EvalTools.Markers

/-!
# Guralnick–Navarro Solvability Theorem for Conjugate Cosets

If $N$ is a normal subgroup of a finite group $G$ and $x \in G$ is an element such that every
element of the coset $x N$ is conjugate in $G$ to $x$ (equivalently, $x N$ is contained in a single
conjugacy class of $G$), then $N$ is solvable.

## References

* R. M. Guralnick and G. Navarro, *Squaring a conjugacy class and cosets of normal subgroups*,
  Proc. Amer. Math. Soc. **144** (2016), no. 5, 1939–1945,
  doi:[10.1090/proc/12874](https://doi.org/10.1090/proc/12874).
-/

namespace LeanEval.GroupTheory.GuralnickNavarroConjugateCoset

/-- **Guralnick–Navarro solvability theorem for conjugate cosets**: if `N` is a normal subgroup of
a finite group `G` and `x : G` is conjugate in `G` to `x * n` for every `n ∈ N` (equivalently, all
elements of the coset `x N` lie in a single conjugacy class of `G`), then `N` is solvable. -/
@[eval_problem]
theorem isSolvable_of_forall_mem_isConj_mul
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x : G)
    (h : ∀ n ∈ N, IsConj x (x * n)) : Group.IsSolvable N := by
  sorry

end LeanEval.GroupTheory.GuralnickNavarroConjugateCoset
