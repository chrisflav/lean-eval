import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import EvalTools.Markers

namespace LeanEval.GroupTheory.GuralnickPrimePowerIndex

open scoped MatrixGroups

/-!
# Guralnick's two-prime-power-index characterization of `PSL(2, 7)`

In 1983, Robert M. Guralnick classified all pairs `(G, H)` where `G` is a finite nonabelian
simple group and `H < G` is a proper subgroup of prime-power index `[G : H] = p ^ a`
(*Subgroups of prime power index in a simple group*, J. Algebra **81** (1983), 304–311,
Theorem 1). Comparing the prime divisors across all five cases of Guralnick's classification
and the exceptional isomorphisms among finite simple groups yields the following sharp
characterization:

> If a finite simple group `G` contains proper subgroups `H` and `K` of prime-power indices
> `[G : H] = p ^ a` and `[G : K] = q ^ b` for distinct primes `p ≠ q`, then
> `G ≃* PSL(2, 7)`.

Note that no finite abelian simple group can satisfy the hypotheses, since a cyclic group of
prime order `r` has only the trivial proper subgroup of index `r`, forcing `p = r = q`.
Conversely, `PSL(2, 7) ≃* PSL(3, 2)` (of order `168`) achieves both primes `2` and `7`,
with maximal subgroups `C₇ ⋊ C₃` of index `8 = 2³` and `S₄` of index `7 = 7¹`.
-/

/-- **Guralnick's two-prime-power-index characterization of `PSL(2, 7)`.**
If a finite simple group `G` possesses proper subgroups `H` and `K` of prime-power indices
`[G : H] = p ^ a` and `[G : K] = q ^ b` for distinct primes `p ≠ q`, then `G` is isomorphic
to `PSL(2, 7)`. -/
@[eval_problem]
theorem guralnick_two_prime_power_index
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (H K : Subgroup G) (hH : H ≠ ⊤) (hK : K ≠ ⊤)
    (hH_idx : H.index = p ^ a) (hK_idx : K.index = q ^ b) :
    Nonempty (G ≃* PSL(2, ZMod 7)) := by
  sorry

end LeanEval.GroupTheory.GuralnickPrimePowerIndex
