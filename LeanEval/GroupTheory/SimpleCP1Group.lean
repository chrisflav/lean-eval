import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Simple
import EvalTools.Markers

/-!
# Classification of Simple Non-Solvable $\mathrm{CP}_1$-Groups

A finite group $G$ is called a *$\mathrm{CP}_1$-group* (also known as an *EPO-group*) if every
non-identity element of $G$ has prime order. Combining the odd-order theorem (Feit–Hall–Thompson
1960 for $\mathrm{CN}$-groups; Feit–Thompson 1963 in general) with Suzuki's classification of
finite non-abelian simple $\mathrm{CIT}$-groups (1962), the alternating group $A_5$ is the unique
finite simple non-solvable $\mathrm{CP}_1$-group up to isomorphism.

Deaconescu (1989) and Cheng, Deaconescu, Lang, and Shi (1993) combined this simple-group pillar
with elementary extension reductions to classify all finite $\mathrm{CP}_1$-groups, showing in
particular that every finite non-solvable $\mathrm{CP}_1$-group is isomorphic to $A_5$.

## References

* W. Feit, M. Hall, Jr., and J. G. Thompson, *Finite groups in which the centralizer of any
  non-identity element is nilpotent*, Math. Z. **74** (1960), 1–17,
  doi:[10.1007/BF01180468](https://doi.org/10.1007/BF01180468).
* M. Suzuki, *On a class of doubly transitive groups*, Ann. of Math. **75** (1962), no. 1,
  105–145, doi:[10.2307/1970423](https://doi.org/10.2307/1970423).
* W. Feit and J. G. Thompson, *Solvability of groups of odd order*, Pacific J. Math. **13**
  (1963), no. 3, 775–1029, doi:[10.2140/pjm.1963.13.775](https://doi.org/10.2140/pjm.1963.13.775).
* M. Deaconescu, *Classification of finite groups with all elements of prime order*, Proc. Amer.
  Math. Soc. **106** (1989), no. 3, 625–629,
  doi:[10.1090/S0002-9939-1989-0969518-2](https://doi.org/10.1090/S0002-9939-1989-0969518-2).
* K. N. Cheng, M. Deaconescu, M.-L. Lang, and W. J. Shi, *Corrigendum and addendum to
  "Classification of finite groups with all elements of prime order"*, Proc. Amer. Math. Soc.
  **117** (1993), no. 4, 1205–1207,
  doi:[10.1090/S0002-9939-1993-1116270-7](https://doi.org/10.1090/S0002-9939-1993-1116270-7).
-/

namespace LeanEval.GroupTheory.SimpleCP1Group

/-- **Classification of Simple Non-Solvable $\mathrm{CP}_1$-Groups** (Suzuki 1962;
Feit–Thompson 1963; Deaconescu 1989; Cheng–Deaconescu–Lang–Shi 1993): every finite simple
non-solvable group `G` in which every non-identity element has prime order is isomorphic to the
alternating group `A₅`. -/
@[eval_problem]
theorem nonempty_mulEquiv_alternatingGroup_fin_five_of_prime_orderOf
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hprime : ∀ x : G, x ≠ 1 → (orderOf x).Prime)
    (hns : ¬ Group.IsSolvable G) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  sorry

end LeanEval.GroupTheory.SimpleCP1Group
