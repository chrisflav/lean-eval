import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.SetTheory.Cardinal.Finite
import EvalTools.Markers

/-!
# Iiyori–Yamaki Theorem (Frobenius's 1895 Conjecture)

In 1895, F. G. Frobenius proved that in any finite group $G$ and for every divisor $n \mid |G|$,
the number of elements $x \in G$ satisfying $x^n = 1$ is divisible by $n$. He conjectured that when
the solution set $S_n(G) = \{x \in G \mid x^n = 1\}$ has cardinality *exactly* $n$, $S_n(G)$ is
the underlying set of a subgroup of $G$ (which is then automatically unique, characteristic, hence
normal, and of order $n$).

This conjecture was proved in full generality by N. Iiyori and H. Yamaki (1991/1993) using the
Classification of Finite Simple Groups. Both hypotheses are sharp: in $S_3$ (of order $6$),
$|S_4(S_3)| = 4$ with $4 \nmid 6$ and $|S_2(S_3)| = 4 \neq 2$ with $2 \mid 6$, and neither set
forms a subgroup.

## References

* F. G. Frobenius, *Verallgemeinerung des Sylow'schen Satzes*, Sitzungsber. Preuß. Akad. Wiss.
  Berlin (1895), 981–993.
* N. Iiyori and H. Yamaki, *On a conjecture of Frobenius*, Bull. Amer. Math. Soc. (N.S.) **25**
  (1991), no. 2, 413–416, doi:[10.1090/S0273-0979-1991-16084-2](https://doi.org/10.1090/S0273-0979-1991-16084-2).
* N. Iiyori and H. Yamaki, *Prime graph components of the simple groups of Lie type over the field
  of even characteristic*, J. Algebra **155** (1993), no. 2, 335–343,
  doi:[10.1006/jabr.1993.1048](https://doi.org/10.1006/jabr.1993.1048).
-/

namespace LeanEval.GroupTheory.IiyoriYamakiFrobenius

/-- **Iiyori–Yamaki theorem (Frobenius's 1895 conjecture).** In any finite group `G`, if
`n ∣ Nat.card G` and `Nat.card {x : G | x ^ n = 1} = n`, then `{x : G | x ^ n = 1}` is the
underlying set of a subgroup of `G`. -/
@[eval_problem]
theorem exists_subgroup_coe_eq_pow_eq_one {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hdvd : n ∣ Nat.card G) (hcard : Nat.card {x : G | x ^ n = 1} = n) :
    ∃ H : Subgroup G, (H : Set G) = {x : G | x ^ n = 1} := by
  sorry

end LeanEval.GroupTheory.IiyoriYamakiFrobenius
