import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import EvalTools.Markers

namespace LeanEval.GroupTheory.NilpotentSylowNormalizers

/-!
# Bianchi–Gillio Berta Mauri–Hauck Theorem on Nilpotent Sylow-Normalizers

Let `G` be a finite group. If for every prime divisor `p ∣ |G|` and every Sylow `p`-subgroup
`P ∈ Syl_p(G)`, the Sylow normalizer `N_G(P)` is nilpotent, then `G` itself is nilpotent.

## References

* M. Bianchi, A. Gillio Berta Mauri, and P. Hauck,
  *On finite groups with nilpotent Sylow-normalizers*,
  Arch. Math. (Basel) **47** (1986), no. 3, 193–197, Theorem 2.
  DOI: 10.1007/BF01191993.
-/

/-- **Bianchi–Gillio Berta Mauri–Hauck Nilpotent Sylow-Normalizer Theorem.**
A finite group `G` whose Sylow `p`-normalizers `N_G(P)` are nilpotent for every prime divisor
`p ∣ |G|` and every Sylow `p`-subgroup `P : Sylow p G` is nilpotent. -/
@[eval_problem]
theorem isNilpotent_of_forall_prime_dvd_sylow_normalizer_isNilpotent
    {G : Type*} [Group G] [Finite G]
    (h : ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
      ∀ P : Sylow p G, Group.IsNilpotent (Subgroup.normalizer (P : Set G))) :
    Group.IsNilpotent G := by
  sorry

end LeanEval.GroupTheory.NilpotentSylowNormalizers
