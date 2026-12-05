import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.MetricSpace.Holder
import EvalTools.Markers

/-!
# Navas's Theorem on Subexponential Growth and $C^{1+\alpha}$ Interval Diffeomorphisms

Every finitely generated group of subexponential growth acting faithfully on a nondegenerate
compact interval `[a, b]` (`a < b`) by orientation-preserving $C^{1+\alpha}$ diffeomorphisms
(`α > 0`) is virtually nilpotent.

In particular, combined with Gromov's theorem on groups of polynomial growth, no finitely generated
group of intermediate growth can act faithfully on a compact interval by orientation-preserving
$C^{1+\alpha}$ diffeomorphisms for any `α > 0`. This regularity threshold is sharp: in the same
paper, Navas proves that the Grigorchuk–Maki group of intermediate growth admits a faithful action
on `[0, 1]` by orientation-preserving $C^1$ diffeomorphisms.

The statement requires zero custom helper definitions beyond canonical Mathlib APIs:
- `Group.FG` (`Mathlib.GroupTheory.Finiteness`) for finite generation;
- `Group.IsVirtuallyNilpotent` (`Mathlib.GroupTheory.Nilpotent`) for virtual nilpotency;
- pointwise powers of `(S : Set G) ∪ (S : Set G)⁻¹ ∪ {1}` with `Set.ncard` for closed balls in the
  word metric and subexponential growth `|B_S(n)|^(1/n) → 1`;
- `Equiv.Perm ℝ`, `Set.BijOn`, `ContDiffOn ℝ 1`, `derivWithin`, and `HolderOnWith` for a faithful
  action on `[a, b]` by orientation-preserving $C^{1+\alpha}$ diffeomorphisms.

## References

* A. Navas, *Growth of groups and diffeomorphisms of the interval*, *Geom. Funct. Anal.* **18**
  (2008), no. 3, 988–1028, `doi:10.1007/s00039-008-0667-6`.
* A. Navas, *Groups of Circle Diffeomorphisms*, Chicago Lectures in Mathematics, University of
  Chicago Press (2011), Chapter 4, `ISBN:978-0-226-56951-2`.
-/

namespace LeanEval.Dynamics.NavasSubexponentialIntervalDiffeo

open Filter Set Topology
open scoped NNReal Pointwise

/-- **Navas's Theorem on $C^{1+\alpha}$ interval diffeomorphisms of subexponential growth**
(A. Navas, *Growth of groups and diffeomorphisms of the interval*, *Geom. Funct. Anal.* **18**
(2008), no. 3, 988–1028): any finitely generated group of subexponential growth acting faithfully
on a nondegenerate compact interval `[a, b]` (`a < b`) by orientation-preserving $C^{1+\alpha}$
diffeomorphisms (`α > 0`) is virtually nilpotent. -/
@[eval_problem]
theorem isVirtuallyNilpotent_of_subexponentialGrowth_c1Alpha
    {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
      Tendsto
        (fun n : ℕ ↦ ((((S : Set G) ∪ (S : Set G)⁻¹ ∪ {1}) ^ n).ncard : ℝ) ^ (1 / (n : ℝ)))
        atTop (𝓝 1))
    {a b : ℝ} (hab : a < b) {α : ℝ≥0} (hα : 0 < α)
    (ρ : G →* Equiv.Perm ℝ)
    (hfaith : ∀ g : G, (∀ x ∈ Icc a b, ρ g x = x) → g = 1)
    (hbij : ∀ g : G, BijOn (ρ g) (Icc a b) (Icc a b))
    (hc1 : ∀ g : G, ContDiffOn ℝ 1 (ρ g) (Icc a b))
    (hpos : ∀ g : G, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x)
    (hhold : ∀ g : G, ∃ C : ℝ≥0,
      HolderOnWith C α (derivWithin (ρ g) (Icc a b)) (Icc a b)) :
    Group.IsVirtuallyNilpotent G := by
  sorry

end LeanEval.Dynamics.NavasSubexponentialIntervalDiffeo
