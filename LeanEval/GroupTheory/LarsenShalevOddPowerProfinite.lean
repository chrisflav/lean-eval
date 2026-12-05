import Mathlib.Algebra.Ring.Parity
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Topology.Algebra.Group.Profinite.ProC
import EvalTools.Markers

namespace LeanEval.GroupTheory.LarsenShalevOddPowerProfinite

universe u

/-!
# Larsen–Shalev odd-power profinite word-measure theorem

In *Words, Hausdorff dimension and randomly free groups* (Math. Ann. **371** (2018),
no. 3–4, 1409–1427, Theorem 1.10), Michael Larsen and Aner Shalev proved a probabilistic
profinite analogue of the Feit–Thompson odd-order theorem:

* **(Theorem 1.10(i))** For every odd integer `n` and every `ε > 0`, there exists a constant
  `M = M(n, ε)` such that every finite group `Q` with at least `ε |Q|` solutions to
  `x ^ n = g` (for some `g ∈ Q`) satisfies `|Q / Rad(Q)| ≤ M`, where `Rad(Q)` is the
  solvable radical of `Q`.
* **(Theorem 1.10(ii))** If `G` is a profinite group in which the set of elements of finite
  odd order has positive normalized Haar measure, then `G` has a pro-solvable open normal
  subgroup (equivalently, `G` is virtually pro-solvable).

Because the set of elements of finite odd order is the countable union
`⋃ (n : ℕ) (_ : Odd n), {x : G | x ^ n = 1}`, countable subadditivity implies that it has
positive Haar measure if and only if `{x : G | x ^ n = 1}` has positive Haar measure for
some odd `n : ℕ`. This file formalizes the equivalent fixed odd-exponent statement: if `G`
is a profinite group and `n` is odd with `0 < TauCeti.haarProb G {x : G | x ^ n = 1}`, then
`G` is virtually pro-solvable.

Both hypotheses are sharp: on the profinite group `G = ℕ → A₅` (which is not virtually
pro-solvable), the even exponent `n = 60` gives `x ^ 60 = 1` everywhere (Haar measure `1`),
while every odd exponent `n` yields Haar measure `0`.
-/

/-- A topological group `G` is **virtually pro-solvable** if it contains an open subgroup
which is pro-solvable (every quotient by an open normal subgroup is finite and solvable).
For a profinite group, passing to the normal core shows this is equivalent to containing an
open normal pro-solvable subgroup. -/
def IsVirtuallyProSolvable (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ U : OpenSubgroup G,
    TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{u} U.toSubgroup

/-- **Larsen–Shalev odd-power profinite word-measure theorem.** If `G` is a profinite group
and `n` is an odd natural number such that the power-solution locus `{x : G | x ^ n = 1}`
has positive normalized Haar measure, then `G` is virtually pro-solvable. -/
@[eval_problem]
theorem larsen_shalev_odd_power_profinite
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {n : ℕ} (hn : Odd n) (hpos : 0 < TauCeti.haarProb G {x : G | x ^ n = 1}) :
    IsVirtuallyProSolvable G := by
  sorry

end LeanEval.GroupTheory.LarsenShalevOddPowerProfinite
