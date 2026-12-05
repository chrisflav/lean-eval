import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.NormalSubgroup.Socle
import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import EvalTools.Markers

/-!
# Liebeck–Saxl Fixed-Point-Ratio Bound for Unitary, Suzuki, and Small Ree `2`-Transitive Actions

In 1991, Martin W. Liebeck and Jan Saxl (*Minimal degrees of primitive permutation groups, with an
application to monodromy groups of covers of Riemann surfaces*, Proc. London Math. Soc. (3) **63**
(1991), no. 2, 266–314, Theorem 1) established upper bounds on fixed-point ratios `fpr(x)` of
nonidentity elements `x` in finite primitive permutation groups of Lie type.

For finite faithful almost simple `2`-transitive permutation groups `(G, Ω)` belonging to the
three rank-`1` twisted Lie-type families:
* `Soc(G) ≃* PSU₃(q) = ²A₂(q)` (`q ≥ 3`) of degree `|Ω| = q³ + 1`,
* `Soc(G) ≃* Sz(q) = ²B₂(q)` (`q = 2^(2m+1)`, `m ≥ 1`) of degree `|Ω| = q² + 1`,
* `Soc(G) ≃* ²G₂(q)` (`q = 3^(2m+1)`, `m ≥ 1`) of degree `|Ω| = q³ + 1`,

every nonidentity element `x ∈ G` satisfies `fpr(x) ≤ 4 / (3 * q)`.

The socle `Subgroup.socle G` and the three Lie-type group carriers `(psuThreeIndex qp hq).Group`,
`(suzukiIndex m hm).Group`, and `(reeG2Index m hm).Group` are taken directly from TauCeti's
canonical socle and CFSG Lie-type definitions.
-/

namespace LeanEval.GroupTheory.LiebeckSaxlUnitarySuzukiReeFpr

/-- A group `G` is *almost simple* if it possesses a normal nonabelian simple subgroup `S` with
trivial centralizer (`Subgroup.centralizer (S : Set G) = ⊥`). Such a subgroup `S` is necessarily
the unique minimal normal subgroup of `G`, and hence coincides with `Subgroup.socle G`. -/
def IsAlmostSimple (G : Type*) [Group G] : Prop :=
  ∃ S : Subgroup G, S.Normal ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧
    Subgroup.centralizer (S : Set G) = ⊥

/-- The fixed-point ratio `fpr(x) = |Fix_Ω(x)| / |Ω|` of an element `x : G` acting on `Ω`. -/
noncomputable def fixedPointRatio (G Ω : Type*) [Group G] [MulAction G Ω] (x : G) : ℝ :=
  (Nat.card (MulAction.fixedBy Ω x) : ℝ) / (Nat.card Ω : ℝ)

/-- Canonical `TauCeti.ValidLieTypeIndex` for `PSU₃(q) = ²A₂(q)` (`q ≥ 3`). -/
def psuThreeIndex (q : TauCeti.PrimePower) (hq : 3 ≤ q.card) : TauCeti.ValidLieTypeIndex :=
  ⟨TauCeti.LieTypeIndex.twistedA 2 q, (TauCeti.LieTypeIndex.valid_iff _).mpr
    ⟨(TauCeti.LieTypeIndex.inStandardRange_iff _).mpr ⟨le_rfl, fun _ ↦ hq⟩,
      fun h ↦ (TauCeti.LieTypeIndex.isDuplicateRepresentative_iff _).mp h⟩⟩

/-- Canonical `TauCeti.ValidLieTypeIndex` for the Suzuki group `Sz(2^(2m+1)) = ²B₂(2^(2m+1))`
(`m ≥ 1`). -/
def suzukiIndex (m : ℕ) (hm : 1 ≤ m) : TauCeti.ValidLieTypeIndex :=
  ⟨TauCeti.LieTypeIndex.suzuki m, (TauCeti.LieTypeIndex.valid_iff _).mpr
    ⟨(TauCeti.LieTypeIndex.inStandardRange_iff _).mpr hm,
      fun h ↦ (TauCeti.LieTypeIndex.isDuplicateRepresentative_iff _).mp h⟩⟩

/-- Canonical `TauCeti.ValidLieTypeIndex` for the small Ree group `²G₂(3^(2m+1))` (`m ≥ 1`). -/
def reeG2Index (m : ℕ) (hm : 1 ≤ m) : TauCeti.ValidLieTypeIndex :=
  ⟨TauCeti.LieTypeIndex.reeG2 m, (TauCeti.LieTypeIndex.valid_iff _).mpr
    ⟨(TauCeti.LieTypeIndex.inStandardRange_iff _).mpr hm,
      fun h ↦ (TauCeti.LieTypeIndex.isDuplicateRepresentative_iff _).mp h⟩⟩

/-- **Liebeck–Saxl fixed-point-ratio bound for unitary, Suzuki, and small Ree `2`-transitive
actions** (M. W. Liebeck and J. Saxl, *Minimal degrees of primitive permutation groups, with an
application to monodromy groups of covers of Riemann surfaces*, Proc. London Math. Soc. (3) **63**
(1991), no. 2, 266–314, Theorem 1): for any finite faithful almost simple `2`-transitive
permutation group `(G, Ω)` whose socle–degree pair is `(PSU₃(q), q³ + 1)` (`q ≥ 3`),
`(Sz(q), q² + 1)` (`q = 2^(2m+1)`, `m ≥ 1`), or `(²G₂(q), q³ + 1)` (`q = 3^(2m+1)`, `m ≥ 1`),
every nonidentity element `x ∈ G` satisfies `fpr(x) ≤ 4 / (3 * q)`. -/
@[eval_problem]
theorem liebeckSaxl_unitary_suzuki_ree_fpr
    {G : Type*} {Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω]
    (has : IsAlmostSimple G)
    (h2 : MulAction.IsMultiplyPretransitive G Ω 2)
    {q : ℕ}
    (hLie :
      (∃ (qp : TauCeti.PrimePower) (hq : 3 ≤ qp.card), q = qp.card ∧
          Nat.card Ω = q ^ 3 + 1 ∧
          Nonempty (Subgroup.socle G ≃* (psuThreeIndex qp hq).Group)) ∨
        (∃ (m : ℕ) (hm : 1 ≤ m), q = 2 ^ (2 * m + 1) ∧ Nat.card Ω = q ^ 2 + 1 ∧
          Nonempty (Subgroup.socle G ≃* (suzukiIndex m hm).Group)) ∨
        (∃ (m : ℕ) (hm : 1 ≤ m), q = 3 ^ (2 * m + 1) ∧ Nat.card Ω = q ^ 3 + 1 ∧
          Nonempty (Subgroup.socle G ≃* (reeG2Index m hm).Group)))
    {x : G} (hx : x ≠ 1) :
    fixedPointRatio G Ω x ≤ 4 / (3 * (q : ℝ)) := by
  sorry

end LeanEval.GroupTheory.LiebeckSaxlUnitarySuzukiReeFpr
