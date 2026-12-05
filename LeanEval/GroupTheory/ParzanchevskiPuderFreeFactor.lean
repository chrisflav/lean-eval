import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.SetTheory.Cardinal.Finite
import EvalTools.Markers

/-!
# Parzanchevski–Puder Free-Factor Characterization via Uniform Subgroup Measures

Let `F` be a finitely generated free group and `H ≤ F` a finitely generated subgroup.
For every finite group `K`, pulling back a homomorphism `f : F →* K` along the inclusion
`H ↪ F` defines a restriction map `(F →* K) → (H →* K)`. When `H` is a free factor of `F`
(i.e. `F ≅ H ∗ R` for some complementary subgroup `R ≤ F`), every fiber of this restriction
map is in bijection with `R →* K`, so all fibers have the same cardinality; equivalently, the
pushforward of the uniform probability measure on `F →* K` is uniform on `H →* K`.

Puder and Parzanchevski (*Measure preserving words are primitive*, J. Amer. Math. Soc. **28**
(2015), no. 1, 63–97) proved the converse: if `H ≤ F` is a finitely generated subgroup of a
finitely generated free group `F` such that the restriction map `(F →* K) → (H →* K)` has
fibers of constant cardinality for every finite group `K`, then `H` is a free factor of `F`.
In particular, taking `H = ⟨w⟩` for a single word `w ∈ F` recovers their solution to the
conjecture that every measure-preserving word in a finitely generated free group is primitive.

## References

* D. Puder and O. Parzanchevski, *Measure preserving words are primitive*,
  J. Amer. Math. Soc. **28** (2015), no. 1, 63–97,
  doi:[10.1090/S0894-0347-2014-00796-7](https://doi.org/10.1090/S0894-0347-2014-00796-7).
-/

namespace LeanEval.GroupTheory.ParzanchevskiPuderFreeFactor

universe u

/-- A subgroup `H ≤ G` is a **free factor** of `G` if there exists a complementary subgroup
`K ≤ G` such that the canonical homomorphism `H ∗ K →* G` induced by the subgroup inclusions
is bijective. -/
def IsFreeFactor (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  ∃ K : Subgroup G, Function.Bijective (Monoid.Coprod.lift H.subtype K.subtype)

/-- A subgroup `H ≤ G` has **uniform subgroup measure** if for every finite group `K`, the
restriction map `(G →* K) → (H →* K)` has fibers of constant cardinality. -/
def HasUniformSubgroupMeasure {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ (K : Type) [Group K] [Finite K] (h₁ h₂ : H →* K),
    Nat.card { f : G →* K // f.comp H.subtype = h₁ } =
      Nat.card { f : G →* K // f.comp H.subtype = h₂ }

/-- **Parzanchevski–Puder free-factor characterization**: if `H` is a finitely generated subgroup
of a finitely generated free group `F` such that the restriction map `(F →* K) → (H →* K)` has
fibers of constant cardinality for every finite group `K`, then `H` is a free factor of `F`. -/
@[eval_problem]
theorem parzanchevskiPuder_isFreeFactor_of_uniform_measure
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {H : Subgroup F} (hH : H.FG) (hunif : HasUniformSubgroupMeasure H) :
    IsFreeFactor F H := by
  sorry

end LeanEval.GroupTheory.ParzanchevskiPuderFreeFactor
