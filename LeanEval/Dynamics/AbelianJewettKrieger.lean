import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.Dynamics.Minimal
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Dynamics.Ergodic.Action.IsomorphicModNull
import EvalTools.Markers

namespace LeanEval.Dynamics.AbelianJewettKrieger

/-!
# Weiss's Abelian Jewett–Krieger Theorem

Every ergodic atomless (`NullSingletonClass`) probability-preserving measurable action of a
countable abelian group `G` on a standard Borel space `(Y, ν)` admits a compact metric Borel
strictly ergodic model `(X, μ)`: a compact metric space `X` equipped with its Borel σ-algebra,
a continuous minimal uniquely ergodic `G`-action, and a full-support (`IsOpenPosMeasure`)
`G`-invariant Borel probability measure `μ` such that `(Y, ν)` and `(X, μ)` are isomorphic
modulo null sets (`TauCeti.IsIsomorphicModNullVAdd`).

## Definitions

* `IsAddGroupUniquelyErgodic G X`: the additive `G`-action on `X` admits a unique `G`-invariant
  probability measure.
* `IsAddGroupStrictlyErgodic G X`: the additive `G`-action on `X` acts by continuous maps
  (`ContinuousConstVAdd G X`), is topologically minimal (`AddAction.IsMinimal G X`), and is
  uniquely ergodic.
* `IsStrictlyErgodicAddGroupModel G ν μ`: `(X, μ)` carries an open-positive `G`-invariant
  probability measure for a strictly ergodic `G`-action and is isomorphic modulo null sets to
  `(Y, ν)` via `TauCeti.IsIsomorphicModNullVAdd G ν μ`.

## References

* B. Weiss, *Strictly ergodic models for dynamical systems*, Bull. Amer. Math. Soc. (N.S.) **13**
  (1985), no. 2, 143–146 (DOI: `10.1090/S0273-0979-1985-15399-6`).
* B. Frej and D. Huczek, *Faces of simplices of invariant measures for actions of amenable groups*,
  Monatsh. Math. **185** (2018), no. 1, 61–80 (DOI: `10.1007/s00605-017-1116-0`).
* G. Elek, *Free minimal actions of countable groups with invariant probability measures*,
  Ergodic Theory Dynam. Systems **41** (2021), no. 5, 1369–1389
  (DOI: `10.1017/etds.2020.11`).
* B. Weiss, *On the Jewett–Krieger theorem for amenable groups*, arXiv:2501.04445 (2025).
-/

open MeasureTheory

/-- An additive action of `G` on a measurable space `X` is **uniquely ergodic** if there exists a
unique `G`-invariant probability measure on `X`. -/
def IsAddGroupUniquelyErgodic (G X : Type*) [VAdd G X] [MeasurableSpace X] : Prop :=
  ∃! μ : Measure X, VAddInvariantMeasure G X μ ∧ IsProbabilityMeasure μ

/-- An additive action of `G` on a topological measurable space `X` is **strictly ergodic** if
each translation `(g +ᵥ ·)` is continuous (`ContinuousConstVAdd G X`), the action is topologically
minimal (`AddAction.IsMinimal G X`), and the action is uniquely ergodic. -/
def IsAddGroupStrictlyErgodic (G X : Type*) [AddMonoid G] [AddAction G X] [TopologicalSpace X]
    [MeasurableSpace X] : Prop :=
  ContinuousConstVAdd G X ∧ AddAction.IsMinimal G X ∧ IsAddGroupUniquelyErgodic G X

/-- A pair `(X, μ)` with a `G`-action is a **strictly ergodic additive-group model** for `(Y, ν)`
if `μ` is a `G`-invariant open-positive probability measure on `X`, the `G`-action on `X` is
strictly ergodic (`IsAddGroupStrictlyErgodic G X`), and `(Y, ν)` and `(X, μ)` are isomorphic
modulo null sets (`TauCeti.IsIsomorphicModNullVAdd G ν μ`). -/
def IsStrictlyErgodicAddGroupModel (G : Type*) {Y X : Type*} [AddMonoid G] [AddAction G Y]
    [AddAction G X] [TopologicalSpace X] [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) (μ : Measure X) : Prop :=
  VAddInvariantMeasure G X μ ∧ IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
    IsAddGroupStrictlyErgodic G X ∧ TauCeti.IsIsomorphicModNullVAdd G ν μ

/-- **Weiss's Abelian Jewett–Krieger Theorem**: every ergodic atomless (`NullSingletonClass`)
probability-preserving measurable action of a countable abelian group `G` on a standard Borel
space `(Y, ν)` admits a compact metric Borel strictly ergodic additive-group model `(X, μ)`. -/
@[eval_problem]
theorem weiss_abelian_jewett_krieger
    (G : Type*) [AddCommGroup G] [Countable G]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    [AddAction G Y] [MeasurableConstVAdd G Y] [ErgodicVAdd G Y ν] :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction G X) (μ : Measure X),
      IsStrictlyErgodicAddGroupModel G ν μ := by
  sorry

end LeanEval.Dynamics.AbelianJewettKrieger
