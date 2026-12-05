import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic
import EvalTools.Markers

/-!
# Shiffman's Metric Removability Theorem for Complex-Analytic Sets

On a Hausdorff complex `C^ω` manifold `M` modeled on `E` (with coordinate identification
`e : E ≃L[ℂ] Fin n → ℂ`), if `U ⊆ M` is open, `S ⊆ M` is relatively closed in `U` (i.e. `U \ S`
is open), `k ≥ 1`, `A ⊆ U \ S` is a pure `k`-dimensional complex-analytic subset of `U \ S`, and
`S ∩ U` has vanishing chart `(2k - 1)`-dimensional Hausdorff measure, then `closure A ∩ U` is a
pure `k`-dimensional complex-analytic subset of `U`.

This module uses `TauCeti.IsMAnalyticSubmanifold` from
`TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic` for complex-analytic submanifolds of `M`
and `MeasureTheory.Measure.hausdorffMeasure` (`μH[d]`) from Mathlib for chart Hausdorff nullity.

## References

* B. Shiffman, *On the removal of singularities of analytic sets*, *Michigan Math. J.* **15**
  (1968), no. 1, 111–120, DOI: `10.1307/mmj/1028999912`.
* E. M. Chirka, *Complex Analytic Sets*, Mathematics and Its Applications (Soviet Series) **46**,
  Kluwer Academic Publishers, Dordrecht, 1989, ISBN `978-0-7923-0234-6`,
  DOI: `10.1007/978-94-009-2366-9`.
-/

namespace LeanEval.Geometry.ShiffmanAnalyticSetRemovability

open MeasureTheory Measure Set Topology
open scoped ContDiff Manifold

/-- A subset `s ⊆ E` of a complex normed space is *complex-analytic at* `x ∈ E` if on some
`W ∈ 𝓝 x` it agrees inside `W` with the common zero locus of finitely many scalar functions
`f₁, …, fₘ : E → ℂ` complex-analytic on `W`. -/
def ComplexAnalyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Set E) (x : E) : Prop :=
  ∃ W ∈ 𝓝 x, ∃ (m : ℕ) (f : Fin m → E → ℂ),
    (∀ i, AnalyticOnNhd ℂ (f i) W) ∧ s ∩ W = {y | ∀ i, f i y = 0} ∩ W

/-- A subset `s ⊆ M` of a charted space modeled on `E` is *manifold complex-analytic at* `x ∈ M` if
`(extChartAt 𝓘(ℂ, E) x).symm ⁻¹' s` is complex-analytic at `extChartAt 𝓘(ℂ, E) x x ∈ E`. -/
def MComplexAnalyticAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (s : Set M) (x : M) : Prop :=
  ComplexAnalyticAt ((extChartAt 𝓘(ℂ, E) x).symm ⁻¹' s) (extChartAt 𝓘(ℂ, E) x x)

/-- A subset `s ⊆ M` is a *complex-analytic subset of `U ⊆ M`* if `s ⊆ U` and `s` is manifold
complex-analytic at every point `x ∈ U`. -/
def IsMComplexAnalyticSetIn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (s U : Set M) : Prop :=
  s ⊆ U ∧ ∀ x ∈ U, MComplexAnalyticAt E s x

/-- The *`k`-dimensional regular locus* `Regₖ(s, U)` of `s ⊆ U ⊆ M` consists of the points `x ∈ s`
admitting an open neighborhood `W ⊆ U` in `M` on which `s ∩ W` is a `k`-dimensional
complex-analytic submanifold. -/
def complexAnalyticRegLocus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (e : E ≃L[ℂ] Fin n → ℂ) {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (k : ℕ) (s U : Set M) : Set M :=
  {x ∈ s | ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ TauCeti.IsMAnalyticSubmanifold 𝓘(ℂ, E) e k (s ∩ W)}

/-- A subset `s` is a *pure `k`-dimensional complex-analytic subset of `U ⊆ M`* if `s` is a
complex-analytic subset of `U` and its `k`-dimensional regular locus is dense in `s`. -/
def IsPureDimComplexAnalyticSetIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (e : E ≃L[ℂ] Fin n → ℂ) {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (k : ℕ) (s U : Set M) : Prop :=
  IsMComplexAnalyticSetIn E s U ∧ s ⊆ closure (complexAnalyticRegLocus e k s U)

/-- A subset `s ⊆ M` of a space charted on a normed space `E` is *chart `d`-Hausdorff null* if for
every `x ∈ M`, `(chartAt E x) '' (s ∩ (chartAt E x).source)` has `d`-dimensional Borel Hausdorff
measure zero in `E`. -/
def IsChartHausdorffNull (E : Type*) [NormedAddCommGroup E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (d : ℝ) (s : Set M) : Prop :=
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  ∀ x : M, μH[d] ((chartAt E x) '' (s ∩ (chartAt E x).source)) = 0

/-- **Shiffman's metric removability theorem** (B. Shiffman, *On the removal of singularities of
analytic sets*, *Michigan Math. J.* **15** (1968), no. 1, 111–120, DOI: `10.1307/mmj/1028999912`;
see also E. M. Chirka, *Complex Analytic Sets*, Kluwer Academic Publishers, 1989,
DOI: `10.1007/978-94-009-2366-9`): on a Hausdorff complex `C^ω` manifold `M` modeled on `E` with
`e : E ≃L[ℂ] Fin n → ℂ`, if `U ⊆ M` is open, `S ⊆ M` satisfies that `U \ S` is open, `k ≥ 1`,
`A ⊆ U \ S` is a pure `k`-dimensional complex-analytic subset of `U \ S`, and `S ∩ U` is chart
`(2k - 1)`-Hausdorff null in `M`, then `closure A ∩ U` is a pure `k`-dimensional complex-analytic
subset of `U`. -/
@[eval_problem]
theorem shiffman_isPureDimComplexAnalyticSetIn_closure_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (e : E ≃L[ℂ] Fin n → ℂ)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    {k : ℕ} {U S A : Set M} (hU : IsOpen U) (hUS : IsOpen (U \ S)) (hk : 1 ≤ k)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ S))
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ) - 1) (S ∩ U)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  sorry

end LeanEval.Geometry.ShiffmanAnalyticSetRemovability
