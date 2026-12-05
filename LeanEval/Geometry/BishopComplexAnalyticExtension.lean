import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic
import EvalTools.Markers

/-!
# Bishop's Complex-Analytic Extension Theorem

Let `M` be a Hausdorff complex `C^ω` manifold modeled on a finite-dimensional complex normed space
`E` (via `e : E ≃L[ℂ] Fin n → ℂ`), let `U ⊆ M` be open, let `B ⊆ U` be a complex-analytic subset
of `U`, and let `A ⊆ U \ B` be a pure `k`-dimensional complex-analytic subset of `U \ B`. If
`closure A ∩ B ∩ U` has vanishing `2k`-dimensional Hausdorff measure in charts, then
`closure A ∩ U` is a pure `k`-dimensional complex-analytic subset of `U`.

This module builds directly on Mathlib's `AnalyticOnNhd`, `IsManifold`, and Borel Hausdorff
measure `μH[d]`, together with `TauCeti.IsMAnalyticSubmanifold` from
`TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic`, adding concise local definitions for
complex-analytic sets in normed spaces and complex manifolds, pure-dimensional complex-analytic
subsets via density of the `k`-dimensional regular locus, and intrinsic chart Hausdorff nullity.

## References

* E. Bishop, *Conditions for the analyticity of certain sets*, *Michigan Math. J.* **11** (1964),
  no. 4, 289–304, Lemma 9, DOI: `10.1307/mmj/1028999180`.
* E. M. Chirka, *Complex Analytic Sets*, Mathematics and Its Applications (Soviet Series) **46**,
  Kluwer Academic Publishers, Dordrecht, 1989, §18.3, ISBN `978-0-7923-0234-6`,
  DOI: `10.1007/978-94-009-2366-9`.
-/

namespace LeanEval.Geometry.BishopComplexAnalyticExtension

open MeasureTheory Measure Set Topology
open scoped ContDiff Manifold

/-- A subset `s ⊆ E` of a complex normed space is *complex-analytic at* `x ∈ E` if on some
neighborhood `W ∈ 𝓝 x` it agrees inside `W` with the common zero locus of finitely many
complex-analytic scalar functions `f₁, …, fₘ : E → ℂ` on `W`. -/
def ComplexAnalyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Set E) (x : E) : Prop :=
  ∃ W ∈ 𝓝 x, ∃ (m : ℕ) (f : Fin m → E → ℂ),
    (∀ i, AnalyticOnNhd ℂ (f i) W) ∧ s ∩ W = {y | ∀ i, f i y = 0} ∩ W

/-- A subset `s ⊆ M` of a charted space modeled on `E` is *manifold complex-analytic at* `x ∈ M`
if `(extChartAt 𝓘(ℂ, E) x).symm ⁻¹' s` is complex-analytic at `extChartAt 𝓘(ℂ, E) x x ∈ E`. -/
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

/-- **Bishop's complex-analytic extension theorem** (E. Bishop, *Conditions for the analyticity of
certain sets*, *Michigan Math. J.* **11** (1964), no. 4, 289–304, Lemma 9,
DOI: `10.1307/mmj/1028999180`; see also E. M. Chirka, *Complex Analytic Sets*, Kluwer Academic
Publishers, 1989, §18.3, DOI: `10.1007/978-94-009-2366-9`): on a Hausdorff complex `C^ω` manifold
`M` modeled on `E` with `e : E ≃L[ℂ] Fin n → ℂ`, if `U ⊆ M` is open, `B ⊆ U` is a complex-analytic
subset of `U`, `A ⊆ U \ B` is a pure `k`-dimensional complex-analytic subset of `U \ B`, and
`closure A ∩ B ∩ U` is chart `2k`-Hausdorff null in `M`, then `closure A ∩ U` is a pure
`k`-dimensional complex-analytic subset of `U`. -/
@[eval_problem]
theorem bishop_complex_analytic_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (e : E ≃L[ℂ] Fin n → ℂ)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    {k : ℕ} {U B A : Set M} (hU : IsOpen U) (hB : IsMComplexAnalyticSetIn E B U)
    (hA : IsPureDimComplexAnalyticSetIn e k A (U \ B))
    (hnull : IsChartHausdorffNull E (2 * (k : ℝ)) (closure A ∩ B ∩ U)) :
    IsPureDimComplexAnalyticSetIn e k (closure A ∩ U) U := by
  sorry

end LeanEval.Geometry.BishopComplexAnalyticExtension
