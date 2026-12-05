import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample
import EvalTools.Markers

/-!
# Koshino's Theorem on Uniformly Continuous Functions in $L^p$

Formalization of the Main Theorem of K. Koshino, *"The space consisting of uniformly continuous
functions on a metric measure space with the $L^p$ norm"*, Topology and its Applications **282**
(2020), 107303 (DOI: 10.1016/j.topol.2020.107303), generalizing R. Cauty, *"Les fonctions continues
et les fonctions intégrables au sens de Riemann comme sous-espaces de $\mathcal{L}_1$"*,
Fundamenta Mathematicae **139** (1991), no. 1, 23–36 (DOI: 10.4064/fm-139-1-23-36).

For any separable locally compact Borel-regular metric measure space `(X, d, μ)` whose set of
atoms `{x : X | μ {x} ≠ 0}` is not dense in `X`, and any finite exponent `1 ≤ p < ∞`, the subspace
`unifContLpSet μ p` of `Lp ℝ p μ` consisting of equivalence classes admitting a uniformly
continuous real-valued representative is homeomorphic to `(ℕ → ↥(TauCeti.finiteSupportL2 ℝ))`,
the countable product $(\ell_2^f)^{\mathbb{N}}$ (equivalently homeomorphic to the subspace
$c_0 = \{(x_n) \in (-1, 1)^{\mathbb{N}} \mid \lim_{n \to \infty} x_n = 0\}$ of the pseudo-interior
of the Hilbert cube).
-/

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal

namespace LeanEval.Topology.KoshinoUniformContinuousLp

universe u

/-- A measure `μ` on a pseudometric space `X` with `[OpensMeasurableSpace X]` is a *Borel-regular
metric measure* if every subset `s ⊆ X` admits a Borel-measurable superset `B ⊇ s` of equal measure
and every open ball `Metric.ball x r` (`0 < r`) has strictly positive finite measure. -/
def IsBorelRegularMetricMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) : Prop :=
  (∀ s : Set X, ∃ B : Set X, MeasurableSet[borel X] B ∧ s ⊆ B ∧ μ B = μ s) ∧
  (∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ∞)

/-- The subspace $\mathrm{UC}(X) \subseteq L^p(X, \mu)$ of $L^p$-equivalence classes admitting a
uniformly continuous real-valued representative on `X`. -/
def unifContLpSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : ℝ≥0∞) : Set (Lp ℝ p μ) :=
  {f : Lp ℝ p μ | ∃ g : X → ℝ, UniformContinuous g ∧ (f : X → ℝ) =ᵐ[μ] g}

/-- **Koshino's Theorem on Uniformly Continuous Functions in $L^p$** (Koshino, 2020,
*Topology Appl.* 282, 107303, Main Theorem, generalizing Cauty, 1991, *Fund. Math.* 139, 23–36):
for every separable locally compact Borel-regular metric measure space `(X, d, μ)` whose set of
atoms `{x : X | μ {x} ≠ 0}` is not dense in `X`, and every finite exponent `1 ≤ p < ∞`, the
subspace `unifContLpSet μ p` of `Lp ℝ p μ` classes admitting a uniformly continuous representative
is homeomorphic to `(ℕ → ↥(TauCeti.finiteSupportL2 ℝ))` ($(\ell_2^f)^{\mathbb{N}}$). -/
@[eval_problem]
theorem koshino_unifContLp_homeomorph
    (X : Type u) [MetricSpace X] [SeparableSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    (hμ : IsBorelRegularMetricMeasure μ)
    (hnd : ¬ Dense {x : X | μ {x} ≠ 0})
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Nonempty (↥(unifContLpSet μ p) ≃ₜ (ℕ → ↥(TauCeti.finiteSupportL2 ℝ))) := by
  sorry

end LeanEval.Topology.KoshinoUniformContinuousLp
