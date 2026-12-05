import Mathlib
import EvalTools.Markers

namespace LeanEval.Dynamics.KMRRProgressiveCubeMeasure

/-!
# Kra–Moreira–Richter–Robertson Progressive Cube Measure Theorem

Let $A \subseteq \mathbb{N}_{\ge 1}$ have positive upper Banach density
$$d_{\mathbb{N}}^*(A) = \inf_{n \ge 1} \frac{\max_{m \in \mathbb{N}} |A \cap [m, m + n)|}{n} > 0$$
and let $k \ge 1$. Then there exist a compact metrizable topological dynamical system $(Y, T)$
with an ergodic $T$-invariant Borel probability measure $\mu$, a point $a \in Y$ that is generic
for $\mu$ along a Følner sequence $\Phi$ in $\mathbb{N}_{\ge 1}$, an open return set
$E \subseteq Y$ representing $A = \{n \in \mathbb{N} \mid 1 \le n \text{ and } T^n a \in E\}$,
a Følner-progressive Borel probability measure $\sigma$ on $Y^{k+1}$ at $a$ along $\Phi$, and a
shift $t \in \mathbb{N}$ such that
$$\sigma\bigl(\{x \in Y^{k+1} \mid \forall j \in \{0, \dots, k-1\},\ T^t(x_{j+1}) \in E\}\bigr) > 0.$$

Reference: B. Kra, J. Moreira, F. K. Richter, and D. Robertson,
*The density finite sums theorem*, *Invent. Math.* **243** (2026), no. 1, 1–31,
Theorems 4.8, 4.9, 6.1, and 6.2 (DOI: 10.1007/s00222-025-01371-8).
-/

open MeasureTheory
open scoped ENNReal

/-- The number of elements of `S ⊆ ℕ` in the half-open interval `[m, m + n)`. -/
noncomputable def natIntervalCount (S : Set ℕ) (m n : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico m (m + n)).filter (· ∈ S)).card

/-- The maximal number of elements of `S ⊆ ℕ` in any half-open interval of length `n`:
`sup_{m ∈ ℕ} |S ∩ [m, m + n)|`. -/
noncomputable def maxNatIntervalCount (S : Set ℕ) (n : ℕ) : ℕ :=
  sSup (Set.range fun m : ℕ ↦ natIntervalCount S m n)

/-- The upper Banach density of `S ⊆ ℕ`:
`d^*(S) = inf_{n ≥ 1} (max_{m ∈ ℕ} |S ∩ [m, m + n)|) / n`. By Fekete's subadditivity lemma this
coincides with `lim_{n → ∞} (max_{m ∈ ℕ} |S ∩ [m, m + n)|) / n`. -/
noncomputable def upperBanachDensityNat (S : Set ℕ) : ℝ :=
  sInf ((fun n : ℕ ↦ (maxNatIntervalCount S n : ℝ) / (n : ℝ)) '' Set.Ici 1)

/-- A sequence `Φ : ℕ → Finset ℕ` is a Følner sequence in `ℕ_{≥ 1}` if every window `Φ N` is
nonempty, consists of positive integers, and satisfies `|((Φ N + 1) ∩ Φ N)| / |Φ N| → 1`. -/
def IsNatFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧ (∀ N : ℕ, ∀ n ∈ Φ N, 1 ≤ n) ∧
    Filter.Tendsto (fun N : ℕ ↦ (((Φ N).image (· + 1) ∩ Φ N).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 1)

/-- A point `a : Y` is generic for `μ` along `Φ` under `T` if the empirical Følner averages of
every continuous observable `f : C(Y, ℝ)` along the orbit of `a` converge to `∫ y, f y ∂μ`. -/
def IsNatFolnerGeneric {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (T : Y → Y) (μ : Measure Y) (Φ : ℕ → Finset ℕ) (a : Y) : Prop :=
  ∀ f : C(Y, ℝ), Filter.Tendsto (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, f (T^[n] a))
    Filter.atTop (nhds (∫ y, f y ∂μ))

/-- A Borel probability measure `σ` on `Fin (k + 1) → Y` is *Følner-progressive* at basepoint
`a : Y` along `Φ` under `T` (Kra, Moreira, Richter, and Robertson 2026, *Invent. Math.* 243,
1–31, Definition 4.5 and Theorems 6.1–6.2) if its initial coordinate is concentrated at `a` and,
for every nonnegative `G : C(Fin k → Y, ℝ)` with positive `σ`-integral on the last `k`
coordinates, the Følner lower correlation average between `(x₁, ..., xₖ)` and
`(Tⁿ x₀, ..., Tⁿ x_{k-1})` is strictly positive. -/
def IsFolnerProgressiveMeasure {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {k : ℕ} (T : Y → Y) (Φ : ℕ → Finset ℕ) (a : Y) (σ : Measure (Fin (k + 1) → Y)) : Prop :=
  IsProbabilityMeasure σ ∧ σ {x : Fin (k + 1) → Y | x 0 = a} = 1 ∧
    ∀ G : C(Fin k → Y, ℝ), (∀ z, 0 ≤ G z) → 0 < ∫ x, G (fun j : Fin k ↦ x j.succ) ∂σ →
      0 < Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
        ∫ x, G (fun j : Fin k ↦ x j.succ) * G (fun j : Fin k ↦ T^[n] (x j.castSucc)) ∂σ)
        Filter.atTop

/-- **Kra–Moreira–Richter–Robertson Progressive Cube Measure Theorem** (Kra, Moreira, Richter,
and Robertson 2026, *Invent. Math.* 243, no. 1, 1–31, Theorems 4.8, 4.9, 6.1, and 6.2): for
every subset `A ⊆ {n : ℕ | 1 ≤ n}` of positive upper Banach density and every integer `k ≥ 1`,
there exist a compact metrizable topological system `(Y, T)` with an ergodic invariant Borel
probability measure `μ`, a generic point `a ∈ Y` along a Følner sequence `Φ` in `ℕ_{≥ 1}`, an
open return set `E ⊆ Y` representing `A`, a Følner-progressive Borel probability measure `σ` on
`Y^{k+1}`, and a shift `t : ℕ` giving positive `σ`-mass to `Y × (T^{-t} E)^k`. -/
@[eval_problem]
theorem kmrr_exists_folner_progressive_system {A : Set ℕ} (hA1 : ∀ n ∈ A, 1 ≤ n)
    (hAdens : 0 < upperBanachDensityNat A) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (T : Y ≃ₜ Y) (μ : Measure Y) (_ : IsProbabilityMeasure μ)
      (a : Y) (E : TopologicalSpace.Opens Y) (Φ : ℕ → Finset ℕ)
      (σ : Measure (Fin (k + 1) → Y)) (t : ℕ),
      IsNatFolnerSeq Φ ∧ Ergodic T μ ∧ IsNatFolnerGeneric T μ Φ a ∧
        IsFolnerProgressiveMeasure T Φ a σ ∧
        A = {n : ℕ | 1 ≤ n ∧ T^[n] a ∈ (E : Set Y)} ∧
        0 < σ {x : Fin (k + 1) → Y | ∀ j : Fin k, T^[t] (x j.succ) ∈ (E : Set Y)} := by
  sorry

end LeanEval.Dynamics.KMRRProgressiveCubeMeasure
