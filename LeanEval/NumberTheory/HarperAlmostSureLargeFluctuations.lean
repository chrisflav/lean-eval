import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Probability.Independence.Basic
import TauCeti.RepresentationTheory.Compact.Haar
import EvalTools.Markers

/-!
# Harper's Almost Sure Large Fluctuations of Random Multiplicative Functions

A Steinhaus random multiplicative function $f : \mathbb{N} \to \mathbb{C}$ is completely
multiplicative with $(f(p))_{p \text{ prime}}$ independent and uniformly distributed on the unit
circle $S^1 \subset \mathbb{C}$; a Rademacher random multiplicative function is multiplicative,
vanishes on non-squarefree integers, and has $(f(p))_{p \text{ prime}}$ independent and uniformly
distributed on $\{1, -1\}$.

A classical problem of Halász and Erdős asked whether the partial sums
$M_f(x) = \sum_{1 \le n \le x} f(n)$ almost surely exhibit fluctuations strictly larger than
$\sqrt{x}$. A. J. Harper (*Int. Math. Res. Not. IMRN* **2023**, no. 3, 2095–2138, Theorem 1)
resolved this problem by proving that for either model and for any function $V : \mathbb{R} \to
\mathbb{R}$ with $V(x) \to +\infty$ as $x \to +\infty$, almost surely there exist arbitrarily
large values of $x$ such that
$$
  \left|\sum_{1 \le n \le x} f(n)\right| \ge \frac{\sqrt{x} \, (\log \log x)^{1/4}}{V(x)}.
$$

## References

- A. J. Harper, *Almost sure large fluctuations of random multiplicative functions*,
  Int. Math. Res. Not. IMRN **2023**, no. 3, 2095–2138, DOI: `10.1093/imrn/rnab299`.
-/

namespace LeanEval.NumberTheory.HarperAlmostSureLargeFluctuations

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Predicate asserting that `f : ℕ → Ω → ℂ` is a Steinhaus random multiplicative function under
`μ`: completely multiplicative with `f 0 = 0`, `f 1 = 1`, `‖f p ω‖ = 1` at every prime `p`, and
independent prime values `(f p)_{p prime}` each distributed according to the normalized Haar
measure `TauCeti.haarProb Circle` pushed forward to `ℂ`. -/
def IsSteinhausRandomMult {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ) : Prop :=
  (∀ n, Measurable (f n)) ∧ (∀ ω, f 0 ω = 0) ∧ (∀ ω, f 1 ω = 1) ∧
    (∀ m n ω, f (m * n) ω = f m ω * f n ω) ∧ (∀ p, p.Prime → ∀ ω, ‖f p ω‖ = 1) ∧
    iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.1) μ ∧
    (∀ p : {p : ℕ // p.Prime},
      Measure.map (f p.1) μ = Measure.map ((↑) : Circle → ℂ) (TauCeti.haarProb Circle))

/-- Predicate asserting that `f : ℕ → Ω → ℂ` is a Rademacher random multiplicative function under
`μ`: multiplicative on coprime integers, vanishing on non-squarefree integers, with `f 0 = 0`,
`f 1 = 1`, and independent prime values `(f p)_{p prime}` taking each of `1` and `-1` with
probability `1 / 2`. -/
def IsRademacherRandomMult {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ) : Prop :=
  (∀ n, Measurable (f n)) ∧ (∀ ω, f 0 ω = 0) ∧ (∀ ω, f 1 ω = 1) ∧
    (∀ m n, Nat.Coprime m n → ∀ ω, f (m * n) ω = f m ω * f n ω) ∧
    (∀ n, ¬ Squarefree n → ∀ ω, f n ω = 0) ∧ (∀ p, p.Prime → ∀ ω, f p ω = 1 ∨ f p ω = -1) ∧
    iIndepFun (fun p : {p : ℕ // p.Prime} ↦ f p.1) μ ∧
    (∀ p : {p : ℕ // p.Prime},
      μ {ω | f p.1 ω = 1} = (1 / 2 : ℝ≥0∞) ∧ μ {ω | f p.1 ω = -1} = (1 / 2 : ℝ≥0∞))

/-- Unified predicate asserting that `f` is either a Steinhaus or a Rademacher random
multiplicative function under `μ`. -/
def IsRandomMultiplicative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℂ) : Prop :=
  IsSteinhausRandomMult μ f ∨ IsRademacherRandomMult μ f

/-- Partial sum $M_f(x)(\omega) = \sum_{1 \le n \le \lfloor x \rfloor_+} f(n)(\omega)$. -/
noncomputable def partialSum {Ω : Type*} (f : ℕ → Ω → ℂ) (x : ℝ) (ω : Ω) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ω

/-- **Harper's almost sure large fluctuations theorem** (A. J. Harper, *Int. Math. Res. Not. IMRN*
**2023**, no. 3, 2095–2138, Theorem 1): for any Steinhaus or Rademacher random multiplicative
function `f` under `μ` and any function `V : ℝ → ℝ` tending to `+∞` as `x → +∞`, almost surely
there exist arbitrarily large `x` such that
`Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) / V x ≤ ‖partialSum f x ω‖`. -/
@[eval_problem]
theorem harper_almost_sure_large_fluctuations {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRandomMultiplicative μ f)
    {V : ℝ → ℝ} (hV : Tendsto V atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ X : ℝ, ∃ x ≥ X,
      Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) / V x ≤ ‖partialSum f x ω‖ := by
  sorry

end LeanEval.NumberTheory.HarperAlmostSureLargeFluctuations
