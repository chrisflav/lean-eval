import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import EvalTools.Markers

/-!
# Allen–Böttcher–Griffiths–Kohayakawa–Morris Chromatic-Threshold Spectrum Theorem

For a simple graph `H`, the *chromatic threshold* `δ_χ(H)` is the infimum of all nonnegative real
numbers `α` for which there exists a constant `C : ℕ` such that every finite `H`-free simple graph
`G` on `n` vertices with minimum degree `δ(G) ≥ α * n` is `C`-colorable.

Allen, Böttcher, Griffiths, Kohayakawa, and Morris (*Advances in Mathematics* 235 (2013), 261–295)
determined `δ_χ(H)` for every graph `H`, resolving a question of Erdős and Simonovits (1973) and
confirming a conjecture of Łuczak and Thomassé (2010). In particular, for every integer `r ≥ 3`,
the set of chromatic thresholds attained by finite `r`-chromatic graphs is precisely the
three-element set `{(r - 3) / (r - 2), (2 * r - 5) / (2 * r - 3), (r - 2) / (r - 1)}`.
-/

namespace LeanEval.Combinatorics.ChromaticThresholdSpectrum

/-- A real parameter `α` is *chromatically admissible* for a simple graph `H` if there exists
`C : ℕ` such that every finite `H`-free simple graph `G` on `Fin n` with minimum degree at least
`α * n` is `C`-colorable. -/
def IsChromaticAdmissible {W : Type*} (H : SimpleGraph W) (α : ℝ) : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C

/-- The *chromatic threshold* `δ_χ(H)` of a simple graph `H`: the infimum of all nonnegative real
numbers `α` that are chromatically admissible for `H`. -/
noncomputable def chromaticThreshold {W : Type*} (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsChromaticAdmissible H α}

/-- The `r`-chromatic slice of the chromatic-threshold spectrum: the set of chromatic thresholds
attained by finite simple graphs `H` with chromatic number `r`. -/
def chromaticThresholdSpectrum (r : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    H.chromaticNumber = r ∧ chromaticThreshold H = x}

/-- **Allen–Böttcher–Griffiths–Kohayakawa–Morris Chromatic-Threshold Spectrum Theorem**
(P. Allen, J. Böttcher, S. Griffiths, Y. Kohayakawa, and R. Morris, *Adv. Math.* 235 (2013),
261–295): for every integer `r ≥ 3`, the set of chromatic thresholds of finite `r`-chromatic simple
graphs is `{(r - 3) / (r - 2), (2 * r - 5) / (2 * r - 3), (r - 2) / (r - 1)}`. -/
@[eval_problem]
theorem abgkm_chromatic_threshold_spectrum {r : ℕ} (hr : 3 ≤ r) :
    chromaticThresholdSpectrum r =
      {((r : ℝ) - 3) / ((r : ℝ) - 2), (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3),
        ((r : ℝ) - 2) / ((r : ℝ) - 1)} := by
  sorry

end LeanEval.Combinatorics.ChromaticThresholdSpectrum
