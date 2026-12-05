import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Distributions.Poisson.Basic
import EvalTools.Markers

namespace LeanEval.Probability.AggarwalBorodinWheelerTPNGFluctuationTightness

/-!
# KPZ Fluctuation Tightness for Deformed $t$-PNG

In the continuous-space deformed polynuclear growth ($t$-PNG) model in droplet geometry on the unit
square $[0, 1]^2$ with deformation parameter $t \in [0, 1)$ and Poisson nucleation intensity
$\lambda \ge 0$, nucleations arrive as a Poisson point process of intensity $\lambda$ on $[0, 1]^2$.
Ordered chronologically by their vertical arrival times, a configuration consists of the nucleation
count $m \in \mathbb{N}$, i.i.d. uniform horizontal coordinates $u : \operatorname{Fin} m \to [0, 1]$,
and i.i.d. zero-based geometric crossing counts $k : \operatorname{Fin} m \to \mathbb{N}$ with
$\mathbb{P}(k_i = j) = (1 - t) t^j$.

Each nucleation $(x, c)$ spawns a newly active vertical line at $x$ and a horizontal ray moving to
the right, which crosses the first $c$ active lines strictly to the right of $x$ and annihilates
the $(c + 1)$-st such line (if one exists; otherwise it crosses all of them without annihilation).
The droplet height $N_t(\lambda)$ at $(1, 1)$ is the number of active lines remaining after all $m$
events.

A. Aggarwal, A. Borodin, and M. Wheeler (*Deformed Polynuclear Growth in $(1+1)$ Dimensions*,
*Int. Math. Res. Not. IMRN* **2023**, no. 7, 5728–5780, Theorem 1.2) proved that for every fixed
$t \in [0, 1)$, the rescaled droplet height
$$\frac{N_t(\lambda) - 2\sqrt{\lambda}/\sqrt{1 - t}}{(1 - t)^{-1/6} \lambda^{1/6}}$$
converges in distribution as $\lambda \to \infty$ to the GUE Tracy–Widom distribution $F_2$.
In particular, these rescaled KPZ fluctuations are tight as $\lambda \to \infty$.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A continuous-space $t$-PNG configuration on $[0, 1]^2$: a nucleation count `m : ℕ` together
with chronologically ordered horizontal nucleation coordinates `u : Fin m → ℝ` and zero-based
geometric crossing counts `k : Fin m → ℕ`. -/
abbrev TPNGConfig : Type :=
  Σ m : ℕ, (Fin m → ℝ) × (Fin m → ℕ)

/-- The active lines strictly to the right of a nucleation position `x`. -/
noncomputable def tpngRightLines (S : Finset ℝ) (x : ℝ) : Finset ℝ :=
  S.filter fun w ↦ x < w

/-- The active line with which a nucleation at `(x, c)` forms a corner (annihilating it), if at
least `c + 1` active lines lie strictly to the right of `x`, and `none` otherwise. -/
noncomputable def tpngStepCorner (S : Finset ℝ) (x : ℝ) (c : ℕ) : Option ℝ :=
  if h : c < (tpngRightLines S x).card then
    some ((tpngRightLines S x).orderEmbOfFin rfl ⟨c, h⟩)
  else
    none

/-- One step of the deformed $t$-PNG active-line evolution upon processing a nucleation at
horizontal coordinate `x` with crossing count `c`. -/
noncomputable def tpngStep (S : Finset ℝ) (x : ℝ) (c : ℕ) : Finset ℝ :=
  match tpngStepCorner S x c with
  | some w => insert x (S.erase w)
  | none => insert x S

/-- The set of active lines after processing the first `r` nucleation events of `(u, k)`. -/
noncomputable def tpngActiveLines {m : ℕ} (u : Fin m → ℝ) (k : Fin m → ℕ) : ℕ → Finset ℝ
  | 0 => ∅
  | r + 1 =>
    if hr : r < m then
      tpngStep (tpngActiveLines u k r) (u ⟨r, hr⟩) (k ⟨r, hr⟩)
    else
      tpngActiveLines u k r

/-- The $t$-PNG droplet height of a configuration at $(1, 1)$, equal to the number of active lines
remaining after all nucleation events have been processed. -/
noncomputable def tpngHeight (cfg : TPNGConfig) : ℕ :=
  (tpngActiveLines cfg.2.1 cfg.2.2 cfg.1).card

/-- The law of the continuous-space deformed $t$-PNG configuration on $[0, 1]^2$ with Poisson
nucleation intensity `lam : ℝ≥0` and crossing probability `t : unitInterval` (for `t < 1`): the
nucleation count `m` has law `poissonMeasure lam`, horizontal coordinates are i.i.d. uniform on
`[0, 1]`, and crossing counts are i.i.d. zero-based geometric with annihilation probability `1 - t`
(i.e. `geometricMeasure (unitInterval.symm t)`). -/
noncomputable def tpngMeasure (lam : ℝ≥0) (t : unitInterval) : Measure TPNGConfig :=
  Measure.sum fun m : ℕ ↦
    poissonMeasure lam {m} •
      Measure.map (Sigma.mk m)
        ((Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (Measure.pi fun _ : Fin m ↦ geometricMeasure (unitInterval.symm t)))

/-- **Aggarwal–Borodin–Wheeler (2023) KPZ fluctuation tightness for deformed $t$-PNG**:
for every deformation parameter `t ∈ [0, 1)` and `δ > 0`, there exists `R > 0` such that for all
sufficiently large Poisson intensities `lam`, the rescaled $t$-PNG droplet height fluctuation
`(N_t(lam) - 2 √lam / √(1 - t)) / ((1 - t) ^ (-1/6) * lam ^ (1/6))` lies in `[-R, R]` with
probability at least `1 - δ`. This is a direct consequence of weak convergence to the GUE
Tracy–Widom distribution $F_2$ proved in A. Aggarwal, A. Borodin, and M. Wheeler,
*Deformed Polynuclear Growth in $(1+1)$ Dimensions*, *Int. Math. Res. Not. IMRN* **2023**,
no. 7, 5728–5780, Theorem 1.2. -/
@[eval_problem]
theorem aggarwal_borodin_wheeler_tpng_fluctuation_tightness
    (t : unitInterval) (ht : (t : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ lam : ℝ≥0 in Filter.atTop,
      1 - δ ≤ (tpngMeasure lam t).real
        {cfg : TPNGConfig |
          |((tpngHeight cfg : ℝ) - 2 * Real.sqrt (lam : ℝ) / Real.sqrt (1 - (t : ℝ))) /
            ((1 - (t : ℝ)) ^ (-(1 : ℝ) / 6) * (lam : ℝ) ^ ((1 : ℝ) / 6))| ≤ R} := by
  sorry

end LeanEval.Probability.AggarwalBorodinWheelerTPNGFluctuationTightness
