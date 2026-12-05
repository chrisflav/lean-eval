import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
import EvalTools.Markers

namespace LeanEval.Probability.JainSahSawhneySmallestSingularValue

/-!
# Jain–Sah–Sawhney smallest singular value tail bound for discrete random matrices

V. Jain, A. Sah, and M. Sawhney (*Geom. Funct. Anal.* **31** (2021), no. 5, 1160–1218,
Theorem 1.4) established a sharp lower-tail estimate for the smallest singular value
$\sigma_{\min}(M)$ of an $n \times n$ random matrix $M$ with independent and identically
distributed entries drawn from a non-constant finitely supported Borel probability measure $\mu$
on $\mathbb{R}$: there exists $C > 0$ depending only on $\mu$ such that for every $\varepsilon > 0$
and all sufficiently large $n$, every $t \ge 0$ satisfies

$$\mathbb{P}\!\left(\sigma_{\min}(M) \le \frac{t}{\sqrt{n}}\right) \le
  C t + (1 + \varepsilon)^n |\mu|_\infty^n,$$

where $|\mu|_\infty = \sup_{a \in \mathbb{R}} \mu(\{a\}) < 1$ is the maximum point mass of $\mu$.
Setting $t = 0$ yields the sharp exponential singularity bound
$\mathbb{P}(\det M = 0) \le (1 + \varepsilon)^n |\mu|_\infty^n$, generalizing Tikhomirov's
theorem for Bernoulli matrices to arbitrary finitely supported real laws.
-/

open MeasureTheory ProbabilityTheory

/-- The maximum point mass `|μ|_∞ = sup_{a ∈ ℝ} μ({a})` of a measure `μ` on `ℝ`, valued in `ℝ`. -/
noncomputable def maxPointMass (μ : Measure ℝ) : ℝ :=
  ⨆ a : ℝ, μ.real {a}

universe u

/-- **Jain–Sah–Sawhney smallest singular value tail bound for discrete random matrices**
(V. Jain, A. Sah, and M. Sawhney, *Geom. Funct. Anal.* **31** (2021), no. 5, 1160–1218,
Theorem 1.4). Let `μ` be a Borel probability measure on `ℝ` supported on a finite subset `S ⊆ ℝ`
(`μ (S : Set ℝ)ᶜ = 0`) with `maxPointMass μ < 1`. There exists `C > 0` such that for every
`ε > 0` there exists `N ≥ 1` with the property that for all `n ≥ N`, every probability space
`(Ω, P)`, every random matrix `M : Ω → Matrix (Fin n) (Fin n) ℝ` with mutually independent entries
each having law `μ`, and every `t ≥ 0`,
`P.real {ω | (Matrix.toEuclideanLin (M ω)).minimalStretch ≤ t / Real.sqrt n} ≤ C * t + (1 + ε) ^ n * (maxPointMass μ) ^ n`. -/
@[eval_problem]
theorem jain_sah_sawhney_smallest_singular_value
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ N : ℕ, 1 ≤ N ∧
          ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            {n : ℕ}, N ≤ n →
            ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ},
              iIndepFun (fun ij : Fin n × Fin n ↦ fun ω ↦ M ω ij.1 ij.2) P →
              (∀ i j : Fin n, HasLaw (fun ω ↦ M ω i j) μ P) →
              ∀ {t : ℝ}, 0 ≤ t →
                P.real {ω | (Matrix.toEuclideanLin (M ω)).minimalStretch ≤ t / Real.sqrt n} ≤
                  C * t + (1 + ε) ^ n * (maxPointMass μ) ^ n := by
  sorry

end LeanEval.Probability.JainSahSawhneySmallestSingularValue
