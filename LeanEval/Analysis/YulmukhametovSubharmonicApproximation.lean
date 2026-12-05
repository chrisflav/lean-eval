import Mathlib.MeasureTheory.Integral.CircleAverage
import EvalTools.Markers

/-!
# Yulmukhametov's Subharmonic Approximation Theorem

This file states R. S. Yulmukhametov's theorem on approximating an arbitrary subharmonic function
of finite growth order on `ℂ` by the logarithm of the modulus of an entire function outside a
countable union of small exceptional discs:

* R. S. Yulmukhametov, *Approximation of subharmonic functions*, Anal. Math. 11 (1985), no. 3,
  257–282 (DOI: `10.1007/BF01907421`).
* R. S. Yulmukhametov, *Approximation of subharmonic functions*, Mat. Sb. (N.S.) 124(166) (1984),
  no. 3(7), 393–415; English transl. in Math. USSR-Sb. 52 (1985), no. 2, 387–406
  (DOI: `10.1070/SM1985v052n02ABEH002896`).
* Yu. Lyubarskii and E. Malinnikova, *On approximation of subharmonic functions*, J. Anal. Math.
  83 (2001), 121–149 (DOI: `10.1007/BF02790259`).
-/

namespace LeanEval.Analysis.YulmukhametovSubharmonicApproximation

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- A function `u : ℂ → EReal` is **subharmonic on `ℂ`** if `u` never takes the value `⊤`, `u` is
upper semicontinuous on `ℂ`, and along every circle `sphere z r` (`r > 0`) and every real upper
bound `M` of `u` on that circle, the normalized Lebesgue integral of
`((M : EReal) - u (circleMap z r θ)).toENNReal` over `Ioc 0 (2 * Real.pi)` is at most
`((M : EReal) - u z).toENNReal`. -/
def IsSubharmonic (u : ℂ → EReal) : Prop :=
  (∀ z : ℂ, u z < ⊤) ∧
    UpperSemicontinuous u ∧
    ∀ (z : ℂ) (r : ℝ), 0 < r →
      ∀ M : ℝ, (∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), u (circleMap z r θ) ≤ (M : EReal)) →
        (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ((M : EReal) - u (circleMap z r θ)).toENNReal) ≤
          ((M : EReal) - u z).toENNReal

/-- A function `u : ℂ → EReal` has **subharmonic growth order at most `ρ`** if `0 ≤ ρ` and for
every `ε > 0` there exists `C : ℝ` such that `u z ≤ C + ‖z‖ ^ (ρ + ε)` for all `z : ℂ`. -/
def SubharmonicOrderLe (u : ℂ → EReal) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, u z ≤ ((C + ‖z‖ ^ (ρ + ε) : ℝ) : EReal)

/-- A countable family of open discs `(Metric.ball (z j) (r j))_{j ∈ ℕ}` has **tail radius sum
`o(R ^ γ)`** as `R → +∞` if every `r j ≥ 0`, `r` is summable, and
`(∑' j : {j : ℕ // R < ‖z j‖}, r j) / R ^ γ → 0` as `R → +∞`. -/
def IsTailRadiusLittleO (z : ℕ → ℂ) (r : ℕ → ℝ) (γ : ℝ) : Prop :=
  (∀ j : ℕ, 0 ≤ r j) ∧ Summable r ∧
    Tendsto (fun R : ℝ ↦ (∑' j : {j : ℕ // R < ‖z j‖}, r j) / R ^ γ) atTop (𝓝 0)

/-- A function `F : ℂ → ℂ` **approximates `u : ℂ → EReal` in the Yulmukhametov sense at
`(β, ρ)`** if there exist `C > 0` and a countable open-disc covering `(z_j, r_j)` with tail radius
sum `o(R ^ (ρ - β))` outside which `1 < ‖w‖`, `⊥ < u w`, `u w < ⊤`, `F w ≠ 0`, and
`|Real.log ‖F w‖ - (u w).toReal| ≤ C * Real.log ‖w‖`. -/
def HasYulmukhametovApprox (u : ℂ → EReal) (F : ℂ → ℂ) (β ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ (z : ℕ → ℂ) (r : ℕ → ℝ),
    IsTailRadiusLittleO z r (ρ - β) ∧
      ∀ w : ℂ, w ∉ ⋃ j : ℕ, ball (z j) (r j) →
        1 < ‖w‖ ∧ ⊥ < u w ∧ u w < ⊤ ∧ F w ≠ 0 ∧
          |Real.log ‖F w‖ - (u w).toReal| ≤ C * Real.log ‖w‖

/-- **Yulmukhametov's Subharmonic Approximation Theorem** (Yulmukhametov, 1985): let `u : ℂ → EReal`
be subharmonic on `ℂ`, not identically `-∞`, and of finite subharmonic growth order at most `ρ`.
Then there exists an entire function `F : ℂ → ℂ` such that for every `β > ρ`, `F` approximates `u`
up to `C_β * Real.log ‖w‖` outside a countable union of open discs with `o(R ^ (ρ - β))` exterior
tail radius sum. -/
@[eval_problem]
theorem yulmukhametov_subharmonic_approximation
    (u : ℂ → EReal) (ρ : ℝ)
    (hu_sub : IsSubharmonic u)
    (hu_nontriv : ∃ z₀ : ℂ, ⊥ < u z₀)
    (hu_ord : SubharmonicOrderLe u ρ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ β : ℝ, ρ < β → HasYulmukhametovApprox u F β ρ := by
  sorry

end LeanEval.Analysis.YulmukhametovSubharmonicApproximation
