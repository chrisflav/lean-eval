import EvalTools.Markers
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniqueness and Radial Non-Degeneracy of Positive Radial Solutions on Balls in `ℝ³`

This module states the existence, uniqueness, and radial non-degeneracy of positive radial
classical solutions `u` to the subcritical semilinear elliptic Dirichlet problem

`-Δ u + u = u^p` in `B_ρ ⊂ ℝ³`, `u > 0` in `B_ρ`, `u = 0` on `∂B_ρ`,

for every ball radius `ρ > 0` and every subcritical exponent `1 < p < 5`.

In radial coordinates on `ℝ³`, a `C²` profile `u : ℝ → ℝ` with `u'(0) = 0` lifts to a `C²`
radial function `x ↦ u ‖x‖` on `ℝ³` whose Laplacian away from the origin is
`Δ_rad u(r) = u''(r) + (2 / r) u'(r)` (and `3 u''(0)` at the origin by continuity). The radial
Dirichlet problem on `B_ρ` then asks for `u ∈ C²(ℝ)` satisfying `u'(0) = 0`, `u(ρ) = 0`,
`u > 0` on `[0, ρ)`, and `-Δ_rad u + u = u^p` on `(0, ρ)`. Radial non-degeneracy asserts that
the linearized radial Dirichlet problem `-Δ_rad v + v = p u^{p - 1} v` on `(0, ρ)` with
`v'(0) = 0` and `v(ρ) = 0` admits only the trivial solution on `[0, ρ]`.

## References

* M. K. Kwong, *Uniqueness of positive solutions of Δu - u + u^p = 0 in R^n*,
  Arch. Rational Mech. Anal. **105** (1989), no. 3, 243–266, Theorem 2,
  https://doi.org/10.1007/BF00251502.
* M. K. Kwong and Y. Li, *Uniqueness of radial solutions of semilinear elliptic equations*,
  Trans. Amer. Math. Soc. **333** (1992), no. 1, 339–363,
  https://doi.org/10.1090/S0002-9947-1992-1088021-X.
* Y. Kabeya and K. Tanaka, *Uniqueness of positive radial solutions of semilinear elliptic
  equations in R^N and Séré's non-degeneracy condition*, Comm. Partial Differential Equations
  **24** (1999), no. 3–4, 563–598, https://doi.org/10.1080/03605309908821434.
-/

noncomputable section

open Set

namespace LeanEval.Analysis.KwongRadialPositiveBallUniqueness

/-- Three-dimensional radial Laplacian `(Δ_rad u)(r) = u''(r) + (2 / r) u'(r)`.
Only evaluated at `r > 0` in the PDE definitions below. -/
def radialLaplacian3D (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv u) r + 2 / r * deriv u r

/-- A classical positive radial `C²` solution of `-Δ u + u = u^p` on the ball `B_ρ ⊂ ℝ³` with
zero Dirichlet boundary condition `u(ρ) = 0`. Requiring `ContDiff ℝ 2 u` on `ℝ` with `u'(0) = 0`
is equivalent to `u ∈ C²([0, ρ])` with `u'(0) = 0` (via even reflection across `0` and `C²`
Taylor extension past `ρ`), and ensures the Euclidean lift `x ↦ u ‖x‖` is `C²(ℝ³)`. -/
structure IsRadialPositiveBallSol (ρ p : ℝ) (u : ℝ → ℝ) : Prop where
  contDiff_two : ContDiff ℝ 2 u
  deriv_zero : deriv u 0 = 0
  eval_radius : u ρ = 0
  pos_on_Ico : ∀ r ∈ Set.Ico 0 ρ, 0 < u r
  eq_on_Ioo : ∀ r ∈ Set.Ioo 0 ρ,
    -radialLaplacian3D u r + u r = (u r) ^ p

/-- A classical radial `C²` solution `v` of the linearized Dirichlet problem
`-Δ_rad v + v = p u^{p - 1} v` around `u` on the ball `B_ρ ⊂ ℝ³`, with `v'(0) = 0` and
`v(ρ) = 0`. -/
structure IsRadialLinearizedBallSol (ρ p : ℝ) (u v : ℝ → ℝ) : Prop where
  contDiff_two : ContDiff ℝ 2 v
  deriv_zero : deriv v 0 = 0
  eval_radius : v ρ = 0
  eq_on_Ioo : ∀ r ∈ Set.Ioo 0 ρ,
    -radialLaplacian3D v r + v r = p * (u r) ^ (p - 1) * v r

/-- Radial non-degeneracy of a radial profile `u` on `B_ρ ⊂ ℝ³`: every classical radial `C²`
solution `v` of the linearized Dirichlet problem around `u` vanishes identically on `[0, ρ]`. -/
def IsRadialBallNonDegenerate (ρ p : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ v : ℝ → ℝ, IsRadialLinearizedBallSol ρ p u v → ∀ r ∈ Set.Icc 0 ρ, v r = 0

/-- **Existence, Uniqueness, and Radial Non-Degeneracy of Positive Radial Solutions on a Ball in
`ℝ³`**: for every ball radius `ρ > 0` and every Sobolev-subcritical exponent `1 < p < 5`, the
radial semilinear elliptic problem `-Δ_rad u + u = u^p` on `B_ρ ⊂ ℝ³` with `u'(0) = 0` and
`u(ρ) = 0` admits a classical positive radial `C²` solution `u`, which is unique on `[0, ρ]`
among all positive radial `C²` solutions and is radially non-degenerate on `B_ρ`.

Published proofs: M. K. Kwong, *Arch. Rational Mech. Anal.* **105** (1989), no. 3, 243–266,
Theorem 2; M. K. Kwong and Y. Li, *Trans. Amer. Math. Soc.* **333** (1992), no. 1, 339–363;
Y. Kabeya and K. Tanaka, *Comm. Partial Differential Equations* **24** (1999), no. 3–4,
563–598. -/
@[eval_problem]
theorem kwong_radialPositiveBall_existsUnique_and_nonDegenerate {ρ p : ℝ}
    (hρ : 0 < ρ) (hp1 : 1 < p) (hp5 : p < 5) :
    ∃ u : ℝ → ℝ,
      IsRadialPositiveBallSol ρ p u ∧
      (∀ v : ℝ → ℝ, IsRadialPositiveBallSol ρ p v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
      IsRadialBallNonDegenerate ρ p u := by
  sorry

end LeanEval.Analysis.KwongRadialPositiveBallUniqueness
