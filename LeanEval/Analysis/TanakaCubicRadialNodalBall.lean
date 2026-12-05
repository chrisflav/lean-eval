import EvalTools.Markers
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Uniqueness and Radial Non-Degeneracy of Cubic Sign-Changing Radial Solutions on Balls in `ℝ³`

This module states Satoshi Tanaka's (2016) existence, uniqueness, and radial non-degeneracy
theorem for sign-changing classical radial solutions of the focusing cubic Schrödinger equation

  `-Δ u + u = u³` in `B_ρ ⊂ ℝ³`, `u = 0` on `∂B_ρ`,

for every ball radius `0 < ρ ≤ 1` and every prescribed nodal count `P : ℕ`.

In radial coordinates `r = ‖x‖`, a classical `C²` radial solution `U(x) = u(‖x‖)` satisfies
`u'(0) = 0`, `u(ρ) = 0`, and the radial ODE
`-(u''(r) + (2 / r) u'(r)) + u(r) = u(r)³` on `(0, ρ)`.
Tanaka proved that for `0 < ρ ≤ 1` and every `P : ℕ`, there exists a unique classical radial
solution `u` with `u(0) > 0` and exactly `P` sign changes in `(0, ρ)`, and moreover `u` is
radially non-degenerate: every classical radial solution `v` of the linearized Dirichlet problem
`-(v''(r) + (2 / r) v'(r)) + v(r) = 3 u(r)² v(r)` on `B_ρ` vanishes identically on `[0, ρ]`.

## References

* S. Tanaka, *Uniqueness of sign-changing radial solutions for `Δu - u + |u|^{p-1}u = 0` in some
  ball and annulus*, J. Math. Anal. Appl. **439** (2016), no. 1, 154–170, Theorem 1.3,
  Proposition 4.1, and Lemma 5.2, https://doi.org/10.1016/j.jmaa.2016.02.036.
-/

noncomputable section

open Set

namespace LeanEval.Analysis.TanakaCubicRadialNodalBall

/-- Three-dimensional radial Laplacian `(Δ_rad u)(r) = u''(r) + (2 / r) u'(r)`. -/
def radialLaplacian3D (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv u) r + 2 / r * deriv u r

/-- Classical radial `C²` solution of `-(Δ_rad u)(r) + u(r) = u(r)³` on the ball `B_ρ ⊂ ℝ³`
with zero Dirichlet boundary value at `r = ρ` and regularity condition `u'(0) = 0`. -/
structure IsCubicRadialBallSol (ρ : ℝ) (u : ℝ → ℝ) : Prop where
  contDiff_two : ContDiff ℝ 2 u
  deriv_zero : deriv u 0 = 0
  eval_radius : u ρ = 0
  eq_on_Ioo : ∀ r ∈ Set.Ioo 0 ρ, -radialLaplacian3D u r + u r = (u r) ^ 3

/-- Strict sign-alternation nodal chain of length `k` for `u` on `I ⊆ ℝ`: strictly increasing
positive points `0 < x_0 < x_1 < ⋯ < x_k` in `I` with `u(x_j) * u(x_{j + 1}) < 0`. -/
def IsRadialNodalChain (I : Set ℝ) (u : ℝ → ℝ) (k : ℕ) (x : Fin (k + 1) → ℝ) : Prop :=
  (∀ i, 0 < x i ∧ x i ∈ I) ∧ StrictMono x ∧ ∀ j : Fin k, u (x j.castSucc) * u (x j.succ) < 0

/-- `u` has a nodal alternation of length `k` on `I` if a nodal chain of length `k` exists. -/
def HasRadialNodalAlternation (I : Set ℝ) (u : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ x, IsRadialNodalChain I u k x

/-- `u` has at most `P` nodes on `I` if every nodal alternation on `I` has length `k ≤ P`. -/
def HasAtMostRadialNodes (I : Set ℝ) (u : ℝ → ℝ) (P : ℕ) : Prop :=
  ∀ k, HasRadialNodalAlternation I u k → k ≤ P

/-- `u` has exact nodal count `P` on `I` if it admits an alternation of length `P` and has at most
`P` nodes on `I`. For nontrivial classical radial solutions of the cubic ODE, every interior zero
is simple, so this coincides with having exactly `P` zeros in `I`. -/
def HasExactRadialNodes (I : Set ℝ) (u : ℝ → ℝ) (P : ℕ) : Prop :=
  HasRadialNodalAlternation I u P ∧ HasAtMostRadialNodes I u P

/-- Positive-origin `P`-nodal classical radial solution of `-Δ_rad u + u = u³` on `B_ρ ⊂ ℝ³`. -/
def IsCubicRadialNodalSol (ρ : ℝ) (P : ℕ) (u : ℝ → ℝ) : Prop :=
  IsCubicRadialBallSol ρ u ∧ HasExactRadialNodes (Set.Ioo 0 ρ) u P ∧ 0 < u 0

/-- Classical radial solution `v` of the linearized equation
`-(Δ_rad v)(r) + v(r) = 3 u(r)² v(r)` around `u` on `B_ρ ⊂ ℝ³`. -/
structure IsCubicRadialLinearizedSol (ρ : ℝ) (u v : ℝ → ℝ) : Prop where
  contDiff_two : ContDiff ℝ 2 v
  deriv_zero : deriv v 0 = 0
  eval_radius : v ρ = 0
  eq_on_Ioo : ∀ r ∈ Set.Ioo 0 ρ, -radialLaplacian3D v r + v r = 3 * (u r) ^ 2 * v r

/-- Radial non-degeneracy of `u` on `B_ρ`: every classical radial solution `v` of the linearized
Dirichlet problem around `u` vanishes identically on `[0, ρ]`. -/
def IsCubicRadialNonDegenerate (ρ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ v, IsCubicRadialLinearizedSol ρ u v → ∀ r ∈ Set.Icc 0 ρ, v r = 0

/-- **Tanaka's Cubic Sign-Changing Radial Uniqueness and Non-Degeneracy Theorem**
(S. Tanaka, *J. Math. Anal. Appl.* **439** (2016), no. 1, 154–170, Theorem 1.3, Proposition 4.1,
and Lemma 5.2): for every ball radius `0 < ρ ≤ 1` in `ℝ³` and every nodal count `P : ℕ`, the cubic
radial Schrödinger equation `-Δ_rad u + u = u³` on `B_ρ` admits a positive-origin `P`-nodal
classical radial solution `u`, unique on `[0, ρ]`, which is radially non-degenerate on `B_ρ`. -/
@[eval_problem]
theorem tanaka_cubicRadialNodalBall_existsUnique_and_nonDegenerate {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (P : ℕ) :
    ∃ u : ℝ → ℝ,
      IsCubicRadialNodalSol ρ P u ∧
      (∀ v : ℝ → ℝ, IsCubicRadialNodalSol ρ P v → ∀ r ∈ Set.Icc 0 ρ, v r = u r) ∧
      IsCubicRadialNonDegenerate ρ u := by
  sorry

end LeanEval.Analysis.TanakaCubicRadialNodalBall
