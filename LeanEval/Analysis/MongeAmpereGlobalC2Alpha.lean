/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.MetricSpace.Holder
import EvalTools.Markers

/-!
# Global `C^{2,β₀}` Boundary Regularity for the Real Monge–Ampère Equation

This file states the global `C^{2,β₀}` boundary regularity theorem of Trudinger–Wang (2008) and
Savin (2013) for convex classical solutions of the Dirichlet problem for the real Monge–Ampère
equation `det D²u = f` on a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`):
given `0 < lam ≤ Lam`, `β₀ ∈ (0, 1)`, `Kf : ℝ≥0`, `Mφ ≥ 0`, and a modulus of continuity `ωφ`
(`ωφ(t) → 0` as `t → 0⁺`), there exists `C₃ > 0` such that every convex `u ∈ C(closure Ω) ∩ C²(Ω)`
satisfying `lam ≤ det D²u ≤ Lam` with `β₀`-Hölder determinant (constant `Kf`) and agreeing on
`frontier Ω` with a `C³` boundary datum `φ` bounded by `Mφ` whose third Fréchet derivative admits
modulus of continuity `ωφ` on `Ω` satisfies global `C^{2,β₀}(Ω)` bounds with constant `C₃`.

## References

* N. S. Trudinger and X.-J. Wang, *Boundary regularity for the Monge–Ampère and affine maximal
  surface equations*, Ann. of Math. (2) **167** (2008), no. 3, 993–1028, Theorem 1.1,
  DOI `10.4007/annals.2008.167.993`.
* O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*,
  J. Amer. Math. Soc. **26** (2013), no. 1, 63–99, Theorem 1.1,
  DOI `10.1090/s0894-0347-2012-00747-4`.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, Chapter 3, DOI `10.4171/170`,
  ISBN `978-3-03719-170-5`.
-/

namespace LeanEval.Analysis.MongeAmpereGlobalC2Alpha

open Filter Set Topology
open scoped ContDiff Gradient NNReal

/-- A bounded nonempty open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is uniformly convex of class `C^k`
if it admits an open neighborhood `W ⊇ closure Ω`, a `C²` and `C^k` defining function
`ρ : EuclideanSpace ℝ (Fin n) → ℝ` on `W`, and a uniform convexity constant `c > 0` such that
`Ω = {x ∈ W | ρ x < 0}`, `ρ = 0` and `∇ ρ ≠ 0` on `frontier Ω`, and
`c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (∇ ρ) x v) v` for all `x ∈ W` and `v ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def IsUniformlyConvexDomainOfClass {n : ℕ} (k : WithTop ℕ∞)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < n ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 ρ W ∧ ContDiffOn ℝ k ρ W ∧ 0 < c ∧
      (∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ frontier Ω, ρ x = 0 ∧ ∇ ρ x ≠ 0) ∧
      (∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (∇ ρ) x v) v)

/-- The Monge–Ampère Hessian determinant `det D²u(x) = (fderiv ℝ (∇ u) x).det`. -/
noncomputable def mongeAmpereDet {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (fderiv ℝ (∇ u) x).det

/-- **Global `C^{2,β₀}` Monge–Ampère boundary regularity**
(N. S. Trudinger and X.-J. Wang, *Ann. of Math.* (2) **167** (2008), no. 3, 993–1028, Theorem 1.1;
O. Savin, *J. Amer. Math. Soc.* **26** (2013), no. 1, 63–99, Theorem 1.1).

On a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), given `0 < lam ≤ Lam`,
`β₀ ∈ (0, 1)`, `Kf : ℝ≥0`, `Mφ ≥ 0`, and a modulus of continuity `ωφ` (`ωφ(t) → 0` as `t → 0⁺`),
there exists `C₃ > 0` such that every convex `u ∈ C(closure Ω) ∩ C²(Ω)` satisfying
`lam ≤ det D²u ≤ Lam` with `β₀`-Hölder determinant (constant `Kf`) and agreeing on `frontier Ω`
with a `C³` boundary datum `φ` bounded by `Mφ` whose third Fréchet derivative admits modulus of
continuity `ωφ` on `Ω` satisfies global `C^{2,β₀}(Ω)` bounds with constant `C₃`. -/
@[eval_problem]
theorem trudinger_wang_savin_monge_ampere_global_c2alpha
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} {Kf β₀ : ℝ≥0}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hβ₀ : 0 < β₀) (hβ₀1 : β₀ < 1)
    (hMφ : 0 ≤ Mφ)
    {ωφ : ℝ → ℝ} (hω : Tendsto ωφ (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∃ C₃ : ℝ≥0, 0 < C₃ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        HolderOnWith Kf β₀ (mongeAmpereDet u) Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
          ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ ωφ ‖x - y‖) →
        EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) ∧
          HolderOnWith C₃ β₀ (iteratedFDeriv ℝ 2 u) Ω := by
  sorry

end LeanEval.Analysis.MongeAmpereGlobalC2Alpha
