/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Sobolev.W1p.Zero
import EvalTools.Markers

/-!
# Brasco–De Philippis–Velichkov Sharp Quantitative Saint-Venant Inequality

This file states the sharp quantitative stability version of the Pólya–Saint-Venant torsional
rigidity inequality proved by Brasco, De Philippis, and Velichkov (2015): in every dimension
`d ≥ 2`, there exists a dimensional constant `C > 0` such that for every open set `Ω ⊆ ℝ^d` of
finite positive Lebesgue measure and every open Euclidean ball `B(x₀, R)` (`R > 0`),

`C * α(Ω)² ≤ |B(x₀, R)|^{-(d + 2) / d} T(B(x₀, R)) - |Ω|^{-(d + 2) / d} T(Ω)`,

where `α(Ω)` is the Fraenkel asymmetry of `Ω` and `T(Ω)` is the Saint-Venant torsional rigidity
on `W^{1,2}_0(Ω)`.

The Sobolev space `W^{1,2}_0(Ω)` together with its `L²` value and weak-gradient projections are
reused directly from `TauCeti.Analysis.Sobolev.W1p.Zero`.

## References

* L. Brasco, G. De Philippis, and B. Velichkov, *Faber–Krahn inequalities in sharp quantitative
  form*, Duke Math. J. **164** (2015), no. 9, 1777–1831,
  DOI `10.1215/00127094-3120167`.
* G. Pólya, *Torsional rigidity, principal frequency, electrostatic capacity and symmetrization*,
  Quart. Appl. Math. **6** (1948), 267–277, DOI `10.1090/qam/26817`.
-/

namespace LeanEval.Analysis.QuantitativeSaintVenant

open MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal

/-- The Dirichlet energy `∫_Ω ‖∇u‖²` of a Sobolev function `u ∈ W^{1,2}_0(Ω)`. -/
noncomputable def dirichletEnergy {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p0 volume Ω 2) : ℝ :=
  ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2

/-- The Saint-Venant linear pairing `∫_Ω u(x) dx` of `u ∈ W^{1,2}_0(Ω)`. On any open set `Ω` of
finite Lebesgue measure, `u ∈ L²(Ω) ⊆ L¹(Ω)` so the Bochner integral agrees with the genuine
Lebesgue integral. -/
noncomputable def torsionPairing {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p0 volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value (u : W1p volume Ω 2) x

/-- The quadratic Saint-Venant torsion functional `2 ∫_Ω u(x) dx - ∫_Ω ‖∇u(x)‖² dx` on
`W^{1,2}_0(Ω)`. -/
noncomputable def torsionFunctional {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p0 volume Ω 2) : ℝ :=
  2 * torsionPairing u - dirichletEnergy u

/-- The Saint-Venant torsional rigidity `T(Ω) = 4 sup_{u ∈ W^{1,2}_0(Ω)} (2 ∫_Ω u - ∫_Ω ‖∇u‖²)`
in classical elasticity normalization (differing from the PDE normalization `∫_Ω u_Ω` by the
positive factor `4`). Whenever `d ≥ 1` and `Ω` has finite Lebesgue measure, the range of
`torsionFunctional` is nonempty and bounded above in `ℝ`. -/
noncomputable def torsionalRigidity {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  4 * sSup (Set.range (torsionFunctional (Ω := Ω)))

/-- The open Euclidean ball `B(x₀, R)` bundled as an element of
`Opens (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def ballOpen {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩

/-- The symmetrized radius `R ≥ 0` of a set `Ω ⊆ E` with respect to a measure `μ`: in a nontrivial
finite-dimensional real normed space, `R = (μ.real Ω / μ.real (ball 0 1)) ^ (1 / d)` so that
`μ (ball x R) = μ Ω` whenever `μ` is an additive Haar measure and `μ Ω ≠ ∞`. -/
noncomputable def symmetrizedRadius {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure E) (Ω : Set E) : ℝ :=
  if Module.finrank ℝ E = 0 then 0
  else (μ.real Ω / μ.real (Metric.ball (0 : E) 1)) ^ ((Module.finrank ℝ E : ℝ)⁻¹)

/-- The Fraenkel asymmetry of a set `s ⊆ E` with respect to a measure `μ`: the infimum over
centers `x : E` of `μ.real (symmDiff s (Metric.ball x (symmetrizedRadius μ s))) / μ.real s`,
defined to be `0` when `μ s = 0` or `μ s = ∞`. -/
noncomputable def fraenkelAsymmetry {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure E) (s : Set E) : ℝ :=
  if μ s = 0 ∨ μ s = ∞ then 0
  else sInf (Set.range fun x : E ↦
    μ.real (symmDiff s (Metric.ball x (symmetrizedRadius μ s))) / μ.real s)

/-- **Brasco–De Philippis–Velichkov Quantitative Saint-Venant Inequality**
(Brasco, De Philippis, and Velichkov 2015, *Duke Math. J.* **164**, no. 9, 1777–1831):
in every dimension `d ≥ 2`, there exists a constant `C > 0` depending only on `d` such that for
every open set `Ω ⊆ ℝ^d` of finite positive Lebesgue measure and every open Euclidean ball
`B(x₀, R)` (`R > 0`), the scale-invariant torsional rigidity deficit controls the squared Fraenkel
asymmetry:
`C * α(Ω)² ≤ |B(x₀, R)|^{-(d + 2) / d} T(B(x₀, R)) - |Ω|^{-(d + 2) / d} T(Ω)`. -/
@[eval_problem]
theorem brasco_de_philippis_velichkov_torsional_rigidity (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
        0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ →
        ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
          C * fraenkelAsymmetry volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ 2 ≤
            volume.real (Metric.ball x₀ R) ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
              torsionalRigidity (ballOpen x₀ R) -
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (-(((d : ℝ) + 2) / (d : ℝ))) *
              torsionalRigidity Ω := by
  sorry

end LeanEval.Analysis.QuantitativeSaintVenant
