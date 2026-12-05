/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import EvalTools.Markers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Bourgain and Haviv–Regev $L_2$-Universal Discretization for Orthonormal Systems

This module states the Bourgain and Haviv–Regev $L_2$-universal sampling discretization theorem
(equivalently, the Restricted Isometry Property for bounded orthonormal systems): there exists an
absolute constant $C > 0$ such that for every probability space $(\Omega, \mu)$ and every finite
measurable uniformly bounded orthonormal system $D : I \to \Omega \to \mathbb{C}$ (with
$\|D_i(x)\| \le 1$), any sparsity level $1 \le u \le |I|$ and sample budget
$m \ge C u (\log(2u))^2 \log(\max(2, |I|))$ admit a sampling tuple $\xi : \mathrm{Fin}\, m \to \Omega$
such that
$$
\frac{1}{2} \|f\|_{L^2(\mu)}^2 \le \frac{1}{m} \sum_{j=1}^m |f(\xi_j)|^2
  \le \frac{3}{2} \|f\|_{L^2(\mu)}^2
$$
for every $u$-sparse linear combination $f$ of elements of $D$.

## References

* J. Bourgain, *An improved estimate in the restricted isometry problem*, in Geometric Aspects of
  Functional Analysis, Lecture Notes in Math. **2116**, Springer, Cham, 2014, 65–70
  (DOI: `10.1007/978-3-319-09477-9_5`).
* I. Haviv and O. Regev, *The restricted isometry property of subsampled Fourier matrices*, in
  Geometric Aspects of Functional Analysis, Lecture Notes in Math. **2169**, Springer, Cham, 2017,
  163–179, Theorem 4.5 (DOI: `10.1007/978-3-319-45282-1_11`).
* S. Brugiapaglia, S. Dirksen, H. C. Jung, and H. Rauhut, *Sparse recovery in bounded Riesz systems
  with applications to numerical methods for PDEs*, Appl. Comput. Harmon. Anal. **53** (2021),
  231–269 (DOI: `10.1016/j.acha.2021.01.004`).
-/

namespace LeanEval.Analysis.HavivRegevOrthonormalL2Discretization

open MeasureTheory

/-- Finite-dimensional coordinate subspace `V_J(D)` spanned by `D` on `J : Finset I`. -/
def subspaceOfSupport {I X : Type*} [AddCommGroup X] [Module ℂ X] (D : I → X) (J : Finset I) :
    Submodule ℂ X :=
  Submodule.span ℂ (D '' (J : Set I))

/-- Set `Σ_v(D) := ⋃_{|J| ≤ v} V_J(D)` of `v`-term approximants in the span of `D`. -/
def sparseSet {I X : Type*} [AddCommGroup X] [Module ℂ X] (D : I → X) (v : ℕ) : Set X :=
  ⋃ (J : Finset I) (_ : J.card ≤ v), (subspaceOfSupport D J : Set X)

/-- Sparse universal `L_p`-sampling discretization (`L_p`-usd) for `sparseSet D u`:
the `m`-point empirical `L_p` norm along `ξ` is equivalent to the `L_p(μ)` norm with
constants `1/2` and `3/2` uniformly over all `u`-sparse linear combinations of `D`. -/
def IsSparseLpUniversalDiscretization {Ω I : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) (p : ℝ) (D : I → Ω → ℂ) (u : ℕ) (ξ : Fin m → Ω) : Prop :=
  m ≠ 0 ∧ ∀ f ∈ sparseSet D u,
    (1 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p ≤
      (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ∧
    (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p ≤
      (3 / 2 : ℝ) * MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p

/-- Uniformly bounded function system (`‖Ψ i x‖ ≤ 1` everywhere on `I × Ω`). -/
def IsUniformlyBoundedSystem {Ω I : Type*} (Ψ : I → Ω → ℂ) : Prop :=
  ∀ i x, ‖Ψ i x‖ ≤ 1

/-- Orthonormal system in `L_2(Ω, μ)` satisfying finite Parseval identities. -/
def IsOrthonormalSystem {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Ψ : I → Ω → ℂ) :
    Prop :=
  ∀ (J : Finset I) (a : I → ℂ),
    MeasureTheory.lpNorm (∑ j ∈ J, a j • Ψ j) 2 μ ^ 2 = ∑ j ∈ J, ‖a j‖ ^ 2

universe w₁ w₂

/-- **Bourgain and Haviv–Regev `L_2`-universal discretization for orthonormal systems**:
there exists an absolute constant `C > 0` such that every finite measurable uniformly bounded
orthonormal system on a probability space admits a sparse `L_2`-universal discretization tuple
whenever `m ≥ C * u * (log (2 * u)) ^ 2 * log (max 2 |I|)`.

Published sources: J. Bourgain, *An improved estimate in the restricted isometry problem*,
Lecture Notes in Math. **2116** (2014), 65–70 (DOI: `10.1007/978-3-319-09477-9_5`);
I. Haviv and O. Regev, *The restricted isometry property of subsampled Fourier matrices*,
Lecture Notes in Math. **2169** (2017), 163–179, Theorem 4.5
(DOI: `10.1007/978-3-319-45282-1_11`);
S. Brugiapaglia, S. Dirksen, H. C. Jung, and H. Rauhut, *Sparse recovery in bounded Riesz systems
with applications to numerical methods for PDEs*, Appl. Comput. Harmon. Anal. **53** (2021),
231–269 (DOI: `10.1016/j.acha.2021.01.004`). -/
@[eval_problem]
theorem haviv_regev_orthonormal_l2_discretization :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        (∀ i, Measurable (D i)) →
        IsUniformlyBoundedSystem D →
        IsOrthonormalSystem μ D →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I → 1 ≤ m →
          C * (u : ℝ) * (Real.log (2 * (u : ℝ))) ^ 2 * Real.log (max 2 (Fintype.card I)) ≤
            (m : ℝ) →
          ∃ ξ : Fin m → Ω, IsSparseLpUniversalDiscretization μ 2 D u ξ := by
  sorry

end LeanEval.Analysis.HavivRegevOrthonormalL2Discretization
