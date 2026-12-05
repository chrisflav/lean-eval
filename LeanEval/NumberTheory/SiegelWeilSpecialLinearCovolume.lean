import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import EvalTools.Markers

/-!
# Siegel–Weil Covolume Formula for $\mathrm{SL}_n(\mathbb{Z}) \backslash \mathrm{SL}_n(\mathbb{R})$

This module states the Siegel–Weil fundamental-domain volume formula for the arithmetic lattice
$\mathrm{SL}_n(\mathbb{Z}) \le \mathrm{SL}_n(\mathbb{R})$ with respect to the canonical
gauge-form Haar measure $\mu_n$ on $\mathrm{SL}_n(\mathbb{R})$: for every $n \ge 1$,
$$
  \operatorname{covol}_{\mu_n}\!\bigl(\mathrm{SL}_n(\mathbb{Z}),\, \mathrm{SL}_n(\mathbb{R})\bigr)
  = \prod_{k=2}^{n} \zeta(k)
  = \prod_{k=2}^{n} \sum_{m=0}^{\infty} \frac{1}{(m + 1)^k}.
$$

Here $\mu_n$ (`siegelSLHaarMeasure n`) is normalized via the positive-determinant unit cone
$\Omega_n = \{A \in M_n(\mathbb{R}) \mid 0 < \det A \le 1\}$ and the radial projection
$\pi_n(A) = (\det A)^{-1/n} A$: for every measurable $E \subseteq \mathrm{SL}_n(\mathbb{R})$,
$$
  \mu_n(E) = n \cdot \operatorname{vol}_{M_n(\mathbb{R})}\!\bigl(\pi_n^{-1}(E) \cap \Omega_n\bigr).
$$
Equivalently, $\mu_n$ is the measure induced by the invariant algebraic gauge form
$\omega_{\mathrm{SL}_n}$ defined by $dA = d(\det A) \wedge \omega_{\mathrm{SL}_n}$ along
$\{\det A = 1\} \subset M_n(\mathbb{R})$, and the volume identity is equivalent to the Tamagawa
number formula $\tau(\mathrm{SL}_{n,\mathbb{Q}}) = 1$.

## References

* C. L. Siegel, *A Mean Value Theorem in Geometry of Numbers*,
  Ann. of Math. (2) **46** (1945), no. 2, 340–347,
  <https://doi.org/10.2307/1969027>.
* A. Weil, *Adeles and Algebraic Groups*, Progress in Mathematics, vol. 23,
  Birkhäuser, Boston, 1982, Chapter III,
  <https://doi.org/10.1007/978-1-4684-9156-2>.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LeanEval.NumberTheory.SiegelWeilSpecialLinearCovolume

/-- Positive-determinant unit cone $\Omega_n = \{A \in M_n(\mathbb{R}) \mid 0 < \det A \le 1\}$. -/
def siegelSLConeSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A : Matrix (Fin n) (Fin n) ℝ | 0 < A.det ∧ A.det ≤ 1}

/-- Radial determinant-one projection $\pi_n : M_n(\mathbb{R}) \to \mathrm{SL}_n(\mathbb{R})$
sending a matrix $A$ with $\det A > 0$ (and $n > 0$) to $(\det A)^{-1/n} A$. -/
def siegelSLProj (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix.SpecialLinearGroup (Fin n) ℝ :=
  if h : 0 < n ∧ 0 < A.det then
    ⟨(A.det ^ (-(n : ℝ)⁻¹)) • A, by
      rw [Matrix.det_smul, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt h.2), neg_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h.1.ne'),
        Real.rpow_neg_one, inv_mul_cancel₀ h.2.ne']⟩
  else 1

/-- Canonical gauge-form Siegel–Tamagawa Haar measure on $\mathrm{SL}_n(\mathbb{R})$, defined as
$n$ times the pushforward of standard Lebesgue measure on $M_n(\mathbb{R})$ restricted to the
unit cone $\Omega_n = \{A \in M_n(\mathbb{R}) \mid 0 < \det A \le 1\}$ along the radial projection
$\pi_n : \Omega_n \to \mathrm{SL}_n(\mathbb{R})$. -/
def siegelSLHaarMeasure (n : ℕ) [MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)] :
    Measure (Matrix.SpecialLinearGroup (Fin n) ℝ) :=
  (n : ℝ≥0∞) • Measure.map (siegelSLProj n)
    (((Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).map
      Matrix.of).restrict (siegelSLConeSet n))

/-- **Siegel–Weil Fundamental-Domain Volume and Tamagawa Formula for $\mathrm{SL}_n$**:
for every $n \ge 1$, the covolume of $\mathrm{SL}_n(\mathbb{Z})$ in $\mathrm{SL}_n(\mathbb{R})$
with respect to the canonical gauge-form Haar measure `siegelSLHaarMeasure n` is
$$
  \prod_{k=2}^{n} \zeta(k) = \prod_{k=2}^{n} \sum_{m=0}^{\infty} \frac{1}{(m + 1)^k}.
$$

References: C. L. Siegel, *A Mean Value Theorem in Geometry of Numbers*,
Ann. of Math. (2) 46 (1945), 340–347 (`doi:10.2307/1969027`);
A. Weil, *Adeles and Algebraic Groups*, Birkhäuser, Progress in Math. 23, 1982, Ch. III
(`doi:10.1007/978-1-4684-9156-2`). -/
@[eval_problem]
theorem siegel_weil_specialLinear_covolume {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin n) ℝ)] :
    covolume (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range
      (Matrix.SpecialLinearGroup (Fin n) ℝ) (siegelSLHaarMeasure n) =
      ∏ k ∈ Finset.Icc 2 n, ∑' m : ℕ, (((m + 1 : ℕ) : ℝ≥0∞) ^ k)⁻¹ := by
  sorry

end LeanEval.NumberTheory.SiegelWeilSpecialLinearCovolume
