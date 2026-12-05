import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Support
import EvalTools.Markers

/-!
# Caffarelli–Kohn–Nirenberg Weighted Inequality and Dolbeault–Esteban–Loss Radial Rigidity

In dimensions `n ≥ 3`, for real parameters `a < (n - 2) / 2` and `a < b < a + 1`, let
`p = 2 n / (n - 2 + 2 (b - a))` be the critical Caffarelli–Kohn–Nirenberg (CKN) exponent.
The Caffarelli–Kohn–Nirenberg weighted Sobolev inequality (1984) states that there exists an
optimal (greatest) constant `C_opt > 0` such that
`C_opt * (∫_{ℝ^n} (‖x‖^(-b) |u(x)|)^p dx)^(2 / p) ≤ ∫_{ℝ^n} ‖x‖^(-2 a) ‖∇ u(x)‖^2 dx`
for all `u ∈ C^1_c(ℝ^n \ {0})`.

Below the Felli–Schneider curve
`b_FS(a) = n (n - 2 - 2 a) / (2 √((n - 2 - 2 a)^2 + 4 (n - 1))) + a - (n - 2) / 2`
(when `a < 0`), Catrina–Wang (2001) and Felli–Schneider (2003) proved that symmetry breaks and
non-radial functions strictly beat all radial profiles. Conversely, Dolbeault, Esteban, and Loss
(2016) proved the optimal radial rigidity theorem: whenever `b_FS(a) ≤ b < a + 1`, the global
optimal constant `C_opt` is attained by a strictly positive radial profile `x ↦ g ‖x‖` in the
weighted energy space `D^{1,2}_a(ℝ^n) ∩ L^p_b(ℝ^n)`.
-/

namespace LeanEval.Analysis.CKNDolbeaultEstebanLossRadialRigidity

open MeasureTheory Set

/-- The critical Caffarelli–Kohn–Nirenberg exponent `p = 2 n / (n - 2 + 2 (b - a))`. -/
noncomputable def cknCritExp (n : ℕ) (a b : ℝ) : ℝ :=
  2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a))

/-- The Felli–Schneider symmetry-breaking threshold curve
`b_FS(a) = n (n - 2 - 2 a) / (2 √((n - 2 - 2 a)^2 + 4 (n - 1))) + a - (n - 2) / 2`. -/
noncomputable def felliSchneiderCurve (n : ℕ) (a : ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 2 - 2 * a) /
      (2 * Real.sqrt (((n : ℝ) - 2 - 2 * a) ^ 2 + 4 * ((n : ℝ) - 1))) +
    a - ((n : ℝ) - 2) / 2

/-- The weighted CKN Dirichlet energy `∫_{ℝ^n} ‖x‖^(-2 a) ‖∇ u(x)‖^2 dx`. -/
noncomputable def cknGradEnergy (n : ℕ) (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient u x‖ ^ 2

/-- The weighted CKN `L^p` integral `∫_{ℝ^n} (‖x‖^(-b) |u(x)|)^(cknCritExp n a b) dx`. -/
noncomputable def cknWeightedLpIntegral (n : ℕ) (a b : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |u x|) ^ cknCritExp n a b

/-- Admissibility predicate for radial Caffarelli–Kohn–Nirenberg trial profiles `g : ℝ → ℝ` on
`(0, ∞)` in `D^{1,2}_a(ℝ^n) ∩ L^p_b(ℝ^n)`: `g` is `C^1` on `(0, ∞)` and `x ↦ g ‖x‖` has
integrable weighted Dirichlet energy `‖x‖^(-2 a) ‖∇ (g ‖x‖)‖^2` and integrable weighted `L^p`
density `(‖x‖^(-b) |g ‖x‖|)^(cknCritExp n a b)` on `ℝ^n`. -/
def IsRadialCKNAdmissible (n : ℕ) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 g (Ioi 0) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (-(2 * a)) * ‖gradient (fun y ↦ g ‖y‖) x‖ ^ 2) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (‖x‖ ^ (-b) * |g ‖x‖|) ^ cknCritExp n a b)

/-- **Caffarelli–Kohn–Nirenberg Weighted Inequality and Dolbeault–Esteban–Loss Radial Rigidity**
(L. Caffarelli, R. Kohn, and L. Nirenberg, *Compos. Math.* **53** (1984), no. 3, 259–275, Theorem,
p. 259; J. Dolbeault, M. J. Esteban, and M. Loss, *Invent. Math.* **206** (2016), no. 2, 397–440,
Theorem 1.1, p. 399): for `n ≥ 3`, `a < (n - 2) / 2`, and `a < b < a + 1`, there exists an optimal
positive constant `C_opt` for the CKN inequality on `C^1_c(ℝ^n \ {0})`, and whenever
`felliSchneiderCurve n a ≤ b`, `C_opt` is attained by a strictly positive admissible radial
profile `x ↦ g ‖x‖`. -/
@[eval_problem]
theorem ckn_dolbeault_esteban_loss_radial_rigidity {n : ℕ} (hn : 3 ≤ n)
    {a b : ℝ} (ha : a < ((n : ℝ) - 2) / 2) (hab : a < b) (hb1 : b < a + 1) :
    ∃ C_opt : ℝ,
      0 < C_opt ∧
        IsGreatest
          {C : ℝ | ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
            ContDiff ℝ 1 u → HasCompactSupport u → (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport u →
            C * (cknWeightedLpIntegral n a b u) ^ (2 / cknCritExp n a b) ≤
              cknGradEnergy n a u}
          C_opt ∧
        (felliSchneiderCurve n a ≤ b →
          ∃ g : ℝ → ℝ,
            IsRadialCKNAdmissible n a b g ∧
              (∀ r > 0, 0 < g r) ∧
              0 < cknWeightedLpIntegral n a b (fun x ↦ g ‖x‖) ∧
              cknGradEnergy n a (fun x ↦ g ‖x‖) =
                C_opt * (cknWeightedLpIntegral n a b (fun x ↦ g ‖x‖)) ^
                  (2 / cknCritExp n a b)) := by
  sorry

end LeanEval.Analysis.CKNDolbeaultEstebanLossRadialRigidity
