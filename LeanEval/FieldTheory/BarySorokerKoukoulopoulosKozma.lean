import EvalTools.Markers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic

/-!
# Bary-Soroker–Koukoulopoulos–Kozma Large Galois Group Theorem

This file formalizes the Bary-Soroker–Koukoulopoulos–Kozma theorem (*Invent. Math.* 233(3), 2023,
Theorem 1(a) and Theorem 8) on the Galois groups of random monic integral polynomials whose
coefficients are drawn uniformly from an integer interval `(a, a + L] ∩ ℤ` of length `L ≥ 33730`
lying inside `[-exp(n ^ (1 / 3)), exp(n ^ (1 / 3))]`.

Conditioned on having nonzero constant term (or equivalently, measuring the joint proportion of
polynomials with nonzero constant term whose Galois group fails to contain `A_n`), the proportion
of monic degree-`n` polynomials in the box whose Galois group over `ℚ` fails to contain the
alternating group `A_n` decays polynomially as `O(n ^ (-c))` for an absolute constant `c > 0`.
-/

namespace LeanEval.FieldTheory.BarySorokerKoukoulopoulosKozma

open Polynomial

open scoped Classical in
/-- A polynomial `f : F[X]` contains the alternating group in its Galois group if it is separable
and the image of `Polynomial.Gal.galActionHom f f.SplittingField` contains the alternating group
on the roots of `f` in `f.SplittingField`. -/
def ContainsAlternatingGaloisGroup {F : Type*} [Field F] (f : F[X]) : Prop :=
  letI : Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
    ⟨IsSplittingField.splits f.SplittingField f⟩
  f.Separable ∧
    alternatingGroup (f.rootSet f.SplittingField) ≤
      (Gal.galActionHom f f.SplittingField).range

open scoped Classical in
/-- **Bary-Soroker–Koukoulopoulos–Kozma large Galois group theorem.**
There exist absolute constants `C > 0` and `c > 0` such that for every degree `n ≥ 1`, every
shift `a : ℤ`, and every interval length `L ≥ 33730` whose support `(a, a + L] ∩ ℤ` satisfies
`|k| ≤ exp(n ^ (1 / 3))` for all `k ∈ (a, a + L] ∩ ℤ`, the proportion of monic degree-`n`
integral polynomials with coefficients in `(a, a + L] ∩ ℤ` having nonzero constant term
(`v ⟨0, hn⟩ ≠ 0`) and failing to contain the alternating group `A_n` in their Galois group over `ℚ`
is at most `C * n ^ (-c)`.

Reference:
* L. Bary-Soroker, D. Koukoulopoulos, and G. Kozma (2023), *Irreducibility of random
  polynomials: general measures*, Invent. Math. 233(3), 1041–1120, Theorem 1(a) and Theorem 8. -/
@[eval_problem]
theorem bkk_containsAlternating_of_const_ne_zero :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (a : ℤ) (L : ℕ), 33730 ≤ L →
        (∀ k ∈ Finset.Ioc a (a + (L : ℤ)), |(k : ℝ)| ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3))) →
        (((Fintype.piFinset (fun _ : Fin n ↦ Finset.Ioc a (a + (L : ℤ)))).filter fun v ↦
          v ⟨0, hn⟩ ≠ 0 ∧
            ¬ ContainsAlternatingGaloisGroup
              ((TauCeti.Polynomial.monicOfCoeff v).map (Int.castRingHom ℚ))).card : ℝ) /
            (L : ℝ) ^ n ≤
          C * (n : ℝ) ^ (-c) := by
  sorry

end LeanEval.FieldTheory.BarySorokerKoukoulopoulosKozma
