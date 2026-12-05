import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import EvalTools.Markers

namespace LeanEval.NumberTheory.ImaginaryQuadraticClassNumberTwoThree

/-!
# Imaginary Quadratic Fields of Class Number Two and Three

Complete classification of imaginary quadratic number fields of class number `2`
(Baker 1971; Stark 1975) and class number `3` (Oesterlé 1985; Arno–Robinson–Wheeler 1998):

- An imaginary quadratic field `K` has class number `2` if and only if `|d_K|` lies in the
  18-element set `{15, 20, 24, 35, 40, 51, 52, 88, 91, 115, 123, 148, 187, 232, 235, 267, 403, 427}`
  (corresponding to `ℚ(√(-d))` for
  `d ∈ {5, 6, 10, 13, 15, 22, 35, 37, 51, 58, 91, 115, 123, 187, 235, 267, 403, 427}`).
- An imaginary quadratic field `K` has class number `3` if and only if `|d_K|` lies in the
  16-element set `{23, 31, 59, 83, 107, 139, 211, 283, 307, 331, 379, 499, 547, 643, 883, 907}`
  (all sixteen of which are primes congruent to `3 (mod 4)`).

For an imaginary quadratic field `K` (`[NumberField.IsTotallyComplex K]` and
`Module.finrank ℚ K = 2`), `NumberField.discr K` is a negative fundamental discriminant `-Δ`
with `Δ = (NumberField.discr K).natAbs`, and `NumberField.classNumber K` equals the number of
primitive reduced binary quadratic forms of discriminant `-Δ`.

## References

- A. Baker, *Imaginary quadratic fields with class number 2*, Ann. of Math. (2) **94** (1971),
  139–152, `doi:10.2307/1970739`.
- H. M. Stark, *On complex quadratic fields with class-number two*, Math. Comp. **29** (1975),
  289–302, `doi:10.2307/2005481`.
- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
  1983/84, Exp. 631, Astérisque **121–122** (1985), 309–323.
- S. Arno, M. L. Robinson, and F. S. Wheeler, *Imaginary quadratic fields with small odd class
  number*, Acta Arith. **83** (1998), 295–330, `doi:10.4064/aa-83-4-295-330`.
-/

/-- The eighteen absolute values of fundamental discriminants of imaginary quadratic fields of
class number `2` (Baker 1971; Stark 1975). -/
def classNumberTwoDiscriminants : Finset ℕ :=
  {15, 20, 24, 35, 40, 51, 52, 88, 91, 115, 123, 148, 187, 232, 235, 267, 403, 427}

/-- The sixteen absolute values of fundamental discriminants of imaginary quadratic fields of
class number `3` (Oesterlé 1985; Arno–Robinson–Wheeler 1998). -/
def classNumberThreeDiscriminants : Finset ℕ :=
  {23, 31, 59, 83, 107, 139, 211, 283, 307, 331, 379, 499, 547, 643, 883, 907}

/-- **Complete classification of imaginary quadratic fields of class number two and three**
(Baker 1971; Stark 1975; Oesterlé 1985; Arno–Robinson–Wheeler 1998):
for every imaginary quadratic number field `K`,
1. `K` has class number `2` if and only if `|d_K| ∈ classNumberTwoDiscriminants`;
2. `K` has class number `3` if and only if `|d_K| ∈ classNumberThreeDiscriminants`. -/
@[eval_problem]
theorem imaginary_quadratic_class_number_two_and_three
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) :
    (NumberField.classNumber K = 2 ↔
      (NumberField.discr K).natAbs ∈ classNumberTwoDiscriminants) ∧
    (NumberField.classNumber K = 3 ↔
      (NumberField.discr K).natAbs ∈ classNumberThreeDiscriminants) := by
  sorry

end LeanEval.NumberTheory.ImaginaryQuadraticClassNumberTwoThree
