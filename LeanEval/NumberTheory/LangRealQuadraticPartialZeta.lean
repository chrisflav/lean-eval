import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Meromorphic.Continuation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import EvalTools.Markers

namespace LeanEval.NumberTheory.LangRealQuadraticPartialZeta

/-!
# Lang's Formula for Real Quadratic Partial Dedekind Zeta Values at `s = -1`

For every real quadratic number field `K`, real embedding `ι : K →+* ℝ`, fundamental unit
`ε ∈ (𝓞 K)ˣ` generating `(𝓞 K)ˣ` modulo torsion with `1 < |ι ε|`, ideal class
`A ∈ ClassGroup (𝓞 K)`, nonzero integral ideal `𝔞` in `A⁻¹`, and ordered `ℤ`-basis
`b = (r₁, r₂)` of `𝔞`, Heinrich Lang's theorem (*J. Reine Angew. Math.* **233** (1968), 123–175,
Satz on p. 159) expresses the meromorphically continued partial Dedekind zeta value `ζ_K(-1, A)`
as an explicit rational combination of the trace and norm of `ε`, the norm of `r₂`, the norm of
`𝔞`, and the weight-`4` Apostol–Carlitz generalized Dedekind sums `s_{1,3}` and `s_{2,2}`
attached to the multiplication matrix of `ε` on `b`.

## Main definitions

* `partialDedekindZetaC`: the canonical meromorphically continued partial Dedekind zeta function
  `ζ_K(s, A)` of an ideal class `A ∈ ClassGroup (𝓞 K)`.
* `periodicBernoulli`: the `k`-th midpoint-regularized periodic Bernoulli function `B̃_k(t)` on `ℚ`.
* `apostolCarlitzDedekindSum`: the two-dimensional Apostol–Carlitz generalized Dedekind sum
  `s_{i, j}(a, c)` in `ℚ`.
* `quadraticTraceConj`, `quadraticBasisDelta`, `unitBasisMatrix`: presentation-free trace
  conjugation `x ↦ Tr_{K/ℚ}(x) - x`, the skew-conjugate basis determinant
  `δ(r₁, r₂) = r₁ r₂' - r₁' r₂`, and the multiplication matrix `M_ε(b) ∈ M₂(ℤ)` in the row
  convention `ε b_i = ∑_j M_ε(b)_{i,j} b_j`.
* `realSignRat`: the rational sign function `ℝ → ℚ`.
* `langPartialZetaFormula`: Lang's rational partial zeta expression `ℒ_K(ι, ε, 𝔞, b) ∈ ℚ`.

## Main results

* `partialDedekindZetaC_neg_one_eq_lang`: Lang's real quadratic partial Dedekind zeta formula at
  `s = -1`.
-/

open NumberField
open scoped nonZeroDivisors NumberField

/-- The meromorphically continued partial Dedekind zeta function `ζ_K(s, A)` of an ideal class
`A ∈ ClassGroup (𝓞 K)` of a number field `K`, defined in meromorphic normal form on `ℂ` via
`TauCeti.meromorphicContinuation` from the half-plane `Re(s) > 1`. -/
noncomputable def partialDedekindZetaC (K : Type*) [Field K] [NumberField K]
    (A : ClassGroup (𝓞 K)) : ℂ → ℂ :=
  TauCeti.meromorphicContinuation 1 (LSeries (TauCeti.normCoeff K
    (TauCeti.LFunctions.rayClassCoeff (TauCeti.GlobalNumberFields.Modulus.one K)
      (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A))))

/-- The `k`-th midpoint-regularized periodic Bernoulli function `B̃_k(t) ∈ ℚ` for `t ∈ ℚ`,
vanishing at `t ∈ ℤ` when `k = 1` and agreeing with `Polynomial.bernoulli k` evaluated at
`Int.fract t` otherwise. -/
noncomputable def periodicBernoulli (k : ℕ) (t : ℚ) : ℚ :=
  if Int.fract t = 0 ∧ k = 1 then 0 else (Polynomial.bernoulli k).eval (Int.fract t)

/-- Two-dimensional Apostol–Carlitz generalized Dedekind sum
`s_{i, j}(a, c) = ∑_{k=0}^{|c|-1} B̃_i(k / |c|) B̃_j(a k / |c|)` in `ℚ`. -/
noncomputable def apostolCarlitzDedekindSum (i j : ℕ) (a c : ℤ) : ℚ :=
  ∑ k ∈ Finset.range c.natAbs,
    periodicBernoulli i ((k : ℚ) / (c.natAbs : ℚ)) *
      periodicBernoulli j ((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ))

/-- Presentation-free trace conjugation `x' = Tr_{K/ℚ}(x) - x` on a number field `K`. When
`[K : ℚ] = 2`, this agrees with the nontrivial `ℚ`-automorphism of `K`. -/
noncomputable def quadraticTraceConj (K : Type*) [Field K] [NumberField K] (x : K) : K :=
  algebraMap ℚ K (Algebra.trace ℚ K x) - x

/-- Skew-conjugate basis determinant `δ(r₁, r₂) = r₁ r₂' - r₁' r₂ ∈ K` of a rank-`2` `ℤ`-basis
`b = (r₁, r₂)` of an ideal `𝔞 ⊆ 𝓞 K`. -/
noncomputable def quadraticBasisDelta (K : Type*) [Field K] [NumberField K]
    {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) : K :=
  (((b 0 : 𝔞) : 𝓞 K) : K) * quadraticTraceConj K (((b 1 : 𝔞) : 𝓞 K) : K) -
    quadraticTraceConj K (((b 0 : 𝔞) : 𝓞 K) : K) * (((b 1 : 𝔞) : 𝓞 K) : K)

/-- Integral multiplication matrix `M_ε(b) ∈ M₂(ℤ)` in the row convention
`ε b_i = ∑_{j=0}^1 M_ε(b)_{i,j} b_j` on an ideal basis `b`. -/
noncomputable def unitBasisMatrix {K : Type*} [Field K]
    {𝔞 : Ideal (𝓞 K)} (b : Module.Basis (Fin 2) ℤ 𝔞) (ε : 𝓞 K) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ b.repr ⟨ε * (b i : 𝓞 K), Ideal.mul_mem_left 𝔞 ε (b i).2⟩ j

/-- Rational sign function `ℝ → ℚ` taking value `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at
`0`. -/
noncomputable def realSignRat (x : ℝ) : ℚ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Lang's rational expression `ℒ_K(ι, ε, 𝔞, b) ∈ ℚ` for the partial Dedekind zeta value
`ζ_K(-1, [𝔞]⁻¹)` of a real quadratic field `K` with real embedding `ι : K →+* ℝ`, fundamental
unit `ε ∈ (𝓞 K)ˣ`, nonzero integral ideal `𝔞`, and ordered `ℤ`-basis `b = (r₁, r₂)` of `𝔞`. -/
noncomputable def langPartialZetaFormula (K : Type*) [Field K] [NumberField K]
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) : ℚ :=
  let M := unitBasisMatrix b (ε : 𝓞 K)
  let a := M 0 0
  let c := M 1 0
  let d := M 1 1
  (realSignRat (ι (quadraticBasisDelta K b)) *
      Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
      (360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * (c : ℚ) ^ 3)) *
    (((a : ℚ) + (d : ℚ)) ^ 3 - 6 * ((a : ℚ) + (d : ℚ)) * (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) -
      240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * apostolCarlitzDedekindSum 1 3 a c +
      180 * (a : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * apostolCarlitzDedekindSum 2 2 a c -
      240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * apostolCarlitzDedekindSum 1 3 d c +
      180 * (d : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * apostolCarlitzDedekindSum 2 2 d c)

/-- **Lang's real quadratic partial zeta formula at `s = -1`** (H. Lang, *J. Reine Angew. Math.*
**233** (1968), 123–175, Satz on p. 159): for every real quadratic number field `K`, real embedding
`ι : K →+* ℝ`, fundamental unit `ε ∈ (𝓞 K)ˣ` generating `(𝓞 K)ˣ` modulo torsion with `1 < |ι ε|`,
ideal class `A ∈ ClassGroup (𝓞 K)`, nonzero integral ideal `𝔞` with `[𝔞] = A⁻¹`, and ordered
`ℤ`-basis `b = (r₁, r₂)` of `𝔞`, the meromorphically continued partial Dedekind zeta value
`ζ_K(-1, A)` equals `langPartialZetaFormula K ι ε 𝔞 b`. -/
@[eval_problem]
theorem partialDedekindZetaC_neg_one_eq_lang
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_gt : 1 < |ι ((ε : 𝓞 K) : K)|)
    (A : ClassGroup (𝓞 K)) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    partialDedekindZetaC K A (-1) = (langPartialZetaFormula K ι ε 𝔞 b : ℂ) := by
  sorry

end LeanEval.NumberTheory.LangRealQuadraticPartialZeta
