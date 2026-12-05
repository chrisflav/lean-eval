import EvalTools.Markers
import Mathlib.RingTheory.Algebraic.Defs
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Zeta
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.Fields
import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField

namespace LeanEval.NumberTheory.WeierstrassMockModularCorrection

/-!
# Pole-Canceling Modular Functions for Weierstrass Mock Modular Forms

For a normalized weight-`2` newform `f ∈ S₂(Γ₀(N))` with trivial nebentypus and rational Fourier
coefficients, and a positively oriented period lattice `L ⊂ ℂ` containing the closed-loop Eichler
periods of `f`, the holomorphic part `Z_f^+(τ) = ζ_L(ℰ_f(τ)) - S(L) ℰ_f(τ)` of Eisenstein's
completed Weierstrass `ζ*`-function pulled back along the Eichler integral `ℰ_f` is meromorphic on
`ℍ` with poles precisely where `ℰ_f(τ) ∈ L`. By Theorem 1.1 of Alfes–Griffin–Ono–Rolen (2015),
there exists a meromorphic modular function `M` on `X₀(N)` whose Laurent `q`-expansion at `∞` has
algebraic coefficients over `ℚ` such that `Z_f^+ - M` extends holomorphically to all of `ℍ`.

## Main definitions

* `orientedArea`: the oriented fundamental-domain area `Im (conj ω₂ * ω₁)` of a period pair
  `L = (ω₁, ω₂)`.
* `eisensteinS`: Eisenstein's constant `S(L)` governing the `ℂ`-linear holomorphic term in
  Eisenstein's lattice-periodic completed Weierstrass `ζ*`-function
  `ζ*_L(z) = ζ_L(z) - S(L) z - (π / Area(L)) z̄`.

## Main results

* `exists_meromorphic_weierstrass_correction`: existence of an algebraic-`q`-coefficient
  meromorphic modular function `M` on `X₀(N)` canceling all upper-half-plane poles of
  `ζ_L(ℰ_f(τ)) - S(L) ℰ_f(τ)`.

## References

* C. Alfes, M. Griffin, K. Ono, and L. Rolen, *Weierstrass mock modular forms and elliptic curves*,
  Res. Number Theory **1** (2015), Paper No. 24, doi:10.1007/s40993-015-0026-2.
-/

open UpperHalfPlane
open scoped Manifold MatrixGroups OnePoint

/-- The oriented fundamental-domain area `Im (conj ω₂ * ω₁)` of a period pair `L = (ω₁, ω₂)`.
When `L = (τ, 1)` for `τ ∈ ℍ`, this equals `Im τ > 0`. -/
def orientedArea (L : PeriodPair) : ℝ :=
  (star L.ω₂ * L.ω₁).im

/-- Eisenstein's constant `S(L)` associated with a period pair `L = (ω₁, ω₂)`, governing the
`ℂ`-linear holomorphic term in Eisenstein's lattice-periodic completed Weierstrass `ζ*`-function
`ζ*_L(z) = ζ_L(z) - S(L) z - (π / Area(L)) z̄`. -/
noncomputable def eisensteinS (L : PeriodPair) : ℂ :=
  L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ / L.ω₂ -
    (Real.pi : ℂ) * star L.ω₂ / (L.ω₂ * (orientedArea L : ℂ))

/-- **Existence of the pole-canceling modular function for Weierstrass mock modular forms**
(Alfes–Griffin–Ono–Rolen 2015, *Res. Number Theory* **1**, Paper No. 24, Theorem 1.1): for every
positive level `N ≥ 1`, every normalized weight-`2` newform `f ∈ S₂(Γ₀(N))` with trivial nebentypus
(`f.χ = 1`) and rational Fourier coefficients (`TauCeti.CoefficientField f = ⊥`), and every
positively oriented period lattice `L ⊂ ℂ` containing the closed-loop Eichler periods of `f`, there
exists a meromorphic modular function `M` on `X₀(N)` whose Laurent `q`-expansion at `∞` has
algebraic coefficients over `ℚ` and such that `ζ_L(ℰ_f(τ)) - S(L) ℰ_f(τ) - M(τ)` extends
holomorphically to all of `ℍ`. -/
@[eval_problem]
theorem exists_meromorphic_weierstrass_correction {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (hχ : f.χ = 1) (hcoeff : TauCeti.CoefficientField f = ⊥)
    (L : PeriodPair) (hL : 0 < orientedArea L)
    (hper : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ,
      TauCeti.eichlerIntegral 1 1 f.toCuspForm (γ • τ) -
        TauCeti.eichlerIntegral 1 1 f.toCuspForm τ ∈ L.lattice) :
    ∃ M : TauCeti.RiemannSurface.MeromorphicFunction
        ((CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient,
      (∀ n : ℤ, IsAlgebraic ℚ
        ((Subgroup.CompactifiedQuotient.laurentQExpansion
          (TauCeti.cuspDatumGamma0 N 1) M).coeff n)) ∧
      (∃ H_hol : ℍ → ℂ, MDiff H_hol ∧
        ∀ τ : ℍ, TauCeti.eichlerIntegral 1 1 f.toCuspForm τ ∉ L.lattice →
          M (.ofQuotient (Quotient.mk _ τ)) ≠ ∞ ∧
          H_hol τ = L.weierstrassZeta (TauCeti.eichlerIntegral 1 1 f.toCuspForm τ) -
            eisensteinS L * TauCeti.eichlerIntegral 1 1 f.toCuspForm τ -
            M.finitePart (.ofQuotient (Quotient.mk _ τ))) := by
  sorry

end LeanEval.NumberTheory.WeierstrassMockModularCorrection
