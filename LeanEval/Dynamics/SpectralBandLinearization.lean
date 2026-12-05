import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Module.Complexification
import EvalTools.Markers

/-!
# Equivariant Banach-Space Spectral-Band Smooth and Hölder Linearization

Standalone formalization of the equivariant Banach-space spectral-band linearization theorem for
global `C^{1,1}` perturbations of hyperbolic continuous linear equivalences on real Banach spaces,
unifying the smooth (`C^1`) and simultaneously differentiable-at-`0` / locally Hölder linearization
results of Rodrigues–Solà-Morales (2004), Zhang–Zhang–Jarczyk (2014), and
Dragičević–Zhang–Zhang (2019, 2020).

## Main declarations

* `complexModulusSpectrum`: the modulus spectrum `{‖z‖ : z ∈ σ_ℂ(L_ℂ)}` of the complexification
  `L.complexify` of a bounded real linear operator `L : Y →L[ℝ] Y` (using
  `TauCeti.Analysis.Normed.Module.Complexification`).
* `IsSpectralBandFamily`: hyperbolic ordered decomposition of the modulus spectrum into closed
  intervals `0 < a_0 ≤ b_0 < ⋯ < a_{k-1} ≤ b_{k-1} < 1 < a_k ≤ b_k < ⋯ < a_{r-1} ≤ b_{r-1}`.
* `HasNarrowSpectralBands`: the band-narrowness non-resonance condition `b_i / a_i < b_{k-1}⁻¹`
  for contractive bands (`i < k`) and `b_j / a_j < a_k` for expansive bands (`k ≤ j`).
* `spectralHolderBound`: the critical regularity exponent
  `min ((log a_k - log b_{k-1}) / log b_{r-1}) ((log a_k - log b_{k-1}) / log (a_0⁻¹))`.
* `banach_spectral_band_linearization`: the main challenge theorem.
-/

namespace LeanEval.Dynamics.SpectralBandLinearization

open Asymptotics Function Set
open scoped Topology

/-- Modulus spectrum `{‖z‖ : z ∈ σ_ℂ(L_ℂ)} ⊆ ℝ` of the complexification of `L : Y →L[ℝ] Y`. -/
def complexModulusSpectrum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y →L[ℝ] Y) : Set ℝ :=
  {r : ℝ | ∃ z ∈ spectrum ℂ L.complexify, ‖z‖ = r}

/-- Hyperbolic ordered spectral band family
`0 < a_0 ≤ b_0 < ⋯ < a_{k-1} ≤ b_{k-1} < 1 < a_k ≤ b_k < ⋯ < a_{r-1} ≤ b_{r-1}`
with `1 ≤ k < r`. -/
def IsSpectralBandFamily (r k : ℕ) (a b : Fin r → ℝ) : Prop :=
  ∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
    0 < a ⟨0, by omega⟩ ∧
    (∀ i : Fin r, a i ≤ b i) ∧
    (∀ i j : Fin r, i < j → b i < a j) ∧
    b ⟨k - 1, by omega⟩ < 1 ∧
    1 < a ⟨k, hk_lt⟩

/-- Band-narrowness non-resonance condition `b_i / a_i < b_{k-1}⁻¹` for contractive bands
`i < k` and `b_j / a_j < a_k` for expansive bands `k ≤ j`. -/
def HasNarrowSpectralBands (r k : ℕ) (a b : Fin r → ℝ) : Prop :=
  ∃ (hk_pos : 1 ≤ k) (hk_lt : k < r),
    (∀ i : Fin r, i.val < k → b i / a i < (b ⟨k - 1, by omega⟩)⁻¹) ∧
    (∀ j : Fin r, k ≤ j.val → b j / a j < a ⟨k, hk_lt⟩)

/-- Critical upper bound
`min ((log a_k - log b_{k-1}) / log b_{r-1}, (log a_k - log b_{k-1}) / log (a_0⁻¹))`
for the Hölder linearization exponent; when strictly greater than `1`, it encodes the center
spectral gap condition yielding global `C^1` linearization. -/
noncomputable def spectralHolderBound (r k : ℕ) (hk_pos : 1 ≤ k) (hk_lt : k < r)
    (a b : Fin r → ℝ) : ℝ :=
  min ((Real.log (a ⟨k, hk_lt⟩) - Real.log (b ⟨k - 1, by omega⟩)) /
      Real.log (b ⟨r - 1, by omega⟩))
    ((Real.log (a ⟨k, hk_lt⟩) - Real.log (b ⟨k - 1, by omega⟩)) /
      Real.log (a ⟨0, by omega⟩)⁻¹)

/-- **Equivariant Banach-Space Spectral-Band Smooth and Hölder Linearization**
(Zhang–Zhang–Jarczyk, *Math. Ann.* 358 (2014), 69–113, Theorem 1,
DOI `10.1007/s00208-013-0954-x`; Rodrigues–Solà-Morales, *J. Dynam. Differential Equations* 16
(2004), 767–793, DOI `10.1007/s10884-004-6116-9`; Dragičević–Zhang–Zhang, *Math. Z.* 292 (2019),
1175–1193, Theorem 2 and Appendix, DOI `10.1007/s00209-018-2134-x`; Dragičević–Zhang–Zhang,
*Proc. London Math. Soc.* 121 (2020), 32–50, Lemma 4, DOI `10.1112/plms.12315`):

Let `A : Y ≃L[ℝ] Y` be a continuous linear equivalence on a real Banach space `Y` whose
complexification modulus spectrum decomposes into ordered hyperbolic spectral bands
`⋃ i : Fin r, [a i, b i]` (`1 ≤ k < r`) satisfying the narrow-band condition
`HasNarrowSpectralBands r k a b`, and let `P : ℐ → (Y →L[ℝ] Y)` be a family of contractive linear
projections (`IsIdempotentElem (P i)` and `‖P i‖ ≤ 1`) intertwined by `A` along a bijection
`σ : ℐ ≃ ℐ` (`A ∘ P i = P (σ i) ∘ A`). For every `0 < α₁ ≤ 1` with
`α₁ < spectralHolderBound r k hk_pos hk_lt a b` and every `L > 0`, there exists `η₀ > 0` such that
every global `C^{1,1}` perturbation `g : Y → Y` vanishing to first order at `0` with
`‖fderiv ℝ g x‖ ≤ η ≤ η₀`, `L`-Lipschitz Fréchet derivative, and `g ∘ P i = P (σ i) ∘ g` admits a
global `P`-equivariant homeomorphism `Φ : Y ≃ₜ Y` conjugating `A + g` to `A` that is simultaneously
tangent to the identity at `0` to order `1 + ϱ` (`ϱ ∈ (0, 1)`), locally `α₁`-Hölder continuous on
the closed ball of radius `ρ` around `0`, and a global `C^1` diffeomorphism whenever
`1 < spectralHolderBound r k hk_pos hk_lt a b`. -/
@[eval_problem]
theorem banach_spectral_band_linearization
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : Y ≃L[ℝ] Y)
    {ℐ : Type*} (σ : ℐ ≃ ℐ) (P : ℐ → (Y →L[ℝ] Y))
    (hP_idem : ∀ i : ℐ, IsIdempotentElem (P i))
    (hP_norm : ∀ i : ℐ, ‖P i‖ ≤ 1)
    (hP_comm : ∀ i : ℐ, (A : Y →L[ℝ] Y).comp (P i) = (P (σ i)).comp (A : Y →L[ℝ] Y))
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : complexModulusSpectrum (A : Y →L[ℝ] Y) = ⋃ i : Fin r, Set.Icc (a i) (b i))
    {α₁ : ℝ} (hα₁_pos : 0 < α₁) (hα₁_le_one : α₁ ≤ 1)
    (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a b)
    {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {g : Y → Y},
      0 < η → η ≤ η₀ → ContDiff ℝ 1 g → g 0 = 0 → fderiv ℝ g 0 = 0 →
      (∀ x : Y, ‖fderiv ℝ g x‖ ≤ η) →
      (∀ x y : Y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x - y‖) →
      (∀ (i : ℐ) (x : Y), g (P i x) = P (σ i) (g x)) →
      ∃ ϱ ∈ Set.Ioo (0 : ℝ) 1, ∃ L_hol > 0, ∃ ρ > 0,
        ∃ Φ : Y ≃ₜ Y,
          (∀ (i : ℐ) (x : Y), Φ (P i x) = P i (Φ x)) ∧
          Semiconj Φ (fun x ↦ A x + g x) A ∧
          ((fun x : Y ↦ max ‖Φ x - x‖ ‖Φ.symm x - x‖) =o[𝓝 0]
            (fun x : Y ↦ ‖x‖ ^ (1 + ϱ))) ∧
          (∀ x y : Y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
            max ‖Φ x - Φ y‖ ‖Φ.symm x - Φ.symm y‖ ≤ L_hol * ‖x - y‖ ^ α₁) ∧
          (1 < spectralHolderBound r k hk_pos hk_lt a b →
            ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Φ.symm) := by
  sorry

end LeanEval.Dynamics.SpectralBandLinearization
