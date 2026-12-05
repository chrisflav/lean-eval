import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import TauCeti.Geometry.Manifold.Morse.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.SmoothEmbedding.Concordance
import TauCeti.KnotTheory.SmoothCircle
import EvalTools.Markers

/-!
# Gordon's Ribbon Concordance Fundamental-Group Injectivity Theorem

For any smooth ribbon concordance `F` from a knot `K₀` to a knot `K₁` in `S³` (a collared smooth
concordance whose height function `S¹ × ℝ → ℝ` is Morse with no local maxima, i.e., no critical
points of Morse index `2`), the inclusion of the bottom knot complement `S³ \ K₀(S¹)` into the
concordance complement `(S³ × [0, 1]) \ F(S¹ × [0, 1])` induces an injective homomorphism on
fundamental groups.

This result combines:
* C. McA. Gordon, *Ribbon concordance of knots in the 3-sphere*, Mathematische Annalen 257 (1981),
  157–170, Lemma 3.1 (DOI: `10.1007/BF01458281`), which reduces `π₁`-injectivity to residual
  finiteness of the knot group of `K₀` via the Gerstenhaber–Rothaus theorem;
* M. Gerstenhaber and O. S. Rothaus, *The solution of sets of equations in groups*, Proceedings of
  the National Academy of Sciences 48 (1962), 1531–1533 (DOI: `10.1073/pnas.48.9.1531`);
* J. Hempel, *Residual finiteness for 3-manifolds*, in *Combinatorial Group Theory and Topology*,
  Annals of Mathematics Studies 111, Princeton University Press (1987), 379–396
  (DOI: `10.1515/9781400882083-018`), which establishes residual finiteness of all classical knot
  groups (as fundamental groups of Haken 3-manifolds, using Thurston's geometrization theorem).

We reuse canonical Mathlib and TauCeti definitions directly:
* `TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)` for smooth knots
  in `S³ ⊂ ℝ⁴`;
* `TauCeti.SmoothEmbedding.Concordance` for globally collared smooth concordances;
* `TauCeti.IsMorse`, `TauCeti.criticalPoints`, and `TauCeti.manifoldMorseIndex` for the Morse
  condition on the height function;
* Mathlib's `FundamentalGroup.map` for the induced homomorphism on fundamental groups.
-/

namespace LeanEval.KnotTheory.GordonRibbonConcordance

noncomputable section

open Metric Set TauCeti TauCeti.SmoothEmbedding
open scoped ContinuousMap Manifold

variable {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The subset `(S³ × [0, 1]) \ range F` of the ambient closed cylinder `S³ × [0, 1]` complementary
to the image of a smooth concordance `F : Concordance K₀ K₁`. Since `F` is a collared track,
`range F ∩ (S³ × [0, 1]) = F '' (S¹ × [0, 1])`. -/
def concordanceComplSet (F : Concordance K₀ K₁) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval) :=
  {p | (p.1, (p.2 : ℝ)) ∉ Set.range F}

/-- The topological complement `↥(concordanceComplSet F)` of a smooth concordance
`F : Concordance K₀ K₁` inside `S³ × [0, 1]`. -/
abbrev concordanceCompl (F : Concordance K₀ K₁) : Type :=
  ↥(concordanceComplSet F)

/-- A point `(y, 0)` lies in the complement of a collared smooth concordance
`F : Concordance K₀ K₁` if and only if `y ∉ Set.range K₀`. -/
theorem mem_concordanceComplSet_zero_iff (F : Concordance K₀ K₁)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (y, (0 : unitInterval)) ∈ concordanceComplSet F ↔ y ∉ Set.range K₀ := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨x, t⟩, hxt⟩
    have h2 : (F (x, t)).2 = 0 := by simpa using congrArg Prod.snd hxt
    have h0_notMem : (0 : ℝ) ∉ Ioo (0 : ℝ) 1 := by simp
    have ht_ge : 0 ≤ t := by
      by_contra hlt
      rw [not_le] at hlt
      have hlt' := (F.isCollaredTrack.snd_apply_lt_iff x h0_notMem).2 hlt
      exact lt_irrefl (0 : ℝ) (h2 ▸ hlt')
    have ht_le : t ≤ 0 := by
      by_contra hgt
      rw [not_le] at hgt
      have hgt' := (F.isCollaredTrack.lt_snd_apply_iff x h0_notMem).2 hgt
      exact lt_irrefl (0 : ℝ) (h2 ▸ hgt')
    have ht0 : t = 0 := le_antisymm ht_le ht_ge
    subst ht0
    rw [F.apply_zero] at hxt
    exact ⟨x, congrArg Prod.fst hxt⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 0), by simp [F.apply_zero]⟩

/-- The bottom boundary inclusion `(S³ \ K₀(S¹)) ↪ concordanceCompl F` sending `y ↦ (y, 0)`. -/
def concordanceComplInclBottom (F : Concordance K₀ K₁) :
    C(↥((Set.range K₀)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), concordanceCompl F) where
  toFun y := ⟨(y.1, 0), (mem_concordanceComplSet_zero_iff F y.1).2 y.2⟩
  continuous_toFun := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _

/-- The height function `p ↦ (F p).2` on the source cylinder `S¹ × ℝ` of a smooth concordance
`F : Concordance K₀ K₁`. -/
def concordanceHeight (F : Concordance K₀ K₁) (p : Circle × ℝ) : ℝ :=
  (F p).2

/-- A smooth concordance `F : Concordance K₀ K₁` between knots in `S³` is a **ribbon concordance**
(`K₀ ≤_r K₁`, written `K₁ ≥ K₀` in Gordon 1981) if its height function
`concordanceHeight F : S¹ × ℝ → ℝ` is a Morse function (`TauCeti.IsMorse`) with no critical points
of Morse index `2` (equivalently, all critical points have index `0` or `1`, i.e., no local
maxima). -/
def IsRibbonConcordance (F : Concordance K₀ K₁) : Prop :=
  IsMorse ((𝓡 1).prod 𝓘(ℝ)) (concordanceHeight F) ∧
    ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) (concordanceHeight F),
      manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) (concordanceHeight F) p ≠ 2

/-- **Gordon's Ribbon Concordance Injectivity Theorem** (C. McA. Gordon, *Ribbon concordance of
knots in the 3-sphere*, Math. Ann. 257 (1981), 157–170, Lemma 3.1, together with residual
finiteness of classical knot groups, J. Hempel, 1987, and the Gerstenhaber–Rothaus theorem,
M. Gerstenhaber and O. S. Rothaus, Proc. Nat. Acad. Sci. USA 48 (1962), 1531–1533): for any
smooth ribbon concordance `F : Concordance K₀ K₁` between knots in `S³` and any basepoint
`z₀ ∈ S³ \ K₀(S¹)`, the bottom boundary inclusion
`concordanceComplInclBottom F : S³ \ K₀(S¹) ↪ concordanceCompl F` induces an injective homomorphism
on fundamental groups. -/
@[eval_problem]
theorem gordon_ribbonConcordance_pi1_injective
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (F : Concordance K₀ K₁) (hF : IsRibbonConcordance F)
    (z₀ : ↥((Set.range K₀)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Function.Injective (FundamentalGroup.map (concordanceComplInclBottom F) z₀) := by
  sorry

end

end LeanEval.KnotTheory.GordonRibbonConcordance
