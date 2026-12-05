import Mathlib
import EvalTools.Markers

/-!
# The Minkowski–Hajós Theorem for Lattice Hypercube Tilings

This file formalizes the Minkowski–Hajós theorem on lattice hypercube tilings of `ℝⁿ`
(conjectured by H. Minkowski, *Diophantische Approximationen*, Teubner, 1907, p. 28; proved
in full generality by G. Hajós, *Über einfache und mehrfache Bedeckung des n-dimensionalen
Raumes mit einem Würfelgitter*, Mathematische Zeitschrift 47 (1942), 427–467, Satz 9): in
every positive dimension `n ≥ 1`, every lattice hypercube tiling of `Fin n → ℝ` whose tiles
all have the same side length `r` contains two distinct tiles sharing a full
`(n - 1)`-dimensional facet.
-/

noncomputable section

namespace LeanEval.Geometry.MinkowskiHajos

open MeasureTheory Set
open scoped Matrix Pointwise

/-- The closed axis-aligned hypercube in `Fin n → ℝ` with center `c` and side length `r`. -/
def closedHypercube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (c i - r / 2) (c i + r / 2)

/-- Two axis-aligned hypercubes *share a full facet* when `r₁ = r₂`, their centers differ by
`r₁` in one coordinate, and they agree in all remaining coordinates. -/
def HypercubesShareFullFacet {n : ℕ} (c₁ : Fin n → ℝ) (r₁ : ℝ) (c₂ : Fin n → ℝ) (r₂ : ℝ) : Prop :=
  r₁ = r₂ ∧ ∃ i : Fin n, |c₁ i - c₂ i| = r₁ ∧ ∀ j ≠ i, c₁ j = c₂ j

/-- A collection `𝒯` of `(center, side)` pairs is an *axis-aligned hypercube tiling* of
`Fin n → ℝ` if every tile has positive side length, the closed hypercubes cover `Fin n → ℝ`,
and distinct tiles intersect in a set of Lebesgue measure zero. -/
def IsHypercubeTiling {n : ℕ} (𝒯 : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  (∀ t ∈ 𝒯, 0 < t.2) ∧
  (⋃ t ∈ 𝒯, closedHypercube t.1 t.2) = Set.univ ∧
  ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ →
    volume (closedHypercube t₁.1 t₁.2 ∩ closedHypercube t₂.1 t₂.2) = 0

/-- The additive subgroup `B ℤⁿ = { B *ᵥ z | z : Fin n → ℤ }` of `Fin n → ℝ`. -/
def matrixLattice {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : AddSubgroup (Fin n → ℝ) where
  carrier := Set.range fun z : Fin n → ℤ ↦ B *ᵥ fun i ↦ (z i : ℝ)
  add_mem' := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    refine ⟨z₁ + z₂, ?_⟩
    dsimp only
    rw [show (fun i ↦ (((z₁ + z₂) i : ℤ) : ℝ)) = (fun i ↦ (z₁ i : ℝ)) + fun i ↦ (z₂ i : ℝ) by
      ext i; simp, Matrix.mulVec_add]
  zero_mem' := ⟨0, by
    dsimp only
    rw [show (fun i : Fin n ↦ (((0 : Fin n → ℤ) i : ℤ) : ℝ)) = 0 by ext i; simp,
      Matrix.mulVec_zero]⟩
  neg_mem' := by
    rintro _ ⟨z, rfl⟩
    refine ⟨-z, ?_⟩
    dsimp only
    rw [show (fun i ↦ (((-z) i : ℤ) : ℝ)) = -(fun i ↦ (z i : ℝ)) by ext i; simp,
      Matrix.mulVec_neg]

/-- A hypercube tiling `𝒯` is a *lattice hypercube tiling* if there exists a nonsingular matrix
`B` (`B.det ≠ 0`) such that for every side length `r`, the centers of tiles of side `r` are
either empty or a single translate of `matrixLattice B`. -/
def IsLatticeHypercubeTiling {n : ℕ} (𝒯 : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  IsHypercubeTiling 𝒯 ∧
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧
      ∀ r : ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} = ∅ ∨
        ∃ c₀ : Fin n → ℝ, {c : Fin n → ℝ | (c, r) ∈ 𝒯} =
          c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ))

/-- **The Minkowski–Hajós theorem** (Minkowski 1907; Hajós 1942): in every positive dimension
`n ≥ 1`, every lattice hypercube tiling of `Fin n → ℝ` whose tiles all have the same side
length `r` contains two distinct tiles sharing a full facet. -/
@[eval_problem]
theorem minkowski_hajos {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    {𝒯 : Set ((Fin n → ℝ) × ℝ)} (hlat : IsLatticeHypercubeTiling 𝒯)
    (hsides : ∀ t ∈ 𝒯, t.2 = r) :
    ∃ t₁ ∈ 𝒯, ∃ t₂ ∈ 𝒯, t₁ ≠ t₂ ∧ HypercubesShareFullFacet t₁.1 t₁.2 t₂.1 t₂.2 := by
  sorry

end LeanEval.Geometry.MinkowskiHajos

end
