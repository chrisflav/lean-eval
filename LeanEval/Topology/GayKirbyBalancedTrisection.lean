import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.LowDimTopology.Handlebody.Basic
import EvalTools.Markers

/-!
# Gay–Kirby Balanced Trisection Existence Theorem

Every closed, connected, orientable smooth (`C^∞`) `4`-manifold `X` admits a balanced
`(g; k, k, k)`-trisection with `k ≤ g`.

This is Theorem 1 of D. Gay and R. Kirby, *Trisecting 4-manifolds*, *Geom. Topol.* **20** (2016),
no. 6, 3097–3132. A trisection decomposes `X` into three `4`-dimensional `1`-handlebodies
`X₀, X₁, X₂` (`♮^k (S¹ × B³)`) with pairwise disjoint interiors, such that each pairwise
intersection `Xᵢ ∩ Xⱼ` (`i ≠ j`) is a `3`-dimensional handlebody of genus `g`, and the triple
intersection `X₀ ∩ X₁ ∩ X₂` is a closed orientable surface of genus `g` splitting each
`∂Xᵢ ≅ #^k (S¹ × S²)` into a genus-`g` Heegaard splitting.

This file reuses `TauCeti.Orientable` and `TauCeti.handlebody` directly from TauCeti, together
with Mathlib's smooth manifold API (`ChartedSpace`, `IsManifold`, `𝓡 4`), introducing only the
standard `4`-dimensional `1`-handlebody model `fourDimOneHandlebody` and the structure
`GayKirbyTrisection`.

## References

* D. Gay and R. Kirby, *Trisecting 4-manifolds*, *Geom. Topol.* **20** (2016), no. 6, 3097–3132,
  Theorem 1, `doi:10.2140/gt.2016.20.3097`.
-/

namespace LeanEval.Topology.GayKirbyBalancedTrisection

open scoped ContDiff Manifold

universe u

/-- The standard `4`-dimensional orientable `1`-handlebody `♮^k (S¹ × B³)`, modeled inside
`(ℂ × ℝ) × ℝ` as `TauCeti.handlebody k ×ˢ Set.Icc (-1) 1`. -/
noncomputable def fourDimOneHandlebody (k : ℕ) : Set ((ℂ × ℝ) × ℝ) :=
  TauCeti.handlebody k ×ˢ Set.Icc (-1) 1

/-- **Gay–Kirby `(g; k₁, k₂, k₃)`-trisection** of a topological space `X` (Gay and Kirby 2016,
*Geom. Topol.* **20**, Definition 1): a cover `X = X₀ ∪ X₁ ∪ X₂` by three subspaces with pairwise
disjoint interiors such that each sector `Xᵢ` is homeomorphic to `fourDimOneHandlebody kᵢ`, each
pairwise intersection `Xᵢ ∩ Xⱼ` (`i ≠ j`) is homeomorphic to the genus-`g` `3`-dimensional
handlebody `TauCeti.handlebody g`, and the triple intersection `X₀ ∩ X₁ ∩ X₂` is homeomorphic to
the closed genus-`g` central surface `frontier (TauCeti.handlebody g)`. -/
structure GayKirbyTrisection (X : Type u) [TopologicalSpace X] (g k₁ k₂ k₃ : ℕ) where
  /-- The three `4`-dimensional sectors `X₀, X₁, X₂ ⊆ X`. -/
  sector : Fin 3 → Set X
  /-- The three sectors cover `X`. -/
  iUnion_sector : (⋃ i : Fin 3, sector i) = Set.univ
  /-- Distinct sectors have disjoint open interiors in `X`. -/
  pairwise_disjoint_interior :
    Pairwise fun i j ↦ Disjoint (interior (sector i)) (interior (sector j))
  /-- Each sector `Xᵢ` is homeomorphic to the `4`-dimensional `1`-handlebody of genus `kᵢ`. -/
  sector_homeomorph : ∀ i : Fin 3,
    Nonempty (↥(sector i) ≃ₜ fourDimOneHandlebody (![k₁, k₂, k₃] i))
  /-- Each off-diagonal intersection `Xᵢ ∩ Xⱼ` is homeomorphic to `TauCeti.handlebody g`. -/
  inter_homeomorph : ∀ i j : Fin 3, i ≠ j →
    Nonempty (↥(sector i ∩ sector j) ≃ₜ TauCeti.handlebody g)
  /-- The triple intersection `X₀ ∩ X₁ ∩ X₂` is homeomorphic to the closed genus-`g` surface
  `frontier (TauCeti.handlebody g)`. -/
  central_homeomorph :
    Nonempty (↥(sector 0 ∩ sector 1 ∩ sector 2) ≃ₜ frontier (TauCeti.handlebody g))

/-- **Gay–Kirby Balanced Trisection Existence Theorem** (D. Gay and R. Kirby, *Trisecting
4-manifolds*, *Geom. Topol.* **20** (2016), no. 6, 3097–3132, Theorem 1,
`doi:10.2140/gt.2016.20.3097`): every closed, connected, orientable smooth `4`-manifold `X`
admits a balanced `(g; k, k, k)`-trisection with `k ≤ g`. -/
@[eval_problem]
theorem gay_kirby_balanced_trisection_existence
    (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    [TauCeti.Orientable (𝓡 4) X] :
    ∃ g k : ℕ, k ≤ g ∧ Nonempty (GayKirbyTrisection X g k k k) := by
  sorry

end LeanEval.Topology.GayKirbyBalancedTrisection
