import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicTopology.UniversalCover.Basic
import TauCeti.KnotTheory.SmoothCircle
import EvalTools.Markers

/-!
# Papakyriakopoulos's Asphericity of Knots

For every smooth knot `K : S¹ ↪ S³`, the knot complement `S³ \ K(S¹)` is aspherical — indeed, its
universal covering space is contractible.

This result was proved by C. D. Papakyriakopoulos in *On Dehn's lemma and the asphericity of
knots*, Annals of Mathematics (2) 66 (1957), no. 1, 1–26 (DOI: `10.2307/1970113`). Using his Sphere
Theorem together with Alexander's theorem on embedded 2-spheres in `S³`, Papakyriakopoulos showed
that `π₂(S³ \ K(S¹)) = 0`; the Hurewicz theorem and vanishing of homology in dimensions `≥ 3` for
the non-compact orientable 3-manifold universal cover then give `πₙ(S³ \ K(S¹)) = 0` for all
`n ≥ 2`, and Whitehead's theorem (as the knot complement deformation retracts onto the compact
smooth 3-manifold exterior, which has the homotopy type of a finite CW complex) upgrades weak
contractibility of the universal cover to actual contractibility.

We reuse the canonical TauCeti definitions directly:
* `TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)` for a smooth
  embedding of `Circle` into the unit 3-sphere `S³ ⊂ ℝ⁴`;
* `TauCeti.UniversalCover x₀` for the universal covering space of the complement `(range K)ᶜ`
  based at `x₀` (which is a genuine simply connected covering space since `(range K)ᶜ` is a
  connected open 3-manifold, hence path-connected, locally path-connected, and semilocally simply
  connected).
-/

namespace LeanEval.KnotTheory.PapakyriakopoulosAsphericity

open Metric Set TauCeti
open scoped Manifold

/-- **Papakyriakopoulos's Asphericity of Knots** (C. D. Papakyriakopoulos, *On Dehn's lemma and
the asphericity of knots*, Ann. of Math. (2) 66 (1957), no. 1, 1–26, DOI: `10.2307/1970113`;
combined with Whitehead's theorem for smooth manifolds): for every smooth knot `K : S¹ ↪ S³` and
every basepoint `x₀ ∈ S³ \ K(S¹)`, the universal covering space of `S³ \ K(S¹)` is contractible. -/
@[eval_problem]
theorem papakyriakopoulos_knot_asphericity
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ContractibleSpace (UniversalCover x₀) := by
  sorry

end LeanEval.KnotTheory.PapakyriakopoulosAsphericity
