import TauCeti.KnotTheory.Slice.Freedman
import EvalTools.Markers

/-!
# Freedman's Theorem on Topological Sliceness of Alexander-Polynomial-One Knots

Every smooth knot `K : S¹ ↪ S³` whose Alexander polynomial is trivial (`Δ_K(t) ≐ 1`) is
topologically slice: it bounds a locally flat embedded closed `2`-disc in the closed `4`-ball `D⁴`.

Following Freedman and Quinn (*Topology of 4-Manifolds*, Theorem 11.7B), the hypothesis is stated
directly in terms of the knot group `π = π₁(S³ \ K(S¹))` without choosing a Seifert surface or
diagram: the commutator subgroup `π' = [π, π]` (which is the kernel of the abelianization
`π → H₁(S³ \ K(S¹); ℤ) ≅ ℤ` and the fundamental group of the infinite cyclic cover `X∞`) is
perfect, `[π', π'] = π'`. Equivalently, the Alexander module `H₁(X∞; ℤ) ≅ π' / π''` vanishes,
which for a knot in `S³` holds if and only if its Alexander polynomial is a unit in `ℤ[t, t⁻¹]`
(Crowell).

All definitions are reused directly from `TauCeti.KnotTheory.Slice.Freedman` (and its imports
`TauCeti.KnotTheory.KnotGroup` and `TauCeti.KnotTheory.Slice.Basic`):

* `TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)` is a bundled
  `C^∞` embedding of the standard unit circle `Circle` into the unit `3`-sphere `S³ ⊂ ℝ⁴`.
* `TauCeti.SmoothCircleEmbedding.HasPerfectCommutatorSubgroup` asserts that at every basepoint
  `x ∈ S³ \ K(S¹)`, the commutator subgroup of `π₁(S³ \ K(S¹), x)` is perfect (`Group.IsPerfect`).
* `TauCeti.IsTopologicallySlice` asserts the existence of a properly embedded, locally flat
  topological `2`-disc `Φ : closedBall (0 : ℂ) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1`
  (with tangential model `EuclideanHalfSpace 2` and complementary model `EuclideanSpace ℝ (Fin 2)`,
  so that `Φ` is locally flat up to the boundary sphere `S³`) restricting to `K` on the boundary
  circle.

The theorem statement is definitionally identical to `TauCeti.FreedmanSliceTheorem`, spelled out
explicitly.

## References

* M. H. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. **17**
  (1982), no. 3, 357–453, DOI: `10.4310/jdg/1214437136`.
* M. H. Freedman, *A surgery sequence in dimension four; the relations with knot concordance*,
  Invent. Math. **68** (1982), no. 2, 195–226, DOI: `10.1007/BF01394055`.
* M. H. Freedman, *The disk theorem for four-dimensional manifolds*, Proc. Internat. Congress of
  Mathematicians (Warsaw, 1983), Vol. 1, PWN (1984), 647–663.
* M. H. Freedman and F. Quinn, *Topology of 4-Manifolds*, Princeton Mathematical Series **39**,
  Princeton University Press (1990), Theorem 11.7B, DOI: `10.1515/9781400861064`,
  ISBN: `0-691-08577-3`.
-/

namespace LeanEval.KnotTheory.FreedmanAlexanderOneSlice

open Metric TauCeti
open scoped EuclideanSpace Manifold

/-- **Freedman's topological sliceness theorem for Alexander-polynomial-one knots**
(M. H. Freedman 1982/1984; M. H. Freedman and F. Quinn, *Topology of 4-Manifolds*, 1990,
Theorem 11.7B): every smooth knot `K : S¹ ↪ S³` whose knot group has perfect commutator subgroup
(`K.HasPerfectCommutatorSubgroup`, equivalently Alexander polynomial `Δ_K(t) ≐ 1`) is
topologically slice (`IsTopologicallySlice K`), i.e., bounds a properly embedded locally flat
topological `2`-disc in the closed `4`-ball `D⁴`. -/
@[eval_problem]
theorem freedman_alexander_one_topologically_slice
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : K.HasPerfectCommutatorSubgroup) :
    IsTopologicallySlice K := by
  sorry

end LeanEval.KnotTheory.FreedmanAlexanderOneSlice
