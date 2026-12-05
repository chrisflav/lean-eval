import Mathlib.GroupTheory.PresentedGroup
import TauCeti.KnotTheory.KnotGroup
import TauCeti.KnotTheory.Slice.Basic
import EvalTools.Markers

/-!
# Casson–Gordon Slice Obstruction for Twist Knots

Among all twist knots `K_k` (`k : ℕ`, the two-bridge knots `S(4k + 1, 2k + 1)` of determinant
`4k + 1`, with Alexander polynomial `k t² - (2k + 1) t + k`), the only topologically (or smoothly)
slice knots are the unknot (`k = 0`) and the stevedore knot `6₁` (`k = 2`).

Equivalently, by Whitten's rigidity of prime knot groups and Gordon–Luecke's knot complement
theorem, if a smooth knot `K : S¹ ↪ S³` is topologically slice (`TauCeti.IsTopologicallySlice K`)
and its knot group `π₁(S³ \ K(S¹), x₀)` is isomorphic to the Schubert two-bridge knot group
`TwoBridgeGroup (2 * k + 1) (4 * k + 1)`, then `k = 0` or `k = 2`.

All geometric and knot-theoretic definitions are reused directly from TauCeti:
* `TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)` for a smooth
  (`C^∞`) embedding of `Circle` into the unit 3-sphere `S³ ⊂ ℝ⁴`;
* `TauCeti.SmoothCircleEmbedding.KnotGroup` for the fundamental group of `S³ \ K(S¹)`;
* `TauCeti.IsTopologicallySlice` for the existence of a properly embedded, locally flat
  topological `2`-disc in the closed `4`-ball `D⁴` restricting to `K` on the boundary circle.

Locally we define only the standard Schubert two-bridge knot group presentation
`TwoBridgeGroup q p = ⟨a, b | w a = b w⟩` on top of Mathlib's `PresentedGroup` and `FreeGroup`,
where `w = a^{ε₁} b^{ε₂} ⋯ b^{ε_{p-1}}` with `εᵢ = (-1)^⌊i q / p⌋`. For
`(q, p) = (2k + 1, 4k + 1)`, the Schubert word simplifies to `w = (a b⁻¹ a⁻¹ b)^k`, giving the
classical two-bridge presentation of the `k`-twist knot (`k = 0`: unknot `0₁`; `k = 1`:
figure-eight knot `4₁`; `k = 2`: stevedore knot `6₁`; `k = 6`: the first algebraically slice
non-slice twist knot, with `Δ(-1) = 25 = 5²`).

## References

* A. J. Casson and C. McA. Gordon, *On slice knots in dimension three*, in *Algebraic and
  Geometric Topology* (Proc. Sympos. Pure Math., Vol. XXXII, Part 2), American Mathematical
  Society (1978), 39–53, Theorem 3, DOI: `10.1090/pspum/032.2/520521`.
* A. J. Casson and C. McA. Gordon, *Cobordism of classical knots*, in *À la recherche de la
  topologie perdue* (eds. L. Guillou and A. Marin), Progress in Mathematics **62**, Birkhäuser
  (1986), 181–199, Theorem 2, ISBN: `0-8176-3329-5`.
* W. Whitten, *Knot complements and groups*, Topology **26** (1987), no. 1, 41–44,
  DOI: `10.1016/0040-9383(87)90019-X`.
* C. McA. Gordon and J. Luecke, *Knots are determined by their complements*, J. Amer. Math.
  Soc. **2** (1989), no. 2, 371–415, DOI: `10.1090/S0894-0347-1989-0965210-7`.
* M. H. Freedman and F. Quinn, *Topology of 4-Manifolds*, Princeton Mathematical Series **39**,
  Princeton University Press (1990), Section 11.7, DOI: `10.1515/9781400861064`,
  ISBN: `0-691-08577-3`.
-/

namespace LeanEval.KnotTheory.CassonGordonTwistKnotSlice

open Metric Set TauCeti
open scoped EuclideanSpace Manifold

/-- The `i`-th Schubert sign exponent `εᵢ(q, p) = (-1)^⌊i q / p⌋`. -/
def schubertExp (q p i : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((i * q) / p)

/-- The `i`-th letter of the Schubert word: `a^{εᵢ}` for odd `i` and `b^{εᵢ}` for even `i`, in
the free group on two generators `0` (`a`) and `1` (`b`). -/
def schubertLetter (q p i : ℕ) : FreeGroup (Fin 2) :=
  (if Odd i then FreeGroup.of (0 : Fin 2) else FreeGroup.of (1 : Fin 2)) ^ schubertExp q p i

/-- The Schubert word `w = a^{ε₁} b^{ε₂} ⋯ a^{ε_{p-2}} b^{ε_{p-1}} ∈ F₂`. -/
def schubertWord (q p : ℕ) : FreeGroup (Fin 2) :=
  ((List.range' 1 (p - 1)).map (schubertLetter q p)).prod

/-- The defining relator `w a (b w)⁻¹ ∈ F₂` of the two-bridge knot group `G(q, p)`. -/
def schubertRel (q p : ℕ) : FreeGroup (Fin 2) :=
  schubertWord q p * FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2) * schubertWord q p)⁻¹

/-- The Schubert two-bridge knot group `G(q, p) = ⟨a, b | w a = b w⟩`, presented as the quotient
of the free group `F₂` by the single Schubert relator `schubertRel q p`. -/
abbrev TwoBridgeGroup (q p : ℕ) : Type :=
  PresentedGroup ({schubertRel q p} : Set (FreeGroup (Fin 2)))

/-- **Casson–Gordon Twist-Knot Slice Obstruction** (A. J. Casson and C. McA. Gordon, *On slice
knots in dimension three*, Proc. Sympos. Pure Math. 32 (1978), 39–53, Theorem 3; *Cobordism of
classical knots*, Progress in Math. 62, Birkhäuser, 1986, 181–199, Theorem 2; extended to locally
flat topological slice discs via Freedman–Quinn 1990; combined with Whitten 1987 and
Gordon–Luecke 1989): if a smooth knot `K : S¹ ↪ S³` is topologically slice and its knot group
`K.KnotGroup x₀` is isomorphic to the `k`-twist two-bridge knot group
`TwoBridgeGroup (2 * k + 1) (4 * k + 1)`, then `k = 0` (the unknot) or `k = 2` (the stevedore
knot `6₁`). -/
@[eval_problem]
theorem casson_gordon_slice_obstruction
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (k : ℕ)
    (hSlice : IsTopologicallySlice K)
    (hGrp : Nonempty (K.KnotGroup x₀ ≃* TwoBridgeGroup (2 * k + 1) (4 * k + 1))) :
    k = 0 ∨ k = 2 := by
  sorry

end LeanEval.KnotTheory.CassonGordonTwistKnotSlice
