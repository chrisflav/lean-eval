import TauCeti.KnotTheory.GaussCode.Grid
import TauCeti.KnotTheory.GaussCode.PDCode.Basic
import TauCeti.KnotTheory.Grid.Homology.HatBigrading
import TauCeti.KnotTheory.Grid.Move.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
import EvalTools.Markers

namespace LeanEval.KnotTheory.OzsvathSzaboAlternatingThinness

/-!
# Ozsváth–Szabó Alternating-Knot Homological Thinness Theorem

Ozsváth and Szabó (2003) proved that the hat version of Heegaard Floer knot homology
$\widehat{HFK}(K)$ of any alternating knot $K$ is homologically $\delta$-thin: its bigraded
groups $\widehat{HFK}_m(K, a)$ are supported on a single diagonal $m - a = c$ (namely
$c = \sigma(K)/2$, determined by the knot signature $\sigma(K)$). Via the combinatorial
identification of knot Floer homology with simply blocked grid homology
(Manolescu–Ozsváth–Szabó–Thurston 2007; Ozsváth–Stipsicz–Szabó 2015), this states that for
every knot grid diagram `G` representing an alternating knot, its simply blocked grid homology
`G-hat(G, i; R)` over any field `R` of characteristic `2` is supported on a single diagonal
`m - a = c` in `(O-Maslov, Alexander)` bidegree `(m, a)`.

All core knot-theoretic and grid-homology objects are taken directly from TauCeti:

* `TauCeti.GridDiagram`, `TauCeti.GridDiagram.IsKnot`, `TauCeti.GridDiagram.MovesTo`:
  toroidal grid diagrams, single-component knot grids, and equivalence under grid moves
  (cyclic permutations, commutations, and stabilizations/destabilizations);
* `TauCeti.GridDiagram.IsKnot.toOddComponentGridDiagram` and
  `TauCeti.OddComponentGridDiagram.bigradedHatHomologyPiece`:
  the `(O-Maslov, Alexander)` bidegree pieces of simply blocked grid homology `G-hat(G, i; R)`;
* `TauCeti.GridDiagram.IsKnot.gaussCode` and `TauCeti.BasedOrientedGaussCode.toOrientedPDCode`:
  the planar oriented PD-code read from the traversal of a knot grid diagram;
* `TauCeti.OrientedPDCode`, `TauCeti.PDCode`, and `TauCeti.OrientedPDCode.ReidemeisterEquiv`:
  oriented planar-diagram codes and Reidemeister equivalence.

Three thin local predicates express alternating PD-codes (`halfEdgeIsOver`, `IsAlternating`) and
homological `δ`-thinness of simply blocked grid homology (`IsHomologicallyThin`).

## References

* P. Ozsváth and Z. Szabó, *Heegaard Floer homology and alternating knots*, Geom. Topol. **7**
  (2003), 225–254, DOI: `10.2140/gt.2003.7.225`.
* C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. **11** (2007), 2339–2412, DOI: `10.2140/gt.2007.11.2339`.
* P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, 2015, Theorem 10.2.1,
  DOI: `10.1090/surv/208`.
-/

/-- Whether half-edge `h` of an unoriented PD-code `D` belongs to the over-strand at its incident
crossing. -/
def halfEdgeIsOver {n : ℕ} (D : TauCeti.PDCode n) (h : Fin (4 * n)) : Bool :=
  let p := (TauCeti.PDCode.crossingSlotEquiv n).symm (D.halfEdge.symm h)
  D.isOver p.1 p.2

/-- An unoriented PD-code `D` is **alternating** if every arc joins an over-strand half-edge to an
under-strand half-edge. -/
def IsAlternating {n : ℕ} (D : TauCeti.PDCode n) : Prop :=
  ∀ h : Fin (4 * n), halfEdgeIsOver D (D.edgePair.val h) = !halfEdgeIsOver D h

/-- A knot grid diagram `G` is **homologically `δ`-thin** at blocked column `i` over a field `R`
of characteristic `2` if its simply blocked grid homology `G-hat(G, i; R)` is supported on a single
diagonal `m - a = c` in `(O-Maslov, Alexander)` bidegree `(m, a)`. -/
def IsHomologicallyThin {n : ℕ} {G : TauCeti.GridDiagram n} (hG : G.IsKnot)
    (R : Type*) [Field R] [CharP R 2] (i : Fin n) : Prop :=
  ∃ c : ℤ, ∀ m a : ℤ,
    hG.toOddComponentGridDiagram.bigradedHatHomologyPiece R i (m, a) ≠ ⊥ → m - a = c

/-- **Ozsváth–Szabó Alternating-Knot Homological Thinness Theorem (2003)** (Ozsváth and Szabó,
*Geom. Topol.* 7 (2003), 225–254, Theorem 1.3; combinatorial grid-homology formulation via
Manolescu–Ozsváth–Szabó–Thurston, *Geom. Topol.* 11 (2007), 2339–2412, Theorem 1.2, and
Ozsváth–Stipsicz–Szabó, *Grid Homology for Knots and Links*, AMS 2015, Theorem 10.2.1):
if a knot grid diagram `G` is related by grid moves (`G.MovesTo G₀`) to a knot grid diagram `G₀`
whose planar Gauss-code diagram `(hG₀.gaussCode c₀).toOrientedPDCode` is oriented Reidemeister
equivalent to an alternating oriented planar-diagram code `D`, then `G` is homologically `δ`-thin
(`IsHomologicallyThin hG R i`) for every blocked column `i` and every field `R` of characteristic
`2`. -/
@[eval_problem]
theorem ozsvathSzabo_alternating_isHomologicallyThin
    {n : ℕ} {G : TauCeti.GridDiagram n} (hG : G.IsKnot) (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {g : ℕ} (G₀ : TauCeti.GridDiagram g) (hG₀ : G₀.IsKnot) (c₀ : Fin g)
    {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hMoves : G.MovesTo G₀)
    (hReid : TauCeti.OrientedPDCode.ReidemeisterEquiv (hG₀.gaussCode c₀).toOrientedPDCode D)
    (hAlt : IsAlternating D.toPDCode) :
    IsHomologicallyThin hG R i := by
  sorry

end LeanEval.KnotTheory.OzsvathSzaboAlternatingThinness
