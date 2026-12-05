import Mathlib.Algebra.CharP.Defs
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Complexity
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.ValuationSubring
import EvalTools.Markers

/-!
# Existential Ax–Kochen–Ershov Transfer for Equicharacteristic Henselian Valued Fields

This module states the existential Ax–Kochen–Ershov transfer principle of Sylvy Anscombe and
Arno Fehm (2016) for nontrivial equicharacteristic Henselian valued fields: if `(K, A)` and
`(L, B)` are nontrivial equicharacteristic Henselian valued fields such that every existential
sentence in the first-order language of rings realized in the residue field of `A` is realized
in the residue field of `B`, then every existential sentence in the first-order language of
valued rings realized in `(K, A)` is realized in `(L, B)`.

## References

* S. Anscombe and A. Fehm, *The existential theory of equicharacteristic henselian valued fields*,
  Algebra & Number Theory **10** (2016), no. 3, 665–683,
  <https://doi.org/10.2140/ant.2016.10.665>, Theorem 1.1 and Corollary 1.2.
-/

namespace LeanEval.ModelTheory.EquicharHenselianExistential

universe u v

open FirstOrder FirstOrder.Language IsLocalRing

/-- The first-order language consisting of no function symbols and a single unary relation symbol. -/
def valRelLang : Language.{0, 0} where
  Functions := fun _ ↦ Empty
  Relations := fun
    | 1 => Unit
    | _ => Empty

/-- The first-order language of valued rings $\mathcal{L}_{\mathrm{val}}$, extending
`FirstOrder.Language.ring` by a single unary predicate for the valuation subring. -/
abbrev valuedRing : Language.{0, 0} :=
  Language.ring.sum valRelLang

/-- The $\mathcal{L}_{\mathrm{val}}$-structure on a field `K` determined by a valuation subring
`A : ValuationSubring K`, interpreting `FirstOrder.Language.ring` via
`FirstOrder.Ring.compatibleRingOfRing K` and the unary valuation predicate as membership in `A`. -/
@[instance_reducible]
def valStructure {K : Type u} [Field K] (A : ValuationSubring K) :
    valuedRing.Structure K where
  funMap := fun {_} f ↦
    match f with
    | Sum.inl g => (FirstOrder.Ring.compatibleRingOfRing K).funMap g
    | Sum.inr g => Empty.elim g
  RelMap := fun {n} r ↦
    match n, r with
    | 0, Sum.inl r => Empty.elim r
    | 0, Sum.inr r => Empty.elim r
    | 1, Sum.inl r => Empty.elim r
    | 1, Sum.inr _ => fun x ↦ x 0 ∈ A
    | _ + 2, Sum.inl r => Empty.elim r
    | _ + 2, Sum.inr r => Empty.elim r

/-- **Existential Ax–Kochen–Ershov Transfer for Equicharacteristic Henselian Valued Fields**
(Anscombe–Fehm 2016, *Algebra & Number Theory* **10**(3), 665–683, Theorem 1.1 and Corollary 1.2):
let `(K, A)` and `(L, B)` be nontrivial (`A ≠ ⊤`, `B ≠ ⊤`) Henselian valued fields of equal
characteristic (`ringChar K = ringChar (ResidueField A)` and
`ringChar L = ringChar (ResidueField B)`). If every existential $\mathcal{L}_{\mathrm{ring}}$-sentence
realized in `ResidueField A` is realized in `ResidueField B`, then every existential
$\mathcal{L}_{\mathrm{val}}$-sentence realized in `(K, A)` is realized in `(L, B)`. -/
@[eval_problem]
theorem realize_existential_of_henselian_equalChar {K : Type u} {L : Type v}
    [Field K] [Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    [HenselianLocalRing A] [HenselianLocalRing B]
    (hA_ne : A ≠ ⊤) (hB_ne : B ≠ ⊤)
    (hcharK : ringChar K = ringChar (ResidueField A))
    (hcharL : ringChar L = ringChar (ResidueField B))
    (hRes : ∀ σ : Language.ring.Sentence, BoundedFormula.IsExistential σ →
      @Language.Sentence.Realize Language.ring (ResidueField A)
        (FirstOrder.Ring.compatibleRingOfRing (ResidueField A)).toStructure σ →
      @Language.Sentence.Realize Language.ring (ResidueField B)
        (FirstOrder.Ring.compatibleRingOfRing (ResidueField B)).toStructure σ)
    (τ : valuedRing.Sentence) (hτ : BoundedFormula.IsExistential τ)
    (hK : @Language.Sentence.Realize valuedRing K (valStructure A) τ) :
    @Language.Sentence.Realize valuedRing L (valStructure B) τ := by
  sorry

end LeanEval.ModelTheory.EquicharHenselianExistential
