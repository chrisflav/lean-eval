import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Definability
import EvalTools.Markers

/-!
# First-Order Interpretability of $\mathbb{Z}$ in Infinite Finitely Generated Fields

This module states that for every infinite finitely generated field `F` of characteristic
`ringChar F ≠ 2`, the ring of integers `ℤ` is first-order interpretable with parameters in `F`
in the first-order language of rings `FirstOrder.Language.ring`.

This follows from uniform first-order definability of algebraic dependence over the prime subfield
in finitely generated fields (Pop 2002; Poonen 2007) — which cuts out a global subfield of `F`
using at most one parameter — combined with uniform interpretability of `ℤ` in global fields
(Rumely 1980, building on Julia Robinson). See also Dittmann–Pop (2023) for strong first-order
rigidity of finitely generated fields away from characteristic `2`.

## References

* R. S. Rumely, *Undecidability and definability for the theory of global fields*,
  Trans. Amer. Math. Soc. **262** (1980), no. 1, 195–217,
  <https://doi.org/10.1090/S0002-9947-1980-0583852-6>.
* F. Pop, *Elementary equivalence versus isomorphism*,
  Invent. Math. **150** (2002), no. 2, 385–408,
  <https://doi.org/10.1007/s00222-002-0238-7>.
* B. Poonen, *Uniform first-order definitions in finitely generated fields*,
  Duke Math. J. **138** (2007), no. 1, 1–21,
  <https://doi.org/10.1215/S0012-7094-07-13811-0>.
* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. **198** (2023), no. 3, 1203–1227,
  <https://doi.org/10.4007/annals.2023.198.3.4>.
-/

namespace LeanEval.NumberTheory.FinitelyGeneratedFieldInterpretsInt

open FirstOrder FirstOrder.Language

section FirstOrderInterpretations

universe u₁ v₁ u₂ v₂ w₁ w₂

/-- A `dim`-dimensional first-order interpretation of an `L₁`-structure `N` in an `L₂`-structure `M`
over a parameter set `A : Set M`.

It consists of an `A`-definable domain `domain ⊆ (Fin dim → M)` and a surjective coordinate map
`coord : domain → N` such that the kernel equivalence relation of `coord` on `domain`, as well as
the pullbacks under `coord` of the graph of every `L₁`-function symbol and every `L₁`-relation
symbol, are `A`-definable in `(L₂, M)`. -/
structure Interpretation (L₁ : Language.{u₁, v₁}) (N : Type w₁) [L₁.Structure N]
    (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] (A : Set M) where
  /-- Tuple dimension of the interpretation in `M`. -/
  dim : ℕ
  /-- Domain subset of `Fin dim → M` whose quotient represents `N`. -/
  domain : Set (Fin dim → M)
  /-- The domain subset is first-order definable over `A`. -/
  definable_domain : A.Definable L₂ domain
  /-- Surjective coordinate map from `domain` onto `N`. -/
  coord : domain → N
  /-- Surjectivity of `coord`. -/
  surjective_coord : Function.Surjective coord
  /-- The kernel equivalence relation of `coord` on `domain` is first-order definable over `A`. -/
  definable_equiv : A.Definable L₂
    {v : Fin dim ⊕ Fin dim → M |
      ∃ (hx : v ∘ Sum.inl ∈ domain) (hy : v ∘ Sum.inr ∈ domain),
        coord ⟨v ∘ Sum.inl, hx⟩ = coord ⟨v ∘ Sum.inr, hy⟩}
  /-- For each `l`-ary function symbol `f` of `L₁`, the pullback of its graph under `coord`
  (restricted to `domain`) is first-order definable over `A`. -/
  definable_fun : ∀ {l : ℕ} (f : L₁.Functions l), A.Definable L₂
    {v : (Fin l × Fin dim) ⊕ Fin dim → M |
      ∃ (hx : ∀ i : Fin l, (fun j ↦ v (Sum.inl (i, j))) ∈ domain)
        (hy : (fun j ↦ v (Sum.inr j)) ∈ domain),
        Structure.funMap f (fun i ↦ coord ⟨fun j ↦ v (Sum.inl (i, j)), hx i⟩) =
          coord ⟨fun j ↦ v (Sum.inr j), hy⟩}
  /-- For each `l`-ary relation symbol `r` of `L₁`, the pullback of `r` under `coord`
  (restricted to `domain`) is first-order definable over `A`. -/
  definable_rel : ∀ {l : ℕ} (r : L₁.Relations l), A.Definable L₂
    {v : Fin l × Fin dim → M |
      ∃ (hx : ∀ i : Fin l, (fun j ↦ v (i, j)) ∈ domain),
        Structure.RelMap r (fun i ↦ coord ⟨fun j ↦ v (i, j), hx i⟩)}

/-- An `L₁`-structure `N` is first-order *interpretable with parameters* in an `L₂`-structure `M`
if there exist a finite parameter set `A : Finset M` and an interpretation of `N` in `M` over
`(A : Set M)`. -/
def Interpretable (L₁ : Language.{u₁, v₁}) (N : Type w₁) [L₁.Structure N]
    (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] : Prop :=
  ∃ A : Finset M, Nonempty (Interpretation L₁ N L₂ M (A : Set M))

end FirstOrderInterpretations

section MainTheorem

universe u

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing in
/-- **First-order interpretability of $\mathbb{Z}$ in infinite finitely generated fields**:
for every infinite finitely generated field `F : Type u` (`Field.FG F`) with `ringChar F ≠ 2`,
the ring of rational integers `ℤ` is first-order interpretable with parameters in `F` in the
first-order language of rings `FirstOrder.Language.ring`.

References:
- R. S. Rumely (1980), *Undecidability and definability for the theory of global fields*,
  *Trans. Amer. Math. Soc.* 262, 195–217, doi:10.1090/S0002-9947-1980-0583852-6.
- F. Pop (2002), *Elementary equivalence versus isomorphism*,
  *Invent. Math.* 150, 385–408, doi:10.1007/s00222-002-0238-7.
- B. Poonen (2007), *Uniform first-order definitions in finitely generated fields*,
  *Duke Math. J.* 138, 1–21, doi:10.1215/S0012-7094-07-13811-0.
- P. Dittmann and F. Pop (2023),
  *Characterizing finitely generated fields by a single field axiom*,
  *Ann. of Math.* 198, 1203–1227, doi:10.4007/annals.2023.198.3.4. -/
@[eval_problem]
theorem finitely_generated_field_interprets_int
    (F : Type u) [Field F] [Infinite F] [Field.FG F] (hchar : ringChar F ≠ 2) :
    Interpretable Language.ring ℤ Language.ring F := by
  sorry

end MainTheorem

end LeanEval.NumberTheory.FinitelyGeneratedFieldInterpretsInt
