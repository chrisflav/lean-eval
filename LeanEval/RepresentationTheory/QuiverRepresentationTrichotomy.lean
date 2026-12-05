import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Combinatorics.Quiver.UnderlyingGraph
import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Basic
import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector
import EvalTools.Markers

/-!
# The Donovan–Freislich–Nazarova–Drozd Quiver Representation Trichotomy

Over an algebraically closed field `k`, every connected finite quiver `Q` belongs to exactly one of
three representation types, determined purely by its underlying undirected multigraph:

* **Finite representation type** (`TauCeti.IsFiniteRepType`): finitely many isomorphism classes of
  finite-dimensional indecomposable representations, occurring if and only if `Q` is a simply-laced
  Dynkin quiver (`Aₙ`, `Dₙ`, `E₆`, `E₇`, `E₈`) (Gabriel's theorem).
* **Tame representation type** (`IsTameQuiver`): not of finite representation type, and for every
  dimension vector `d : Q → ℕ`, all but finitely many isomorphism classes of finite-dimensional
  indecomposable representations of dimension vector `d` are specializations of finitely many
  one-parameter polynomial representation families over `k[X]`, occurring if and only if `Q` is a
  Euclidean (simply-laced affine Dynkin) quiver (`Ãₙ` for `n ≥ 0`, `D̃ₙ` for `n ≥ 4`, `Ẽ₆`, `Ẽ₇`,
  `Ẽ₈`).
* **Wild representation type** (`IsWildQuiver`): there exists an exact representation embedding
  `ModuleCat (FreeAlgebra k (Fin 2)) ⥤ QuiverRep k Q`, occurring if and only if `Q` is neither
  Dynkin nor Euclidean.

Moreover, no connected finite quiver is simultaneously at most tame and wild over an algebraically
closed field.

## References

* P. Donovan and M. R. Freislich, *The Representation Theory of Finite Graphs and Associated
  Algebras*, Carleton Mathematical Lecture Notes **5**, Carleton University, Ottawa, 1973.
* L. A. Nazarova, *Representations of quivers of infinite type*, Math. USSR Izv. **7** (1973),
  749–792, doi:10.1070/IM1973v007n04ABEH001975.
* Yu. A. Drozd, *Tame and wild matrix problems*, in *Representation Theory II*, Lecture Notes in
  Math. **832**, Springer, 1980, 242–258, doi:10.1007/BFb0088467.
* W. W. Crawley-Boevey, *On tame algebras and BOCS's*, Proc. London Math. Soc. (3) **56** (1988),
  451–483, doi:10.1112/plms/s3-56.3.451.
-/

namespace LeanEval.RepresentationTheory.QuiverRepresentationTrichotomy

open TauCeti CategoryTheory CategoryTheory.Limits
open scoped ModuleCat Polynomial

universe u v w

/-- A **one-parameter polynomial representation family** of dimension vector `d : Q → ℕ` over a
field `k`, assigning to each arrow `e : i ⟶ j` a `k[X]`-linear map
`(Fin (d i) → k[X]) →ₗ[k[X]] (Fin (d j) → k[X])`. -/
structure OneParamRepFamily (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q]
    (d : Q → ℕ) where
  /-- The `k[X]`-linear arrow map attached to each arrow `e : i ⟶ j`. -/
  arrowMap : ∀ {i j : Q}, (i ⟶ j) → (Fin (d i) → k[X]) →ₗ[k[X]] (Fin (d j) → k[X])

namespace OneParamRepFamily

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] {d : Q → ℕ}

/-- Matrix entry `(r, s)` of `F.arrowMap e` over `k[X]`. -/
noncomputable def entry (F : OneParamRepFamily k Q d) {i j : Q} (e : i ⟶ j)
    (r : Fin (d j)) (s : Fin (d i)) : k[X] :=
  F.arrowMap e (Pi.single s 1) r

/-- Scalar evaluation of `F.arrowMap e` at `X = c` (`c : k`) as a `k`-linear map
`(Fin (d i) → k) →ₗ[k] (Fin (d j) → k)` (the specialization `F ⊗_{k[X]} k[X]/(X - c)`). -/
noncomputable def evalArrow (F : OneParamRepFamily k Q d) (c : k) {i j : Q} (e : i ⟶ j) :
    ModuleCat.of k (Fin (d i) → k) ⟶ ModuleCat.of k (Fin (d j) → k) :=
  ModuleCat.ofHom
    { toFun := fun v r ↦ ∑ s : Fin (d i), (F.entry e r s).eval c * v s
      map_add' := fun v w ↦ funext fun r ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        exact (mul_left_comm a ((F.entry e r s).eval c) (v s)).symm }

/-- Specialization `F(c) : QuiverRep.{u, v, w, u} k Q` of a `1`-parameter polynomial family `F`
at `c : k`, having vertex space `Fin (d i) → k` at each vertex `i : Q`. -/
noncomputable def specialize (F : OneParamRepFamily k Q d) (c : k) :
    QuiverRep.{u, v, w, u} k Q :=
  Paths.lift
    { obj := fun i ↦ ModuleCat.of k (Fin (d i) → k)
      map := fun e ↦ F.evalArrow c e }

end OneParamRepFamily

/-- Crawley-Boevey / Drozd **at-most-tame** condition for a quiver `Q` over a field `k`: for every
dimension vector `d : Q → ℕ`, there exist finitely many `1`-parameter polynomial representation
families `F₁, ..., Fₘ` of rank `d` such that the set of isomorphism classes in the skeleton of
finite-dimensional indecomposables of dimension vector `d` not isomorphic to any specialization
`Fₛ(c)` (`1 ≤ s ≤ m`, `c : k`) is finite. -/
def IsAtMostTameQuiver (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] : Prop :=
  ∀ d : Q → ℕ, ∃ (m : ℕ) (F : Fin m → OneParamRepFamily k Q d),
    {X : Skeleton (ObjectProperty.FullSubcategory
        (fun M : QuiverRep.{u, v, w, u} k Q ↦ IsFinDim k Q M ∧ Indecomposable M)) |
      dimVector ((fromSkeleton _).obj X).obj = d ∧
        ¬ ∃ (s : Fin m) (c : k),
          Nonempty (((fromSkeleton _).obj X).obj ≅ (F s).specialize c)}.Finite

/-- A quiver `Q` has **tame representation type** over `k` if it is at most tame and does not have
finite representation type over `k`. -/
def IsTameQuiver (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] : Prop :=
  ¬ IsFiniteRepType.{u, v, w, u} k Q ∧ IsAtMostTameQuiver.{u, v, w} k Q

/-- An additive functor `G : ModuleCat.{u} A ⥤ QuiverRep.{u, v, w, u} k Q` is a
**representation embedding** if it is exact on short exact sequences, sends finite-dimensional
`A`-modules to pointwise finite-dimensional representations of `Q`, preserves indecomposability on
finite-dimensional modules, and reflects isomorphisms between finite-dimensional modules. -/
structure IsRepresentationEmbedding {k : Type u} {Q : Type v} {A : Type*} [Field k]
    [_root_.Quiver.{w} Q] [Ring A] [Algebra k A]
    (G : ModuleCat.{u} A ⥤ QuiverRep.{u, v, w, u} k Q) : Prop where
  additive : G.Additive
  exact : ∀ S : ShortComplex (ModuleCat.{u} A), S.ShortExact → (S.map G).ShortExact
  preserves_finDim : ∀ M : ModuleCat.{u} A, FiniteDimensional k M → IsFinDim k Q (G.obj M)
  preserves_indecomposable : ∀ M : ModuleCat.{u} A,
    FiniteDimensional k M → Indecomposable M → Indecomposable (G.obj M)
  reflects_iso : ∀ M N : ModuleCat.{u} A,
    FiniteDimensional k M → FiniteDimensional k N →
      Nonempty (G.obj M ≅ G.obj N) → Nonempty (M ≅ N)

/-- A quiver `Q` has **wild representation type** over a field `k` if there exists a representation
embedding `ModuleCat.{u} (FreeAlgebra k (Fin 2)) ⥤ QuiverRep.{u, v, w, u} k Q`. -/
def IsWildQuiver (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] : Prop :=
  ∃ F : ModuleCat.{u} (FreeAlgebra k (Fin 2)) ⥤ QuiverRep.{u, v, w, u} k Q,
    IsRepresentationEmbedding F

/-- A finite quiver `Q` is a **Dynkin quiver** if its underlying graph is connected, it has at most
one arrow between any two vertices (counting both directions, and no loops), and its underlying
simple graph is isomorphic to the diagram of a valid simply-laced Dynkin type (`Aₙ`, `Dₙ`, `E₆`,
`E₇`, `E₈`). -/
def IsDynkinQuiver (Q : Type v) [_root_.Quiver.{w} Q] [∀ a b : Q, Fintype (a ⟶ b)] : Prop :=
  (Quiver.underlyingGraph Q).Connected ∧
    (∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
    ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      Nonempty (Quiver.underlyingGraph Q ≃g diagramGraph t.cartanMatrix)

/-- A finite quiver `Q` is a **Euclidean** (or **extended Dynkin**) **quiver** if its underlying
undirected multigraph belongs to one of the simply-laced affine Dynkin types `Ãₙ` (`n ≥ 0`),
`D̃ₙ` (`n ≥ 4`), `Ẽ₆`, `Ẽ₇`, or `Ẽ₈`:
* type `Ã₀`: a single vertex with a single loop;
* type `Ã₁`: two vertices, no loops, and two arrows between them in either orientation;
* graphical affine type (`Ãₙ` for `n ≥ 2`, `D̃ₙ` for `n ≥ 4`, `Ẽ₆`, `Ẽ₇`, `Ẽ₈`): at most one
  arrow between any pair of vertices and underlying simple graph isomorphic to a valid graphical
  `TauCeti.AffineDynkinType`. -/
def IsEuclideanQuiver (Q : Type v) [_root_.Quiver.{w} Q]
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] : Prop :=
  (Fintype.card Q = 1 ∧ ∀ i : Q, Fintype.card (i ⟶ i) = 1) ∨
    (Fintype.card Q = 2 ∧ (∀ i : Q, IsEmpty (i ⟶ i)) ∧
      ∀ a b : Q, a ≠ b → Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) = 2) ∨
    ((∀ a b : Q, Fintype.card (a ⟶ b) + Fintype.card (b ⟶ a) ≤ 1) ∧
      ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧
        Nonempty (Quiver.underlyingGraph Q ≃g t.graph))

/-- **Donovan–Freislich–Nazarova–Drozd quiver representation trichotomy**: for a connected finite
quiver `Q` over an algebraically closed field `k`:
1. `Q` has tame representation type over `k` iff `Q` is a Euclidean quiver;
2. `Q` has wild representation type over `k` iff `Q` is neither Dynkin nor Euclidean;
3. `Q` is not simultaneously at most tame and wild over `k`. -/
@[eval_problem]
theorem donovanFreislichNazarovaDrozd_quiver_trichotomy
    (k : Type u) (Q : Type v) [Field k] [IsAlgClosed k]
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (hconn : (Quiver.underlyingGraph Q).Connected) :
    (IsTameQuiver.{u, v, w} k Q ↔ IsEuclideanQuiver Q) ∧
    (IsWildQuiver.{u, v, w} k Q ↔ ¬ IsDynkinQuiver Q ∧ ¬ IsEuclideanQuiver Q) ∧
    ¬ (IsAtMostTameQuiver.{u, v, w} k Q ∧ IsWildQuiver.{u, v, w} k Q) := by
  sorry

end LeanEval.RepresentationTheory.QuiverRepresentationTrichotomy
