import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Sets.Opens
import TauCeti.AlgebraicTopology.Singular.BettiNumber
import EvalTools.Markers

/-!
# Minimality of Complexified Toric Arrangement Complements

Giacomo d'Antonio and Emanuele Delucchi (*Minimality of toric arrangements*, *J. Eur. Math. Soc.*
**17** (2015), no. 3, 483–521, Corollary 93) proved that the complement
`M(A) = (ℂˣ)^n \ ⋃_{i=1}^m {z | ∏_j z_j^(A.matrix i j) = A.param i}` of every complexified toric
arrangement `A` (one with all parameters `A.param i` on the unit circle `S¹ ⊂ ℂˣ`) is a **minimal
topological space**: it is homotopy equivalent to a finite-type CW complex whose `k`-cell count
equals the `k`-th rational singular Betti number `b_k(M(A); ℚ)` in every degree `k`. As an immediate
consequence, the integral singular homology and cohomology of `M(A)` are free and torsion-free.

The rational singular Betti number `TauCeti.bettiNumber` is reused directly from TauCeti, and
`Topology.CWComplex`, `Topology.CWComplex.FiniteType`, and `ContinuousMap.HomotopyEquiv` are reused
directly from Mathlib.

## References

* G. d'Antonio and E. Delucchi, *Minimality of toric arrangements*, *J. Eur. Math. Soc.* (JEMS)
  **17** (2015), no. 3, 483–521, Corollary 93, `doi:10.4171/jems/508`.
* L. Moci, *A Tutte polynomial for toric arrangements*, *Trans. Amer. Math. Soc.* **364** (2012),
  no. 2, 1067–1088, `doi:10.1090/s0002-9947-2011-05491-7`.
-/

noncomputable section

namespace LeanEval.Geometry.ToricArrangementMinimality

/-- A topological space `X` is a **minimal CW space** (or **minimal topological space**, in the
sense of Papadima–Suciu and d'Antonio–Delucchi) if it is homotopy equivalent to a CW complex `C` of
finite type in a Hausdorff space `Y` whose number of `k`-cells equals the `k`-th rational singular
Betti number `TauCeti.bettiNumber ℚ X k` for every `k : ℕ`. -/
def IsMinimalCWSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y)
    (_ : Topology.CWComplex C) (_ : Topology.CWComplex.FiniteType C),
    Nonempty (ContinuousMap.HomotopyEquiv X C) ∧
      ∀ k : ℕ, Nat.card (Topology.CWComplex.cell C k) = TauCeti.bettiNumber ℚ X k

/-- A **toric arrangement** of `m` Laurent character level sets (subtori) in the `n`-dimensional
complex algebraic torus `(Fin n → ℂ)ˣ`, specified by an `m × n` integer exponent matrix `matrix`
and a tuple `param` of `m` nonzero complex parameters in `ℂˣ`. -/
@[ext]
structure ToricArrangement (m n : ℕ) where
  /-- The `m × n` integer matrix of Laurent monomial exponents. -/
  matrix : Matrix (Fin m) (Fin n) ℤ
  /-- The vector of `m` nonzero complex right-hand-side parameters in `ℂˣ`. -/
  param : Fin m → ℂˣ

namespace ToricArrangement

/-- Evaluate the algebraic Laurent character with integer exponent row `row : Fin n → ℤ` at a torus
point `z : (Fin n → ℂ)ˣ`, returning `∏ j : Fin n, z_j ^ row j ∈ ℂˣ`. -/
def evalCharacter {n : ℕ} (row : Fin n → ℤ) (z : (Fin n → ℂ)ˣ) : ℂˣ :=
  ∏ j : Fin n, MulEquiv.piUnits z j ^ row j

/-- Character evaluation `evalCharacter row : (Fin n → ℂ)ˣ → ℂˣ` is continuous. -/
theorem continuous_evalCharacter {n : ℕ} (row : Fin n → ℤ) : Continuous (evalCharacter row) := by
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  have hcoord : Continuous fun z : (Fin n → ℂ)ˣ ↦ MulEquiv.piUnits z j :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
      ((continuous_apply j).comp Units.continuous_val)
  exact (continuous_zpow (row j)).comp hcoord

/-- The `i`-th **subtorus** (Laurent character level set) of a toric arrangement `A`, consisting of
all `z : (Fin n → ℂ)ˣ` satisfying `evalCharacter (A.matrix i) z = A.param i`. -/
def subtorus {m n : ℕ} (A : ToricArrangement m n) (i : Fin m) : Set (Fin n → ℂ)ˣ :=
  {z : (Fin n → ℂ)ˣ | evalCharacter (A.matrix i) z = A.param i}

/-- The **arrangement union** `⋃ i : Fin m, A.subtorus i` of all subtori in `A`. -/
def subtorusUnion {m n : ℕ} (A : ToricArrangement m n) : Set (Fin n → ℂ)ˣ :=
  ⋃ i : Fin m, A.subtorus i

/-- The arrangement union `A.subtorusUnion` is closed in `(Fin n → ℂ)ˣ`. -/
theorem isClosed_subtorusUnion {m n : ℕ} (A : ToricArrangement m n) : IsClosed A.subtorusUnion :=
  isClosed_iUnion_of_finite fun i ↦
    isClosed_eq (continuous_evalCharacter (A.matrix i)) continuous_const

/-- The **complement** `M(A) = (ℂˣ)^n \ ⋃ i, A.subtorus i` of a toric arrangement `A`, bundled as
an open subset of `(Fin n → ℂ)ˣ`. -/
def complement {m n : ℕ} (A : ToricArrangement m n) : TopologicalSpace.Opens (Fin n → ℂ)ˣ :=
  ⟨A.subtorusUnionᶜ, A.isClosed_subtorusUnion.isOpen_compl⟩

/-- A toric arrangement `A` is **complexified** if every parameter `A.param i` lies on the complex
unit circle `Submonoid.unitSphere ℂ` (equivalently, `‖(A.param i : ℂ)‖ = 1`), meaning each subtorus
is the complexification of a real hypersurface in the compact torus `(S¹)^n`. -/
def IsComplexified {m n : ℕ} (A : ToricArrangement m n) : Prop :=
  ∀ i : Fin m, (A.param i : ℂ) ∈ Submonoid.unitSphere ℂ

end ToricArrangement

/-- **Minimality of complexified toric arrangement complements** (Giacomo d'Antonio and Emanuele
Delucchi, *Minimality of toric arrangements*, *J. Eur. Math. Soc.* **17** (2015), no. 3, 483–521,
Corollary 93): for every complexified toric arrangement `A : ToricArrangement m n` in
`(Fin n → ℂ)ˣ` (meaning `‖(A.param i : ℂ)‖ = 1` for all `i : Fin m`), the open complement
`A.complement` is a minimal topological space. -/
@[eval_problem]
theorem isMinimalCWSpace_complement {m n : ℕ} {A : ToricArrangement m n}
    (hA : A.IsComplexified) : IsMinimalCWSpace A.complement := by
  sorry

end LeanEval.Geometry.ToricArrangementMinimality

end
