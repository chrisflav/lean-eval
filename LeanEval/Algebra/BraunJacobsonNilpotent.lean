import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Radical
import EvalTools.Markers

/-!
# Braun's Nilpotency Theorem for the Jacobson Radical of Finitely Generated PI-Algebras

The Jacobson radical `Ring.jacobson A` of every finitely generated associative unital polynomial
identity (`PI`) algebra `A` over a field `K` is nilpotent.

This theorem was proved by Amiram Braun (1984), resolving a conjecture of Claudio Procesi (1973)
and strengthening Shimshon Amitsur's (1957) Nullstellensatz-type theorem that the Jacobson radical
of a finitely generated `PI`-algebra over a field is nil. Earlier characteristic-zero cases were
established by Yu. P. Razmyslov (1974) and A. R. Kemer (1980).

All ring-theoretic notions (`FreeAlgebra`, `FreeAlgebra.lift`, `Algebra.FiniteType`,
`Ring.jacobson`, `IsNilpotent`) are reused directly from Mathlib; the single local definition
`IsPI` captures satisfaction of a nonzero noncommutative polynomial identity in `FreeAlgebra K ℕ`
(which over a field `K` is equivalent to satisfying a polynomial identity with at least one unit
coefficient).

## References

* A. Braun, *The nilpotency of the radical in a finitely generated P.I. ring*,
  *J. Algebra* **89** (1984), no. 2, 375–396, `doi:10.1016/0021-8693(84)90224-2`.
* S. A. Amitsur, *A generalization of Hilbert's Nullstellensatz*,
  *Proc. Amer. Math. Soc.* **8** (1957), 649–656, `doi:10.1090/S0002-9939-1957-0087644-9`.
-/

namespace LeanEval.Algebra.BraunJacobsonNilpotent

/-- A `K`-algebra `A` over a field `K` is a **polynomial identity (`PI`) algebra** if there exists
a nonzero noncommutative polynomial `f : FreeAlgebra K ℕ` vanishing under every evaluation
`FreeAlgebra.lift K v : FreeAlgebra K ℕ →ₐ[K] A`. -/
def IsPI (K A : Type*) [Field K] [Semiring A] [Algebra K A] : Prop :=
  ∃ f : FreeAlgebra K ℕ, f ≠ 0 ∧ ∀ v : ℕ → A, FreeAlgebra.lift K v f = 0

/-- **Braun's Theorem (1984)** (strengthening Amitsur's 1957 nilness theorem): the Jacobson
radical `Ring.jacobson A` of every finitely generated associative unital `PI`-algebra `A` over a
field `K` is nilpotent.

Reference: A. Braun, *The nilpotency of the radical in a finitely generated P.I. ring*,
*J. Algebra* **89** (1984), no. 2, 375–396, `doi:10.1016/0021-8693(84)90224-2`;
S. A. Amitsur, *A generalization of Hilbert's Nullstellensatz*,
*Proc. Amer. Math. Soc.* **8** (1957), 649–656, `doi:10.1090/S0002-9939-1957-0087644-9`. -/
@[eval_problem]
theorem braun_isNilpotent_jacobson_of_finiteType
    (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
    [Algebra.FiniteType K A] (hPI : IsPI K A) :
    IsNilpotent (Ring.jacobson A) := by
  sorry

end LeanEval.Algebra.BraunJacobsonNilpotent
