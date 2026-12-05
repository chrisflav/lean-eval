import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import EvalTools.Markers

/-!
# Selberg–Kazhdan–Lubotzky Congruence Property `(τ)` for `SL(ι, ℤ)`

For every finite decidable index type `ι` with `2 ≤ Fintype.card ι`, the arithmetic group
`SL(ι, ℤ)` has Lubotzky's property `(τ)` with respect to its family of principal congruence
subgroups `Γ(N) = ker (SL(ι, ℤ) →* SL(ι, ZMod N))` (`N ≠ 0`): there exist a finite subset
`S ⊆ SL(ι, ℤ)` and `ε > 0` such that every unitary representation `ρ` of `SL(ι, ℤ)` on a complex
Hilbert space factoring through some `Γ(N)` (`N ≠ 0`) satisfies the uniform spectral-gap bound
`ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2` for every vector `v` orthogonal to the `SL(ι, ℤ)`-
invariant subspace.

For `|ι| = 2`, `SL(2, ℤ)` fails both Kazhdan's property `(T)` and full property `(τ)` (it contains
a finite-index free subgroup of rank `2`), and congruence property `(τ)` follows from Selberg's
`3/16` theorem on the first nonzero eigenvalue of the Laplacian on `Γ(N) \ ℍ`. For `|ι| ≥ 3`,
`SL(ι, ℤ)` has Kazhdan's property `(T)`, which implies full property `(τ)` and hence congruence
property `(τ)`.

## References

* A. Selberg, *On the estimation of Fourier coefficients of modular forms*, in *Theory of Numbers*,
  Proc. Sympos. Pure Math. **VIII**, Amer. Math. Soc., Providence, RI, 1965, pp. 1–15,
  DOI: `10.1090/pspum/008/0182610`.
* D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed
  subgroups*, *Funct. Anal. Appl.* **1** (1967), 63–65, DOI: `10.1007/BF01075866`.
* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics **125**, Birkhäuser, Basel, 1994, Definition 4.3.1 and Theorem 4.3.2,
  DOI: `10.1007/978-3-0346-0332-4`.
-/

namespace LeanEval.GroupTheory.SelbergKazhdanLubotzkyPropertyTau

open scoped InnerProductSpace

universe u

/-- A continuous representation `ρ` of `G` *factors through a subgroup family* `L` (Lubotzky 1994,
Definition 4.3.1) if there exists a finite-index subgroup `H ∈ L` such that `V` is spanned over `𝕜`
by the `G`-translates of `H`-fixed vectors. -/
def FactorsThroughFamily {𝕜 G V : Type*} [Ring 𝕜] [Group G] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module 𝕜 V] (L : Set (Subgroup G))
    (ρ : ContRepresentation 𝕜 G V) : Prop :=
  ∃ H ∈ L, H.FiniteIndex ∧
    Submodule.span 𝕜 {y : V | ∃ (g : G) (w : V), (∀ h ∈ H, ρ h w = w) ∧ y = ρ g w} = ⊤

/-- A pair `(S, ε)` is a *(τ)-pair with respect to `L`* if `0 < ε` and every unitary representation
of `G` on a complex Hilbert space in universe `u` factoring through `L` satisfies
`ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2` for all `v ∈ ρ.invariantsᗮ`. -/
def IsFamilyTauPair {G : Type u} [Group G] (L : Set (Subgroup G)) (S : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : ContRepresentation ℂ G V), ρ.IsUnitary → FactorsThroughFamily L ρ →
        ∀ v ∈ ρ.invariantsᗮ, ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s v - v‖ ^ 2

/-- A discrete group `G` has *Lubotzky's property `(τ)` with respect to `L`* (Lubotzky 1994,
Definition 4.3.1) if there exist `S : Finset G` and `ε : ℝ` with `IsFamilyTauPair L S ε`. -/
def HasPropertyTauWRT (G : Type u) [Group G] (L : Set (Subgroup G)) : Prop :=
  ∃ S : Finset G, ∃ ε : ℝ, IsFamilyTauPair L S ε

/-- The integral principal congruence subgroup `Γ(N)` of `SL(ι, ℤ)` of level `N : ℕ`, defined as
the kernel of entrywise reduction `SL(ι, ℤ) →* SL(ι, ZMod N)`. -/
def principalCongruenceSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup ι ℤ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))).ker

/-- The family of integral principal congruence subgroups `Γ(N)` (`N ≠ 0`) of `SL(ι, ℤ)`. -/
def congruenceFamily (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (Subgroup (Matrix.SpecialLinearGroup ι ℤ)) :=
  Set.range fun N : {N : ℕ // N ≠ 0} ↦ principalCongruenceSubgroup ι N.1

/-- **Selberg–Kazhdan–Lubotzky Congruence Property `(τ)` for `SL(ι, ℤ)`** (A. Selberg, *On the
estimation of Fourier coefficients of modular forms*, Proc. Sympos. Pure Math. **VIII**, Amer.
Math. Soc., Providence, RI, 1965, pp. 1–15, DOI: `10.1090/pspum/008/0182610`, for `|ι| = 2`;
D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed
subgroups*, *Funct. Anal. Appl.* **1** (1967), 63–65, DOI: `10.1007/BF01075866`, for `|ι| ≥ 3`;
A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in Mathematics
**125**, Birkhäuser, Basel, 1994, Theorem 4.3.2, DOI: `10.1007/978-3-0346-0332-4`): for every
finite decidable index type `ι` with `2 ≤ Fintype.card ι`, the arithmetic group `SL(ι, ℤ)` has
Lubotzky's property `(τ)` with respect to its principal congruence subgroup family
`congruenceFamily ι`. -/
@[eval_problem]
theorem hasPropertyTauWRT_congruenceFamily_int
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) :
    HasPropertyTauWRT (Matrix.SpecialLinearGroup ι ℤ) (congruenceFamily ι) := by
  sorry

end LeanEval.GroupTheory.SelbergKazhdanLubotzkyPropertyTau
