import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Algebra.Module.ZLattice.Integral
import EvalTools.Markers

/-!
# Gaussian Universal Optimality of Super-Extremal Even Unimodular Lattices

This module states the Gaussian universal optimality theorem with rigidity for positive-dimensional
even unimodular Euclidean lattices whose minimum nonzero squared norm attains the super-extremal
threshold `(finrank ℝ E + 8) / 8`:
if `L₀ : Submodule ℤ E` is a discrete full even unimodular lattice in a positive-dimensional
finite-dimensional real inner product space `E` such that `(finrank ℝ E + 8) / 8 ≤ ‖q‖ ^ 2` for
every nonzero `q ∈ L₀`, then for every `t > 0` and every unit-density periodic configuration `P`
in `E`,
$$
  \Theta_{L_0}(i t) \le 1 + E_{g_t}(P), \qquad g_t(r) = e^{-\pi t r^2},
$$
with equality only when `P` is affinely isometrically congruent to `L₀`.

By Milgram's theorem `8 ∣ finrank ℝ E`, and by the Siegel (1969) / Mallows–Odlyzko–Sloane (1975)
modular-form bound `min_{q ∈ L₀ \ {0}} ‖q‖² ≤ 2 ⌊finrank ℝ E / 24⌋ + 2`, the super-extremal
threshold `(d + 8) / 8` is attained exclusively in dimensions `d = 8` (`E₈`, unique up to isometry
by Kneser 1957) and `d = 24` (the Leech lattice `Λ₂₄`, unique up to isometry by Conway 1969).
Both `E₈` and `Λ₂₄` are Gaussian universally optimal with affine-congruence rigidity by
Cohn–Kumar–Miller–Radchenko–Viazovska (2022, Theorem 1.1).

## References

* H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, and M. Viazovska, *Universal optimality of the
  `E₈` and Leech lattices and interpolation formulas*, Ann. of Math. (2) **196** (2022), no. 3,
  983–1082, DOI `10.4007/annals.2022.196.3.3`, Theorem 1.1.
* C. L. Mallows, A. M. Odlyzko, and N. J. A. Sloane, *Upper bounds for modular forms, lattices,
  and codes*, J. Algebra **36** (1975), no. 1, 68–76, DOI `10.1016/0021-8693(75)90155-6`,
  Corollary 1.
* C. L. Siegel, *Berechnung von Zetafunktionen an ganzzahligen Stellen*, Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II (1969), 87–102.
* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. **8** (1957), 241–250,
  DOI `10.1007/BF01898782`.
* J. H. Conway, *A characterisation of Leech's lattice*, Invent. Math. **7** (1969), 137–142,
  DOI `10.1007/BF01389796`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Grundlehren
  der mathematischen Wissenschaften, vol. 290, Springer, New York, 1999,
  ISBN `978-0-387-98585-5`, DOI `10.1007/978-1-4757-6568-7`, Chapters 7, 12, and 16.
-/

namespace LeanEval.NumberTheory.SuperextremalGaussianUniversalOptimality

open MeasureTheory Module

/-- A periodic configuration `⋃ a ∈ offsets, (a + lattice)` in an additive commutative group `E`,
specified by a translation lattice `lattice : Submodule ℤ E` and a finite set of coset
representatives `offsets : Finset E`. -/
@[ext]
structure PeriodicConfig (E : Type*) [AddCommGroup E] where
  /-- The underlying translation `ℤ`-submodule of the periodic configuration. -/
  lattice : Submodule ℤ E
  /-- The finite set of translation offsets within a fundamental cell. -/
  offsets : Finset E

/-- The underlying point set `⋃ a ∈ P.offsets, a + P.lattice` of a periodic configuration `P`. -/
def PeriodicConfig.points {E : Type*} [AddCommGroup E] (P : PeriodicConfig E) : Set E :=
  ⋃ a ∈ P.offsets, (fun q : E ↦ a + q) '' (P.lattice : Set E)

/-- A periodic configuration `P` has *unit density* if `P.lattice` is a discrete full lattice,
`P.offsets` is nonempty and represents pairwise distinct cosets modulo `P.lattice`, and
`P.offsets.card = ZLattice.covolume P.lattice`. -/
def IsUnitDensityPeriodic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (P : PeriodicConfig E) : Prop :=
  DiscreteTopology P.lattice ∧ Submodule.span ℝ (P.lattice : Set E) = ⊤ ∧
    P.offsets.Nonempty ∧
    (∀ a ∈ P.offsets, ∀ b ∈ P.offsets, a - b ∈ P.lattice → a = b) ∧
    (P.offsets.card : ℝ) = ZLattice.covolume P.lattice

/-- Average radial energy per particle of a periodic configuration `P`:
`(P.offsets.card)⁻¹ * ∑_{a, b ∈ P.offsets} ∑_{q ∈ P.lattice, q + b - a ≠ 0} ρ ‖q + b - a‖`. -/
noncomputable def periodicEnergy {E : Type*} [NormedAddCommGroup E]
    (ρ : ℝ → ℝ) (P : PeriodicConfig E) : ℝ :=
  (P.offsets.card : ℝ)⁻¹ *
    ∑ a ∈ P.offsets, ∑ b ∈ P.offsets,
      ∑' q : {q : P.lattice // (q : E) + b - a ≠ 0}, ρ ‖(q : E) + b - a‖

/-- A periodic configuration `P ⊆ E` is *isometrically congruent* to a `ℤ`-submodule `L₀ ⊆ F`
if some surjective affine isometry `φ : E ≃ᵢ F` maps `P.points` onto `(L₀ : Set F)`. -/
def PeriodicCongruent {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (P : PeriodicConfig E) (L₀ : Submodule ℤ F) : Prop :=
  ∃ φ : E ≃ᵢ F, φ '' P.points = (L₀ : Set F)

/-- The lattice theta function `Θ_L(i t) = ∑_{q ∈ L} exp (-π ‖q‖² t)` along the positive
imaginary ray `t > 0`. -/
noncomputable def latticeTheta {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (t : ℝ) : ℝ :=
  ∑' q : L, Real.exp (-Real.pi * ‖(q : E)‖ ^ 2 * t)

/-- **Gaussian Universal Optimality of Super-Extremal Even Unimodular Lattices**
(Cohn–Kumar–Miller–Radchenko–Viazovska 2022, *Ann. of Math.* 196(3), 983–1082, Theorem 1.1;
Mallows–Odlyzko–Sloane 1975, *J. Algebra* 36, 68–76, Corollary 1; Siegel 1969; Kneser 1957;
Conway 1969):
Let `E` be a positive-dimensional finite-dimensional real inner product space, and let
`L₀ : Submodule ℤ E` be a discrete full even unimodular lattice whose minimum nonzero squared norm
satisfies `(finrank ℝ E + 8) / 8 ≤ ‖q‖ ^ 2` for every nonzero `q ∈ L₀`. Then for every `t > 0` and
every unit-density periodic configuration `P` in `E`,
`latticeTheta L₀ t ≤ 1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P`,
with equality only when `P` is affinely isometrically congruent to `L₀`. -/
@[eval_problem]
theorem even_unimodular_superextremal_gaussian_universally_optimal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 0 < finrank ℝ E)
    {L₀ : Submodule ℤ E} [DiscreteTopology L₀] [IsZLattice ℝ L₀]
    (heven : ZLattice.IsEven L₀) (hunim : ZLattice.IsUnimodular L₀)
    (hmin : ∀ q ∈ L₀, q ≠ 0 → ((finrank ℝ E : ℝ) + 8) / 8 ≤ ‖q‖ ^ 2)
    {t : ℝ} (ht : 0 < t) {P : PeriodicConfig E} (hP : IsUnitDensityPeriodic P) :
    latticeTheta L₀ t ≤
        1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P ∧
      (1 + periodicEnergy (fun r ↦ Real.exp (-Real.pi * t * r ^ 2)) P =
          latticeTheta L₀ t → PeriodicCongruent P L₀) := by
  sorry

end LeanEval.NumberTheory.SuperextremalGaussianUniversalOptimality
