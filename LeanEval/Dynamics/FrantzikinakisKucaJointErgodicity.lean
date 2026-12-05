import Mathlib
import EvalTools.Markers

namespace LeanEval.Dynamics.FrantzikinakisKucaJointErgodicity

/-!
# Frantzikinakis–Kuca Joint Ergodicity Rational Kronecker Characteristic-Factor Theorem

For any probability space `(X, μ)`, commuting invertible measure-preserving transformations
`T₀, ..., T_{ℓ-1} : X ≃ᵐ X`, linearly independent multivariate integer polynomials
`p₀, ..., p_{ℓ-1} ∈ ℤ[X₀, ..., X_{d-1}]` with zero constant term, bounded observables
`f₀, ..., f_{ℓ-1} ∈ L^∞(μ)`, and any discrete Følner sequence `Φ` of nonempty finite subsets of
`ℤ^d`, replacing each `f j` by its conditional expectation onto the rational Kronecker factor
`rationalKroneckerSigmaAlgebra (T j)` changes the multidimensional polynomial Følner ergodic
average by `o_{L²(μ)}(1)`.

Reference: N. Frantzikinakis and B. Kuca, *Joint ergodicity for commuting transformations and
applications to polynomial sequences*, *Invent. Math.* **239** (2025), no. 2, 621–706,
Theorem 2.10 and equation (8) (DOI: 10.1007/s00222-024-01313-w).
-/

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-- The **rational Kronecker sub-$\sigma$-algebra** $\mathcal{K}_{\mathrm{rat}}(T)$ of a
self-map `T : X → X`: the supremum over all positive integers `r = k + 1` of the
`T^[r]`-invariant sub-$\sigma$-algebras `MeasurableSpace.invariants (T^[r])`. On a finite measure
space with `T` measure-preserving, its `L²`-measurable functions coincide with the closed span of
all Koopman eigenfunctions whose eigenvalues are roots of unity. -/
@[instance_reducible]
def rationalKroneckerSigmaAlgebra {X : Type*} [MeasurableSpace X] (T : X → X) :
    MeasurableSpace X :=
  ⨆ k : ℕ, MeasurableSpace.invariants (T^[k + 1])

/-- **Frantzikinakis–Kuca rational Kronecker characteristic-factor theorem**: for any probability
space `(X, μ)`, commuting invertible measure-preserving transformations `T₀, ..., T_{ℓ-1} : X ≃ᵐ X`,
linearly independent multivariate integer polynomials `p₀, ..., p_{ℓ-1} ∈ ℤ[X₀, ..., X_{d-1}]`
with zero constant term (`MvPolynomial.eval 0 (p j) = 0`), bounded observables
`f₀, ..., f_{ℓ-1} ∈ L^∞(μ)`, and any discrete Følner sequence `Φ` of nonempty finite subsets of
`ℤ^d`, replacing each `f j` by its conditional expectation onto
`rationalKroneckerSigmaAlgebra (T j)` changes the multidimensional polynomial Følner ergodic
average by `o_{L²(μ)}(1)`. -/
@[eval_problem]
theorem frantzikinakis_kuca_joint_ergodic_kronecker {d ℓ : ℕ}
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : Fin ℓ → X ≃ᵐ X) (hcomm : ∀ i j x, T i (T j x) = T j (T i x))
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {p : Fin ℓ → MvPolynomial (Fin d) ℤ}
    (hp0 : ∀ j, MvPolynomial.eval 0 (p j) = 0)
    (hp_ind : LinearIndependent ℚ fun j : Fin ℓ ↦
      MvPolynomial.map (Int.castRingHom ℚ) (p j))
    (f : Fin ℓ → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ)
    {Φ : ℕ → Finset (Fin d → ℤ)}
    (hΦ_ne : ∀ N, (Φ N).Nonempty)
    (hΦ : IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun N ↦ (Φ N : Set (Fin d → ℤ)))) :
    Tendsto (fun N ↦ eLpNorm (fun x ↦ ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N,
      ((∏ j : Fin ℓ, f j (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x)) -
        ∏ j : Fin ℓ,
          μ[f j | rationalKroneckerSigmaAlgebra (T j)]
            (((T j).toEquiv ^ MvPolynomial.eval n (p j)) x))) 2 μ) atTop (𝓝 0) := by
  sorry

end LeanEval.Dynamics.FrantzikinakisKucaJointErgodicity
