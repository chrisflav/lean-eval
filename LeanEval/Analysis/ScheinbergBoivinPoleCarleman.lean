import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import EvalTools.Markers

/-!
# Scheinberg–Gauthier–Boivin Localized Carleman Approximation with Prescribed Poles

On an open (connected, noncompact, Hausdorff, second-countable) Riemann surface `X`, given a proper
closed subset `E ⊆ X` (`E ≠ Set.univ`) and a prescribed pole set `P ⊆ Eᶜ`, we characterize when
every locally holomorphically approximable function `f : X → ℂ` on `E` admits Carleman
approximation (pointwise approximation within any positive continuous error function `ε : X → ℝ`
on `E`) by functions holomorphic on open neighborhoods `Ω ⊇ E` with `Ωᶜ ⊆ P`.

This unified theorem (combining results of Bishop 1958, Scheinberg 1978, 1979, and Boivin 1986)
states that `E` admits such prescribed-pole Carleman approximation if and only if:
1. `E` has no holes avoiding `P` (`holesAvoiding E P = ∅`),
2. `E` satisfies the bounded exhaustion hull (BEH) property relative to `P`
   (`HasBEHPropertyAvoiding E P`), and
3. `E` satisfies Gauthier's condition `(G)` (`HasConditionG E`).

Specializing to `P = ∅` recovers Boivin's characterization of holomorphic Carleman approximation
sets on open Riemann surfaces; specializing to `P = Eᶜ` recovers localized neighborhood
holomorphization (including Bishop's local Mergelyan theorem on compact sets).
-/

open scoped Manifold Topology

namespace LeanEval.Analysis.ScheinbergBoivinPoleCarleman

/-- The **holes** of a subset `E` of a topological space `X`: the points of `Eᶜ` whose connected
component in `Eᶜ` has compact closure. -/
def holes {X : Type*} [TopologicalSpace X] (E : Set X) : Set X :=
  {x ∈ Eᶜ | IsCompact (closure (connectedComponentIn Eᶜ x))}

/-- The **holes of `E` avoiding `P`**: points in `holes E` whose connected component in `Eᶜ` is
disjoint from `P`. -/
def holesAvoiding {X : Type*} [TopologicalSpace X] (E P : Set X) : Set X :=
  {x ∈ holes E | Disjoint (connectedComponentIn Eᶜ x) P}

/-- A closed set `E` has the **BEH property relative to `P`** if for every compact `K`, the union
of holes of `E ∪ K` disjoint from `P` has compact closure. -/
def HasBEHPropertyAvoiding {X : Type*} [TopologicalSpace X] (E P : Set X) : Prop :=
  IsClosed E ∧ ∀ K : Set X, IsCompact K → IsCompact (closure (holesAvoiding (E ∪ K) P))

/-- A closed set `E` satisfies **Gauthier's condition `(G)`** if every compact set `K` is contained
in a compact set `Q` such that no connected component of `interior E` meets both `K` and `Qᶜ`. -/
def HasConditionG {X : Type*} [TopologicalSpace X] (E : Set X) : Prop :=
  IsClosed E ∧
    ∀ K : Set X, IsCompact K →
      ∃ Q : Set X, IsCompact Q ∧ K ⊆ Q ∧
        ∀ p ∈ interior E,
          ¬ ((connectedComponentIn (interior E) p ∩ K).Nonempty ∧
            (connectedComponentIn (interior E) p ∩ Qᶜ).Nonempty)

/-- A function `f : X → ℂ` is **locally holomorphically approximable on `E`** if `f` is continuous
on `E` and every point `p ∈ E` admits a neighborhood `N ∈ 𝓝 p` on which `f|_{E ∩ N}` can be
uniformly approximated by functions holomorphic on open neighborhoods of `E ∩ N`. -/
def IsLocallyHolomorphicApproxOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → ℂ) (E : Set X) : Prop :=
  ContinuousOn f E ∧
    ∀ p ∈ E, ∃ N ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε →
      ∃ (U : Set X) (g : X → ℂ), IsOpen U ∧ E ∩ N ⊆ U ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U ∧ ∀ q ∈ E ∩ N, ‖g q - f q‖ < ε

/-- A closed subset `E` is a **prescribed-pole Carleman approximation set relative to `P`** if
every locally holomorphically approximable function `f` on `E` and every positive continuous error
function `ε` on `E` admit an open neighborhood `Ω ⊇ E` with `Ωᶜ ⊆ P` and a holomorphic function
`h` on `Ω` satisfying `‖h p - f p‖ < ε p` for all `p ∈ E`. -/
def IsPoleCarlemanApproxSet {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (E P : Set X) : Prop :=
  IsClosed E ∧
    ∀ f : X → ℂ, IsLocallyHolomorphicApproxOn f E →
      ∀ ε : X → ℝ, ContinuousOn ε E → (∀ p ∈ E, 0 < ε p) →
        ∃ (Ω : Set X) (h : X → ℂ), IsOpen Ω ∧ E ⊆ Ω ∧ Ωᶜ ⊆ P ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h Ω ∧ ∀ p ∈ E, ‖h p - f p‖ < ε p

/-- **Scheinberg–Gauthier–Boivin Localized Carleman Approximation Theorem with Prescribed Poles**
(E. Bishop, *Subalgebras of functions on a Riemann surface*, *Pacific J. Math.* **8** (1958),
no. 1, 29–50, Theorems 5–6, `doi:10.2140/pjm.1958.8.29`; S. Scheinberg, *Uniform approximation by
functions analytic on a Riemann surface*, *Ann. of Math.* (2) **108** (1978), no. 2, 257–298,
`doi:10.2307/1971167`; S. Scheinberg, *Uniform approximation by meromorphic functions having
prescribed poles*, *Math. Ann.* **243** (1979), no. 1, 83–93, `doi:10.1007/BF01420209`; A. Boivin,
*Carleman approximation on Riemann surfaces*, *Math. Ann.* **275** (1986), no. 1, 57–70,
Theorems 1–2, `doi:10.1007/BF01458583`): on an open (connected, noncompact, Hausdorff,
second-countable) Riemann surface `X`, given a proper closed subset `E ≠ Set.univ` and a prescribed
pole set `P ⊆ Eᶜ`, every locally holomorphically approximable function on `E` admits Carleman
approximation by functions holomorphic on open neighborhoods `Ω ⊇ E` with `Ωᶜ ⊆ P` if and only if
`E` has no holes avoiding `P`, satisfies the BEH property relative to `P`, and satisfies
Gauthier's condition `(G)`. -/
@[eval_problem]
theorem pole_carleman_approx_iff
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X)
    {E P : Set X} (hE : IsClosed E) (hProper : E ≠ Set.univ) (hP : P ⊆ Eᶜ) :
    IsPoleCarlemanApproxSet E P ↔
      holesAvoiding E P = ∅ ∧ HasBEHPropertyAvoiding E P ∧ HasConditionG E := by
  sorry

end LeanEval.Analysis.ScheinbergBoivinPoleCarleman
