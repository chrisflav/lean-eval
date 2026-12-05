import Mathlib
import TauCeti.Geometry.Lie.Adjoint.Basic
import TauCeti.MeasureTheory.Group.Lattice
import EvalTools.Markers

/-!
# Shah's Multi-Parameter Unipotent Product Equidistribution Theorem

This file formalizes Shah's multi-parameter unipotent product equidistribution theorem on
homogeneous spaces $G / \Gamma$ of connected finite-dimensional real Lie groups.

Let $G$ be a connected, finite-dimensional, smooth, boundaryless, Hausdorff, second-countable real
Lie group, $\Gamma \le G$ a lattice with respect to a bi-invariant Haar measure $\mu$
(`Subgroup.IsLattice`), and $\varphi_0, \dots, \varphi_{k-1} : \mathbb{R} \to G$ a finite family
of continuous $\mathrm{Ad}$-unipotent one-parameter subgroups generating
$U = \langle \varphi_0(\mathbb{R}), \dots, \varphi_{k-1}(\mathbb{R}) \rangle \le G$. Then for
every $x \in G / \Gamma$, there exist a closed connected subgroup $L \le G$ containing $U$ and a
$U$-ergodic, $L$-invariant Borel probability measure $\nu$ on $G / \Gamma$ with
$\overline{U \cdot x} = L \cdot x$ such that the normalized $k$-dimensional box averages
$$
  T^{-k} \int_{(0, T]^k} \psi(\varphi_0(t_0) \cdots \varphi_{k-1}(t_{k-1}) \cdot x) \, dt_0 \cdots dt_{k-1}
$$
converge to $\int_{G / \Gamma} \psi \, d\nu$ as $T \to +\infty$ for every bounded continuous
observable $\psi \in C_b(G / \Gamma, \mathbb{R})$.

## References

* N. A. Shah, *Limit distributions of polynomial trajectories on homogeneous spaces*,
  Duke Math. J. **75** (1994), no. 3, 711–732, Section 1.
  DOI: `10.1215/S0012-7094-94-07521-2`.
* M. Ratner, *Raghunathan's topological conjecture and distributions of unipotent flows*,
  Duke Math. J. **63** (1991), no. 1, 235–280, Theorems A and B.
  DOI: `10.1215/S0012-7094-91-06311-8`.
-/

namespace LeanEval.Dynamics.ShahUnipotentProductEquidistribution

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold Pointwise

/-- An element `u` of a real `C¹` Lie group `G` is **$\mathrm{Ad}$-unipotent** if the linear
operator $\mathrm{Ad}_u - \mathrm{id}$ on `GroupLieAlgebra I G` is nilpotent. -/
def IsAdUnipotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
    (u : G) : Prop :=
  IsNilpotent (TauCeti.Lie.adjointContinuousLinearMap (I := I) u -
    ContinuousLinearMap.id ℝ (GroupLieAlgebra I G))

/-- **Shah's Multi-Parameter Unipotent Product Equidistribution Theorem** (Shah 1994, Duke Math. J.
**75**, no. 3, 711–732, Section 1; generalizing Ratner 1991, Duke Math. J. **63**, no. 1, 235–280,
Theorems A and B).

Let `G` be a connected, finite-dimensional, smooth, boundaryless, Hausdorff, second-countable real
Lie group, `Γ ≤ G` a lattice with respect to a bi-invariant Haar measure `μ` (`Γ.IsLattice μ`),
and `φ : Fin k → (Multiplicative ℝ →* G)` a finite family of continuous `Ad`-unipotent
one-parameter subgroups generating `U = Subgroup.closure (⋃ i, (φ i).range)`. Then for every
`x : G ⧸ Γ`, there exist a closed connected subgroup `L ≤ G` containing `U` and a `U`-ergodic,
`L`-invariant Borel probability measure `ν` on `G ⧸ Γ` with `closure (U • x) = L • x` such that
the normalized box averages
`T⁻¹ ^ k * ∫ t in (0, T]^k, ψ (φ 0 (t 0) * ... * φ (k-1) (t (k-1)) • x)` converge to
`∫ y, ψ y ∂ν` as `T → +∞` for every bounded continuous observable
`ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ`. -/
@[eval_problem]
theorem shah_unipotentProductEquidistribution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [ConnectedSpace G] {μ : Measure G} {Γ : Subgroup G} (hΓ : Γ.IsLattice μ)
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {k : ℕ} (φ : Fin k → (Multiplicative ℝ →* G))
    (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_unip : ∀ i (t : Multiplicative ℝ), IsAdUnipotent I (φ i t)) (x : G ⧸ Γ) :
    ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
      Subgroup.closure (⋃ i : Fin k, ((φ i).range : Set G)) ≤ L ∧
      IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
      closure (MulAction.orbit
        (Subgroup.closure (⋃ i : Fin k, ((φ i).range : Set G))) x) =
        MulAction.orbit L x ∧
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
      ErgodicSMul (Subgroup.closure (⋃ i : Fin k, ((φ i).range : Set G))) (G ⧸ Γ) ν ∧
      ∀ ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ,
        Tendsto (fun T : ℝ ↦ T⁻¹ ^ k *
          ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) T),
            ψ ((List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod • x))
          atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  sorry

end LeanEval.Dynamics.ShahUnipotentProductEquidistribution
