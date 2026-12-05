import Mathlib
import EvalTools.Markers

/-!
# Aspherical Toral Rigidity Theorem

Every compact, connected, Hausdorff topological `n`-manifold `M` without boundary that admits a
contractible universal cover and has free abelian fundamental group of rank `n` is homeomorphic to
the `n`-dimensional torus `(ℝ / ℤ)^n` (`UnitAddTorus (Fin n)`).

This is the topological Borel conjecture for free abelian groups `ℤ^n`, unifying classical
topological rigidity of closed aspherical `K(ℤ^n, 1)` manifolds across all dimensions:
- `n = 0`: every connected `0`-manifold is a singleton;
- `n = 1`: classification of closed `1`-manifolds;
- `n = 2`: Radó's triangulation theorem and classification of closed surfaces (Moise, 1977);
- `n = 3`: Moise's triangulation theorem, Perelman's resolution of the Poincaré conjecture
  (Kleiner–Lott, 2008), and Waldhausen's rigidity theorem for Haken `3`-manifolds (Waldhausen,
  1968; Hempel, 2004);
- `n = 4`: topological surgery for good fundamental groups (Freedman–Quinn, 1990);
- `n ≥ 5`: high-dimensional topological surgery and Shaneson splitting (Hsiang–Wall, 1969;
  Wall, 1970/1999).
-/

namespace LeanEval.Dynamics.AsphericalToralRigidity

universe u

/-- A map `P : E → M` is a universal covering map if it is a covering map from a simply connected,
locally path-connected space `E` onto a path-connected space `M`. -/
def IsUniversalCoveringMap {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    (P : E → M) : Prop :=
  IsCoveringMap P ∧ SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E ∧ PathConnectedSpace M

/-- A topological space `M` admits a contractible universal cover if there exist a contractible
space `E` (in the same universe as `M`) and a universal covering map `P : E → M`. -/
def AdmitsContractibleUniversalCover (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (P : E → M),
    ContractibleSpace E ∧ IsUniversalCoveringMap P

/-- A topological space `M` has free abelian fundamental group of rank `n` if it is path-connected
and its fundamental group at every basepoint is isomorphic to `ℤ^n`. -/
def HasFreeAbelianFundamentalGroup (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  PathConnectedSpace M ∧
    ∀ x₀ : M, Nonempty (FundamentalGroup M x₀ ≃* Multiplicative (Fin n → ℤ))

/-- **Aspherical Toral Rigidity Theorem** (Radó, Moise, Waldhausen–Perelman, Freedman–Quinn,
Hsiang–Wall, Wall): every compact, connected, Hausdorff topological `n`-manifold `M` without
boundary admitting a contractible universal cover and having free abelian fundamental group of
rank `n` is homeomorphic to the `n`-dimensional torus `UnitAddTorus (Fin n) = (ℝ / ℤ)^n`. -/
@[eval_problem]
theorem nonempty_homeomorph_unitAddTorus_of_aspherical (n : ℕ) (M : Type u)
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hcov : AdmitsContractibleUniversalCover M)
    (hfg : HasFreeAbelianFundamentalGroup n M) :
    Nonempty (M ≃ₜ UnitAddTorus (Fin n)) := by
  sorry

end LeanEval.Dynamics.AsphericalToralRigidity
