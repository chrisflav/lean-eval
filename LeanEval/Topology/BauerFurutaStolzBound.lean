import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
import EvalTools.Markers

namespace LeanEval.Topology.BauerFurutaStolzBound

open CategoryTheory
open scoped ContDiff Manifold TensorProduct

/-!
# $\mathrm{Pin}(2)$-Equivariant $10/8 + 4$ Bound for Smooth Simply Connected Spin $4$-Manifolds

Let `(M, o)` be a closed, simply connected, oriented smooth `4`-manifold whose integral intersection
form `Q_M(α, β) = ⟨α ⌣ β, [M]⟩` on `H²(M; ℤ)` is even. Because `M` is simply connected, `H²(M; ℤ)`
is torsion-free and `Q_M` is even if and only if the second Stiefel–Whitney class `w₂(M)` vanishes,
i.e., `M` is spin. By Rohlin's theorem, the signature `σ(M, o) = b₂⁺(M, o) - b₂⁻(M, o)` is
divisible by `16`.

When `|σ(M, o)| = 16k` with `k ≥ 1`:
* Furuta (2001) proved the `10/8 + 2` bound `b₂(M) ≥ (10/8)|σ(M, o)| + 2`, equivalently
  `10|σ(M, o)| + 16 ≤ 8 b₂(M)` (sharp for the `K3` surface at `k = 1`, where `|σ| = 16`, `b₂ = 22`).
* Furuta–Kametani–Matsue (2001) proved the `10/8 + 4` refinement `b₂(M) ≥ (10/8)|σ(M, o)| + 4` for
  `k = 2` (`|σ| = 32`, `b₂ ≥ 44`, sharp for `K3 # K3`), and Hopkins–Lin–Shi–Xu (2022) established
  the `10/8 + 4` bound for general `k ≥ 2` via Bauer–Furuta's `Pin(2)`-equivariant stable
  cohomotopy refinement of the Seiberg–Witten equations and the `Pin(2)`-equivariant Mahowald
  invariant.

This challenge states the combined `Pin(2)`-equivariant bound using the capped `4`-periodic Stolz
offset `min (stolzOffsetFour k) 2`, which equals `1` for `k ≡ 0, 1 (mod 4)` (giving
`10|σ| + 16 ≤ 8 b₂`) and `2` for `k ≡ 2, 3 (mod 4)` (giving `10|σ| + 32 ≤ 8 b₂`).

## References

* M. Furuta, "Monopole equation and the `11/8`-conjecture", *Math. Res. Lett.* 8 (2001), no. 3,
  279–291, Theorem 1, DOI `10.4310/mrl.2001.v8.n3.a5`.
* M. Furuta, Y. Kametani, and H. Matsue, "Spin `4`-manifolds with signature `= -32`",
  *Math. Res. Lett.* 8 (2001), no. 3, 293–301, DOI `10.4310/mrl.2001.v8.n3.a6`.
* S. Bauer and M. Furuta, "A stable cohomotopy refinement of Seiberg–Witten invariants: I",
  *Invent. Math.* 155 (2004), no. 1, 1–19, DOI `10.1007/s00222-003-0288-5`.
* S. Stolz, "The level of real projective spaces", *Comment. Math. Helv.* 64 (1989), 661–674,
  DOI `10.1007/bf02564700`.
* M. J. Hopkins, J. Lin, X. D. Shi, and Z. Xu, "Intersection forms of spin `4`-manifolds and the
  `Pin(2)`-equivariant Mahowald invariant", *Comm. Amer. Math. Soc.* 2 (2022), 22–132,
  DOI `10.1090/cams/4`.
-/

/-- The integral intersection form `Q_M(α, β) = ⟨α ⌣ β, [M]⟩` on `H²(M; ℤ)` of a closed oriented
`4`-manifold `(M, o)`. -/
noncomputable def intersectionForm
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    LinearMap.BilinForm ℤ ((TopCat.of M).integralCohomology 2) :=
  LinearMap.mk₂ ℤ
    (fun α β ↦ o.evalFundamentalClass (finrank_euclideanSpace_fin (n := 4)) (ModuleCat.of ℤ ℤ)
      (ContinuousMap.id M) ((TopCat.of M).integralCup 2 2 4 rfl α β))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Positive index of inertia `b₂⁺(M, o)` of the rationalized intersection form of `(M, o)`. -/
noncomputable def b2Pos
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) : ℕ :=
  _root_.sigPos ((intersectionForm o).baseChange ℚ).toQuadraticMap

/-- Negative index of inertia `b₂⁻(M, o)` of the rationalized intersection form of `(M, o)`. -/
noncomputable def b2Neg
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) : ℕ :=
  _root_.sigNeg ((intersectionForm o).baseChange ℚ).toQuadraticMap

/-- Signature `σ(M, o) = b₂⁺(M, o) - b₂⁻(M, o)` of a closed oriented `4`-manifold `(M, o)`. -/
noncomputable def signature
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) : ℤ :=
  (b2Pos o : ℤ) - (b2Neg o : ℤ)

/-- Second Betti number `b₂(M) = dim_ℚ (ℚ ⊗[ℤ] H²(M; ℤ))`. -/
noncomputable def b2 (M : Type) [TopologicalSpace M] : ℕ :=
  Module.finrank ℚ (ℚ ⊗[ℤ] (TopCat.of M).integralCohomology 2)

/-- The `4`-periodic Stolz offset governing the `ℤ/2ℤ`-level of `ℝP^{4k-1}`, equal to `1` for
`k ≡ 0, 1 (mod 4)`, `2` for `k ≡ 2 (mod 4)`, and `3` for `k ≡ 3 (mod 4)`. -/
def stolzOffsetFour (k : ℕ) : ℕ :=
  if k % 4 = 0 ∨ k % 4 = 1 then 1
  else if k % 4 = 2 then 2
  else 3

/-- **`Pin(2)`-Equivariant `10/8 + 4` Refinement** (Furuta 2001, Theorem 1; Furuta–Kametani–Matsue
2001; Bauer–Furuta 2004; Hopkins–Lin–Shi–Xu 2022): every closed, simply connected, oriented smooth
`4`-manifold `(M, o)` with even intersection form and `|σ(M, o)| = 16k` (`k ≥ 1`) satisfies
`10|σ(M, o)| + 16 min(stolzOffsetFour k, 2) ≤ 8 b₂(M)`, yielding Furuta's `10/8 + 2` bound
(`10|σ| + 16 ≤ 8 b₂`) for `k ≡ 0, 1 (mod 4)` and the `10/8 + 4` bound (`10|σ| + 32 ≤ 8 b₂`) for
`k ≡ 2, 3 (mod 4)`. -/
@[eval_problem]
theorem bauer_furuta_stolz_bound
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M]
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (heven : ∀ x : (TopCat.of M).integralCohomology 2, Even (intersectionForm o x x))
    {k : ℕ} (hk : 1 ≤ k) (hsig : |signature o| = 16 * (k : ℤ)) :
    10 * |signature o| + 16 * min (stolzOffsetFour k : ℤ) 2 ≤ 8 * (b2 M : ℤ) := by
  sorry

end LeanEval.Topology.BauerFurutaStolzBound
