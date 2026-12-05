import TauCeti.AlgebraicTopology.Singular.Sphere
import EvalTools.Markers

/-!
# Hilton–James–Toda 2-Primary Degree-Commutation Obstruction for Higher Hopf Constructions

For every integer `r = n + 4 ≥ 4` and every norm-multiplicative `ℝ`-bilinear map
`μ : ℝ^r × ℝ^r → ℝ^r` (`‖μ(u, v)‖ = ‖u‖ ‖v‖`), the associated Euclidean Hopf construction
`H(μ) : S^{2r-1} → S^r` sends a unit vector `(x₀, x₁) ∈ S^{2r-1} ⊆ ℝ^{r + r}` to
`(‖x₀‖² - ‖x₁‖², 2 μ(x₀, x₁)) ∈ S^r ⊆ ℝ^{r + 1}`.

Unlike the complex Hopf fibration `S³ → S²` (which commutes up to homotopy with a reflection of
degree `-1` on `S²` via coordinatewise complex conjugation on `S³`), every higher Euclidean Hopf
construction (`r ≥ 4`) carries a nontrivial 2-primary unstable homotopy obstruction to commuting
with sphere self-maps: whenever continuous self-maps `f₁ : S^{2r-1} → S^{2r-1}` and
`f₂ : S^r → S^r` satisfy `H(μ) ∘ f₁ ≃ f₂ ∘ H(μ)`, their homological mapping degrees must satisfy
both the Hopf-invariant square law `deg(f₁) = deg(f₂)²` and the 2-primary congruence
`2r ∣ deg(f₂) (deg(f₂) - 1)`.

## References

* A. Hurwitz, *Über die Komposition der quadratischen Formen*, *Math. Ann.* **88** (1922), 1–25,
  `doi:10.1007/bf01448439`.
* H. Hopf, *Über die Abbildungen von Sphären auf Sphäre niedrigerer Dimension*, *Fund. Math.*
  **25** (1935), 427–440, `doi:10.4064/fm-25-1-427-440`.
* P. J. Hilton, *On the homotopy groups of the union of spheres*, *J. London Math. Soc.* **30**
  (1955), no. 2, 154–172, `doi:10.1112/jlms/s1-30.2.154`.
* I. M. James, *On the suspension sequence*, *Ann. of Math.* (2) **65** (1957), no. 1, 74–107,
  `doi:10.2307/1969666`.
* H. Toda, *Composition Methods in Homotopy Groups of Spheres*, Annals of Mathematics Studies
  **49**, Princeton University Press (1962), Chapter V.
* G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics **61**,
  Springer-Verlag (1978), `doi:10.1007/978-1-4612-6318-0`, ISBN 0-387-90336-4.
* J.-R. Kim and N. Oda, *The set of cyclic-element preserving maps*, *Topology Appl.* **160**
  (2013), no. 6, 794–805, Example 4.2, `doi:10.1016/j.topol.2013.02.002`.
-/

namespace LeanEval.AlgebraicTopology.HopfDegreeObstruction

open CategoryTheory Metric

/-- Homological mapping degree `deg(f) ∈ ℤ` of a continuous self-map `f` of the unit sphere of a
nontrivial finite-dimensional real normed space `E`: the unique integer `d` such that `f` acts as
`d • 𝟙` on the top reduced integral singular homology `H̃_{finrank ℝ E - 1}(S(E); ℤ)`. -/
noncomputable def sphereDegree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) : ℤ :=
  let n := Module.finrank ℝ E - 1
  let R := ModuleCat.of ℤ ℤ
  have hEF : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))]
  let e := TauCeti.reducedSingularHomologySphereIsoOfFinrankEq R hEF n ≪≫
    TauCeti.reducedSingularHomologySphereIso R (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
  (e.inv ≫ (TauCeti.reducedSingularHomologyFunctor R n).map (TopCat.ofHom f) ≫ e.hom).hom 1

/-- Projection onto the first `r` coordinates of `ℝ^{r + r}`. -/
def firstHalfBlock {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + r))) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i : Fin r ↦ x.ofLp (Fin.castAdd r i)

/-- Projection onto the last `r` coordinates of `ℝ^{r + r}`. -/
def secondHalfBlock {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + r))) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i : Fin r ↦ x.ofLp (Fin.natAdd r i)

/-- Ambient Euclidean map `ℝ^{r + r} → ℝ^{r + 1}` underlying the Hopf construction of a bilinear
map `μ : ℝ^r × ℝ^r → ℝ^r`, sending `(x₀, x₁)` to `(‖x₀‖² - ‖x₁‖², 2 μ(x₀, x₁))`. -/
noncomputable def euclideanHopfConstructionVec {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (x : EuclideanSpace ℝ (Fin (r + r))) : EuclideanSpace ℝ (Fin (r + 1)) :=
  WithLp.toLp 2 (Fin.cases (‖firstHalfBlock x‖ ^ 2 - ‖secondHalfBlock x‖ ^ 2)
    ((2 : ℝ) • μ (firstHalfBlock x) (secondHalfBlock x)).ofLp)

/-- The Euclidean Hopf construction `H(μ) : S^{2r-1} → S^r` associated to a norm-multiplicative
`ℝ`-bilinear map `μ : ℝ^r × ℝ^r → ℝ^r` (`‖μ u v‖ = ‖u‖ * ‖v‖`), sending a unit vector
`x = (x₀, x₁) ∈ S^{2r-1} ⊆ ℝ^{r + r}` to
`(‖x₀‖² - ‖x₁‖², 2 • μ x₀ x₁) ∈ S^r ⊆ ℝ^{r + 1}`. -/
noncomputable def euclideanHopfConstruction {r : ℕ}
    (μ : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (r + r))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1) where
  toFun x := ⟨euclideanHopfConstructionVec μ x.1, by
    rw [mem_sphere_zero_iff_norm]
    have hnorm_add : ‖firstHalfBlock x.1‖ ^ 2 + ‖secondHalfBlock x.1‖ ^ 2 = ‖x.1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
      rfl
    have hsq : ‖euclideanHopfConstructionVec μ x.1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
      have htail : (∑ i : Fin r, ‖(euclideanHopfConstructionVec μ x.1).ofLp i.succ‖ ^ 2) =
          ‖(2 : ℝ) • μ (firstHalfBlock x.1) (secondHalfBlock x.1)‖ ^ 2 :=
        (PiLp.norm_sq_eq_of_L2 (fun _ : Fin r ↦ ℝ)
          ((2 : ℝ) • μ (firstHalfBlock x.1) (secondHalfBlock x.1))).symm
      rw [htail]
      change ‖‖firstHalfBlock x.1‖ ^ 2 - ‖secondHalfBlock x.1‖ ^ 2‖ ^ 2 +
          ‖(2 : ℝ) • μ (firstHalfBlock x.1) (secondHalfBlock x.1)‖ ^ 2 = 1
      rw [Real.norm_eq_abs, sq_abs, norm_smul, Real.norm_ofNat, hμ]
      calc (‖firstHalfBlock x.1‖ ^ 2 - ‖secondHalfBlock x.1‖ ^ 2) ^ 2 +
            (2 * (‖firstHalfBlock x.1‖ * ‖secondHalfBlock x.1‖)) ^ 2
          = (‖firstHalfBlock x.1‖ ^ 2 + ‖secondHalfBlock x.1‖ ^ 2) ^ 2 := by ring
        _ = (‖x.1‖ ^ 2) ^ 2 := by rw [hnorm_add]
        _ = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2]; ring
    nlinarith [norm_nonneg (euclideanHopfConstructionVec μ x.1)]⟩
  continuous_toFun := by
    have hcont : Continuous (euclideanHopfConstructionVec μ) := by
      let μc := LinearMap.mkContinuous₂ μ 1 fun u v ↦ by rw [one_mul, hμ]
      have c0 : Continuous (firstHalfBlock (r := r)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp
          (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (r + r) ↦ ℝ) (Fin.castAdd r i))
      have c1 : Continuous (secondHalfBlock (r := r)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp
          (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (r + r) ↦ ℝ) (Fin.natAdd r i))
      have cmul : Continuous (fun x : EuclideanSpace ℝ (Fin (r + r)) ↦
          (2 : ℝ) • μ (firstHalfBlock x) (secondHalfBlock x)) :=
        (continuous_const (y := (2 : ℝ))).smul (μc.continuous₂.comp (c0.prodMk c1))
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (r + 1) ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact (c0.norm.pow 2).sub (c1.norm.pow 2)
      · exact (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).comp cmul
    exact (hcont.comp continuous_subtypeVal).subtype_mk _

/-- **Hilton–James–Toda 2-primary degree-commutation obstruction for higher Euclidean Hopf
constructions** (Hurwitz 1922; Hopf 1935; Hilton 1955; James 1957; Toda 1962, Ch. V;
Whitehead 1978; Kim–Oda 2013, Example 4.2): for every `r = n + 4 ≥ 4` and every
norm-multiplicative `ℝ`-bilinear map `μ : ℝ^r × ℝ^r → ℝ^r` (`‖μ u v‖ = ‖u‖ * ‖v‖`), if
continuous self-maps `f₁ : S^{2r-1} → S^{2r-1}` and `f₂ : S^r → S^r` satisfy
`H(μ) ∘ f₁ ≃ f₂ ∘ H(μ)`, then `deg(f₁) = deg(f₂)²` and `2r ∣ deg(f₂) * (deg(f₂) - 1)`. -/
@[eval_problem]
theorem euclideanHopfConstruction_homotopic_comp_degree_obstruction
    {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin (n + 4)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 4)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 4)))
    (hμ : ∀ u v, ‖μ u v‖ = ‖u‖ * ‖v‖)
    (f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin ((n + 4) + (n + 4)))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin ((n + 4) + (n + 4)))) 1))
    (f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 4 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 4 + 1))) 1))
    (h : ((euclideanHopfConstruction μ hμ).comp f₁).Homotopic
      (f₂.comp (euclideanHopfConstruction μ hμ))) :
    sphereDegree f₁ = sphereDegree f₂ ^ 2 ∧
      (2 * ((n + 4 : ℕ) : ℤ)) ∣ sphereDegree f₂ * (sphereDegree f₂ - 1) := by
  sorry

end LeanEval.AlgebraicTopology.HopfDegreeObstruction
