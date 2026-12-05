import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import EvalTools.Markers

/-!
# Koymans–Rome Bilinear Large Sieve for Power-Residue Kernels over Number Fields

This module formalizes the abstract bilinear large sieve inequality for $\ell$-th power-residue
kernels over an arbitrary number field $K$ due to P. Koymans and N. Rome (2024), *Compositio
Mathematica* **160** (6), 1304–1348, Proposition 4.3 (building on P. Koymans and D. Milovic (2019),
*IMRN* **2019** (23), 7406–7427, §3.3).

## Formalization overview

- `coprimeSubmonoid K M`: the multiplicative submonoid of nonzero algebraic integers in
  $\mathcal{O}_K$ coprime to $\langle M \rangle$.
- `FreeUnitBasis K`, `unitLogProj`, `coneFundDomain`: a torsion-free unit complement basis from
  Dirichlet's unit theorem and its logarithmic cone fundamental domain
  $\mathcal{F} \subseteq \mathcal{O}_K \setminus \{0\}$. Since $\mathcal{F}$ is invariant under
  the finite torsion subgroup $\mu(K)$ (being the disjoint union $\bigsqcup_{t \in \mu(K)} t \cdot
  \mathcal{D}$ of all torsion translates of a full $\mathcal{O}_K^\times$-fundamental domain
  $\mathcal{D}$), bounding the bilinear sum over $\mathcal{F}(X) \times \mathcal{F}(Y)$ for all
  $\|\alpha\|_\infty, \|\beta\|_\infty \le 1$ is equivalent (up to the constant $|\mu(K)|^2$,
  absorbed into $C_{\mathrm{imp}}$) to bounding the individual torsion translates
  $B(X, Y, \delta, \varepsilon, t_1, t_2)$ of Koymans–Rome (2024, Proposition 4.3).
- `IsPowerResidueKernel`: the six axioms on a kernel $\gamma$ and bad norm set
  $A_{\mathrm{bad}} \subseteq \mathbb{N}$ (values in $\{0\} \cup \mu_\ell$, complete
  multiplicativity in both variables, right periodicity modulo $M \cdot N(\langle w \rangle)$,
  complete coprime character-sum cancellation outside $A_{\mathrm{bad}}$, and power-saving
  sparsity $\#(A_{\mathrm{bad}} \cap [1, X]) \le C_1 X^{1 - C_2}$).
- `koymans_rome_bilinear_large_sieve`: the main bilinear large sieve bound.

## References

* P. Koymans and N. Rome, *Weak approximation on the norm one torus*, Compositio Math. **160**
  (2024), no. 6, 1304–1348, Proposition 4.3, DOI `10.1112/s0010437x24007103`.
* P. Koymans and D. Milovic, *On the 16-rank of class groups of $\mathbb{Q}(\sqrt{-2p})$ for
  primes $p \equiv 1 \bmod 4$*, Int. Math. Res. Not. IMRN **2019** (2019), no. 23, 7406–7427, §3.3,
  DOI `10.1093/imrn/rnx316`.
-/

open scoped NumberField

universe u

namespace LeanEval.NumberTheory.KoymansRomeBilinearLargeSieve

section CoprimeSubmonoid

/-- Multiplicative submonoid of nonzero algebraic integers in $\mathcal{O}_K$ coprime to
$\langle M \rangle$. -/
def coprimeSubmonoid (K : Type u) [Field K] [NumberField K] (M : ℕ) : Submonoid (𝓞 K) where
  carrier := {α : 𝓞 K | α ≠ 0 ∧ IsCoprime (Ideal.span {α}) (Ideal.span {(M : 𝓞 K)})}
  one_mem' := ⟨one_ne_zero, Ideal.isCoprime_iff_sup_eq.mpr (by simp [Ideal.span_singleton_one])⟩
  mul_mem' := fun {α β} ⟨hα0, hα⟩ ⟨hβ0, hβ⟩ ↦
    ⟨mul_ne_zero hα0 hβ0, Ideal.span_singleton_mul_span_singleton α β ▸ hα.mul_left hβ⟩

variable {K : Type u} [Field K] [NumberField K]

/-- The absolute norm of $\langle w \rangle$ is at least $1$ for $w \in \mathrm{coprimeSubmonoid}$. -/
theorem pos_absNorm_of_mem_coprimeSubmonoid {M : ℕ} (w : coprimeSubmonoid K M) :
    1 ≤ Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) :=
  Nat.pos_of_ne_zero <| by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact w.2.1

end CoprimeSubmonoid

section ConeFundDomain

/-- Torsion-free unit complement generators in $\mathcal{O}_K^\times$ paired with the corresponding
$\mathbb{Z}$-basis of `NumberField.Units.unitLattice K`. -/
structure FreeUnitBasis (K : Type u) [Field K] [NumberField K] where
  /-- Generators of a free complement to $\mu(K)$ inside $\mathcal{O}_K^\times$. -/
  units : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ
  /-- Corresponding $\mathbb{Z}$-basis of the logarithmic unit lattice. -/
  basis : Module.Basis (Fin (NumberField.Units.rank K)) ℤ (NumberField.Units.unitLattice K)
  /-- Compatibility between `basis` and `units` under `NumberField.Units.logEmbedding`. -/
  log_units : ∀ i, (basis i : NumberField.Units.dirichletUnitTheorem.logSpace K) =
    NumberField.Units.logEmbedding K (Additive.ofMul (units i))

/-- Trace-normalized logarithmic projection of $\alpha \in \mathcal{O}_K$ into `logSpace K`. -/
noncomputable def unitLogProj (K : Type u) [Field K] [NumberField K] (α : 𝓞 K) :
    NumberField.Units.dirichletUnitTheorem.logSpace K :=
  fun w ↦ (NumberField.InfinitePlace.mult w.val : ℝ) *
    (Real.log (w.val (α : K)) -
      Real.log |(Algebra.norm ℚ (α : K) : ℝ)| / (Module.finrank ℚ K : ℝ))

variable {K : Type u} [Field K] [NumberField K]

/-- Induced $\mathbb{R}$-basis of `logSpace K` associated to a `FreeUnitBasis`. -/
noncomputable def FreeUnitBasis.realBasis (b : FreeUnitBasis K) :
    Module.Basis (Fin (NumberField.Units.rank K)) ℝ
      (NumberField.Units.dirichletUnitTheorem.logSpace K) := by
  classical exact b.basis.ofZLatticeBasis ℝ (NumberField.Units.unitLattice K)

/-- Evaluation of `b.realBasis` on a basis index. -/
theorem FreeUnitBasis.realBasis_apply (b : FreeUnitBasis K)
    (i : Fin (NumberField.Units.rank K)) :
    b.realBasis i = NumberField.Units.logEmbedding K (Additive.ofMul (b.units i)) := by
  classical dsimp [realBasis]; rw [Module.Basis.ofZLatticeBasis_apply, b.log_units]

/-- `unitLogProj` vanishes at $0$. -/
theorem unitLogProj_zero : unitLogProj K 0 = 0 := by
  ext w; simp [unitLogProj]

/-- Multiplying $\alpha \ne 0$ by a unit $u$ translates `unitLogProj` by `logEmbedding u`. -/
theorem unitLogProj_unit_mul {α : 𝓞 K} (hα : α ≠ 0) (u : (𝓞 K)ˣ) :
    unitLogProj K ((u : 𝓞 K) * α) =
      NumberField.Units.logEmbedding K (Additive.ofMul u) + unitLogProj K α := by
  have hαK : (α : K) ≠ 0 := NumberField.RingOfIntegers.coe_injective.ne hα
  have hunorm : |(Algebra.norm ℚ (u : K) : ℝ)| = 1 := by exact_mod_cast NumberField.Units.norm K u
  ext w
  rw [Pi.add_apply, unitLogProj, unitLogProj,
    NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
  have hcoe : (((u : 𝓞 K) * α : 𝓞 K) : K) = (u : K) * (α : K) := rfl
  rw [hcoe, map_mul, Real.log_mul (NumberField.Units.pos_at_place u w.val).ne'
    (w.val.pos_iff.mpr hαK).ne', map_mul, Rat.cast_mul, abs_mul, hunorm, one_mul]
  ring

/-- `unitLogProj` is invariant under multiplication by torsion units. -/
theorem unitLogProj_torsion_mul (t : NumberField.Units.torsion K) (α : 𝓞 K) :
    unitLogProj K (((t : (𝓞 K)ˣ) : 𝓞 K) * α) = unitLogProj K α := by
  by_cases hα : α = 0
  · subst hα; simp [unitLogProj_zero]
  · rw [unitLogProj_unit_mul hα,
      NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mpr t.2, zero_add]

/-- Fundamental cone domain $\mathcal{F} \subseteq \mathcal{O}_K \setminus \{0\}$ cut out by
half-open coordinates $[0, 1)^{\mathrm{rank}(K)}$ of `unitLogProj` in `b.realBasis`. -/
def coneFundDomain (b : FreeUnitBasis K) : Set (𝓞 K) :=
  {α : 𝓞 K | α ≠ 0 ∧ ∀ i : Fin (NumberField.Units.rank K),
    b.realBasis.repr (unitLogProj K α) i ∈ Set.Ico (0 : ℝ) 1}

/-- Action of the free unit complement on coordinates of `unitLogProj` in `b.realBasis`. -/
theorem repr_unitLogProj_prod_zpow_mul (b : FreeUnitBasis K)
    (e : Fin (NumberField.Units.rank K) → ℤ) {α : 𝓞 K} (hα : α ≠ 0)
    (i : Fin (NumberField.Units.rank K)) :
    b.realBasis.repr (unitLogProj K (((∏ j, b.units j ^ e j : (𝓞 K)ˣ) : 𝓞 K) * α)) i =
      (e i : ℝ) + b.realBasis.repr (unitLogProj K α) i := by
  rw [unitLogProj_unit_mul hα, map_add, Finsupp.add_apply]; congr 1
  have hlog : NumberField.Units.logEmbedding K (Additive.ofMul (∏ j, b.units j ^ e j)) =
      ∑ j, (e j : ℝ) • b.realBasis j := by
    rw [ofMul_prod, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ofMul_zpow, map_zsmul, ← b.realBasis_apply, Int.cast_smul_eq_zsmul]
  rw [hlog, b.realBasis.repr_sum_self]

/-- Every nonzero algebraic integer has a unique free-unit orbit representative in
`coneFundDomain b`. -/
theorem existsUnique_vOrbit_mem_coneFundDomain (b : FreeUnitBasis K) {α : 𝓞 K} (hα : α ≠ 0) :
    ∃! e : Fin (NumberField.Units.rank K) → ℤ,
      (((∏ i, b.units i ^ e i : (𝓞 K)ˣ) : 𝓞 K) * α) ∈ coneFundDomain b := by
  let c : Fin (NumberField.Units.rank K) → ℝ := fun i ↦ b.realBasis.repr (unitLogProj K α) i
  refine ⟨fun i ↦ -⌊c i⌋, ?_, fun e he ↦ ?_⟩
  · refine ⟨mul_ne_zero (Units.ne_zero _) hα, fun i ↦ ?_⟩
    rw [repr_unitLogProj_prod_zpow_mul b _ hα i, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (c i)], by linarith [Int.lt_floor_add_one (c i)]⟩
  · ext i; have hi := he.2 i
    rw [repr_unitLogProj_prod_zpow_mul b e hα i] at hi
    have hfl : ⌊c i⌋ = -e i :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hi.1], by push_cast; linarith [hi.2]⟩
    omega

/-- Only finitely many elements of `coneFundDomain b` generate a given ideal `I`. -/
theorem coneFundDomain_principal_fiber_finite (b : FreeUnitBasis K) (I : Ideal (𝓞 K)) :
    ({d : 𝓞 K | d ∈ coneFundDomain b ∧ Ideal.span {d} = I}).Finite := by
  classical
  by_cases hne : ({d : 𝓞 K | d ∈ coneFundDomain b ∧ Ideal.span {d} = I}).Nonempty
  · obtain ⟨d₀, hd₀_cone, hd₀_span⟩ := hne
    have hd₀_ne : d₀ ≠ 0 := hd₀_cone.1
    refine (Set.finite_univ.image fun ζ : NumberField.Units.torsion K ↦
      (((ζ : (𝓞 K)ˣ) : 𝓞 K) * d₀)).subset fun d ⟨hd_cone, hd_span⟩ ↦ ?_
    obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp (hd₀_span.trans hd_span.symm)
    have hv_mem : NumberField.Units.logEmbedding K (Additive.ofMul u) ∈
        NumberField.Units.unitLattice K := Submodule.mem_map_of_mem trivial
    let e : Fin (NumberField.Units.rank K) → ℤ := fun i ↦
      b.basis.repr ⟨NumberField.Units.logEmbedding K (Additive.ofMul u), hv_mem⟩ i
    let w_e : (𝓞 K)ˣ := ∏ i, b.units i ^ e i
    let ζ : (𝓞 K)ˣ := u * w_e⁻¹
    have hlog_we : NumberField.Units.logEmbedding K (Additive.ofMul w_e) =
        NumberField.Units.logEmbedding K (Additive.ofMul u) := by
      have hval : ∑ i, e i • (b.basis i : NumberField.Units.dirichletUnitTheorem.logSpace K) =
          NumberField.Units.logEmbedding K (Additive.ofMul u) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul, e] using
          congrArg Subtype.val (b.basis.sum_repr ⟨_, hv_mem⟩)
      rw [← hval]; simp only [w_e, ofMul_prod, map_sum, ofMul_zpow, map_zsmul]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (e i • ·) (b.log_units i).symm
    have hζ_tors : ζ ∈ NumberField.Units.torsion K := by
      rw [← NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff]
      simp [ζ, ofMul_mul, ofMul_inv, hlog_we]
    have h_eq : d₀ * (u : 𝓞 K) =
        (((⟨ζ, hζ_tors⟩ : NumberField.Units.torsion K) : (𝓞 K)ˣ) : 𝓞 K) * ((w_e : 𝓞 K) * d₀) := by
      have hu_eq : (u : 𝓞 K) = (ζ : 𝓞 K) * (w_e : 𝓞 K) :=
        congrArg Units.val (show u = ζ * w_e by simp [ζ])
      rw [hu_eq]; ring
    have hwe_cone : ((w_e : 𝓞 K) * d₀) ∈ coneFundDomain b := by
      refine ⟨mul_ne_zero w_e.ne_zero hd₀_ne, fun i ↦ ?_⟩
      have hi := hd_cone.2 i
      rwa [h_eq, unitLogProj_torsion_mul ⟨ζ, hζ_tors⟩] at hi
    have h0_cone : (((∏ i, b.units i ^ (0 : ℤ) : (𝓞 K)ˣ) : 𝓞 K) * d₀) ∈ coneFundDomain b := by
      simp only [zpow_zero, Finset.prod_const_one, Units.val_one, one_mul]; exact hd₀_cone
    have he0 : e = 0 :=
      (existsUnique_vOrbit_mem_coneFundDomain b hd₀_ne).unique hwe_cone h0_cone
    exact ⟨⟨ζ, hζ_tors⟩, Set.mem_univ _, by simp [ζ, w_e, he0, mul_comm]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- The set of elements of `coneFundDomain b` of absolute norm at most `X` is finite. -/
theorem finite_normBoundedCone (b : FreeUnitBasis K) (X : ℝ) :
    ({α : 𝓞 K | α ∈ coneFundDomain b ∧ (Ideal.absNorm (Ideal.span {α}) : ℝ) ≤ X}).Finite := by
  by_cases hX : X < 0
  · refine Set.Finite.subset Set.finite_empty fun α ⟨_, hle⟩ ↦ ?_
    linarith [Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {α}))]
  · push Not at hX
    exact ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊X⌋₊).biUnion
      fun I _ ↦ coneFundDomain_principal_fiber_finite b I).subset
      fun _ ⟨hcone, hle⟩ ↦ Set.mem_biUnion (Nat.le_floor hle) ⟨hcone, rfl⟩

/-- Finite set of $\alpha \in \mathcal{F}$ with $N(\langle \alpha \rangle) \le X$. -/
noncomputable def normBoundedConeFinset (b : FreeUnitBasis K) (X : ℝ) : Finset (𝓞 K) :=
  (finite_normBoundedCone b X).toFinset

end ConeFundDomain

section KernelAndBilinearSum

variable {K : Type u} [Field K] [NumberField K]

/-- Inclusion of $\langle M \cdot N(\langle w \rangle) \rangle$ into $\langle M \rangle$. -/
theorem span_mul_absNorm_le_span_modulus (M : ℕ) (w : coprimeSubmonoid K M) :
    Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)} ≤
      Ideal.span {(M : 𝓞 K)} :=
  Ideal.span_singleton_le_span_singleton.mpr
    ⟨(Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : 𝓞 K), by push_cast; ring⟩

/-- Finiteness of the set of residue classes modulo $M \cdot N(\langle w \rangle)$ projecting to
units modulo $M$ (for $M \ge 1$). -/
theorem finite_coprimeModulusSet (M : ℕ) (w : coprimeSubmonoid K M) :
    ({ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)} |
      1 ≤ M ∧ IsUnit (Ideal.Quotient.factor (span_mul_absNorm_le_span_modulus M w) ξ)}).Finite := by
  by_cases hM : 1 ≤ M
  · set q : ℕ := M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)})
    have hq_pos : 1 ≤ q := Nat.mul_le_mul hM (pos_absNorm_of_mem_coprimeSubmonoid w)
    have hI_ne : Ideal.span {(q : 𝓞 K)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr (by omega)
    have : Finite (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) := Ring.HasFiniteQuotients.finiteQuotient hI_ne
    exact Set.toFinite _
  · exact Set.Finite.subset Set.finite_empty fun _ ⟨hM', _⟩ ↦ (hM hM').elim

/-- Finite set of residue classes modulo $M \cdot N(\langle w \rangle)$ (for $M \ge 1$) projecting
to units modulo $M$. -/
noncomputable def coprimeModulusFinset (M : ℕ) (w : coprimeSubmonoid K M) :
    Finset (𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}) :=
  (finite_coprimeModulusSet M w).toFinset

/-- Nonzero representative in $\mathcal{O}_K$ of a residue class modulo
$M \cdot N(\langle w \rangle)$ when $M \ge 1$. -/
noncomputable def repOfCoprimeQuotient (M : ℕ) (w : coprimeSubmonoid K M)
    (ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}) : 𝓞 K := by
  classical
  exact if Quotient.out ξ = 0 then ((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)
    else Quotient.out ξ

/-- Evaluation of $\gamma(w, \cdot)$ on a residue class modulo $M \cdot N(\langle w \rangle)$. -/
noncomputable def evalKernelMod {M : ℕ}
    (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) (w : coprimeSubmonoid K M)
    (ξ : 𝓞 K ⧸ Ideal.span {((M * Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : ℕ) : 𝓞 K)}) : ℂ := by
  classical
  exact if h : repOfCoprimeQuotient M w ξ ∈ coprimeSubmonoid K M then
    γ w ⟨repOfCoprimeQuotient M w ξ, h⟩ else 0

/-- Koymans–Rome $\ell$-th power-residue kernel axioms over $\mathcal{O}_K$. -/
structure IsPowerResidueKernel (l M : ℕ) (C₁ C₂ : ℝ)
    (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) (A_bad : Set ℕ) : Prop where
  /-- Every kernel value is either $0$ or an $\ell$-th root of unity in $\mathbb{C}$. -/
  values_in_roots : ∀ w z, γ w z = 0 ∨ (γ w z) ^ l = 1
  /-- Complete multiplicativity in the right variable. -/
  mul_right : ∀ w z₁ z₂, γ w (z₁ * z₂) = γ w z₁ * γ w z₂
  /-- Complete multiplicativity in the left variable. -/
  mul_left : ∀ w₁ w₂ z, γ (w₁ * w₂) z = γ w₁ z * γ w₂ z
  /-- Periodicity in the right variable modulo $N(\langle w \rangle)$ and $M$. -/
  periodic_right : ∀ w z₁ z₂ : coprimeSubmonoid K M,
    ((Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) : 𝓞 K) ∣ (z₁ : 𝓞 K) - (z₂ : 𝓞 K)) →
    ((M : 𝓞 K) ∣ (z₁ : 𝓞 K) - (z₂ : 𝓞 K)) → γ w z₁ = γ w z₂
  /-- Character-sum cancellation modulo $M \cdot N(\langle w \rangle)$ outside
  $A_{\mathrm{bad}}$. -/
  sum_coprime_eq_zero : ∀ w : coprimeSubmonoid K M,
    Ideal.absNorm (Ideal.span {(w : 𝓞 K)}) ∉ A_bad →
      ∑ ξ ∈ coprimeModulusFinset M w, evalKernelMod γ w ξ = 0
  /-- Power-saving sparsity $\#(A_{\mathrm{bad}} \cap [1, X]) \le C_1 X^{1 - C_2}$. -/
  bad_count_le : ∀ X : ℝ, 1 ≤ X → ((A_bad ∩ Set.Icc 1 ⌊X⌋₊).ncard : ℝ) ≤ C₁ * X ^ (1 - C₂)

/-- Finiteness of the set of coprime elements in `normBoundedConeFinset b X` congruent to `δ`
modulo $\langle M \rangle$. -/
theorem finite_coprimeConeSet (b : FreeUnitBasis K) (M : ℕ) (X : ℝ)
    (δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) :
    ({w : coprimeSubmonoid K M | (w : 𝓞 K) ∈ normBoundedConeFinset b X ∧
      Ideal.Quotient.mk (Ideal.span {(M : 𝓞 K)}) (w : 𝓞 K) = δ}).Finite :=
  Set.Finite.of_finite_image ((normBoundedConeFinset b X).finite_toSet.subset
    fun _ ⟨_, ⟨hw, _⟩, hval⟩ ↦ hval ▸ hw) Subtype.val_injective.injOn

/-- Finite index set of coprime $w \in \mathcal{F}$ of norm at most $X$ with
$w \equiv \delta \pmod{\langle M \rangle}$. -/
noncomputable def coprimeConeFinset (b : FreeUnitBasis K) (M : ℕ) (X : ℝ)
    (δ : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) : Finset (coprimeSubmonoid K M) :=
  (finite_coprimeConeSet b M X δ).toFinset

/-- Bilinear sum $\sum_w \sum_z \alpha_w \beta_z \gamma(w, z)$ over norm-bounded fundamental-domain
elements in fixed coprime residue classes modulo $M$. -/
noncomputable def bilinearKernelSum (b : FreeUnitBasis K) (M : ℕ) (X Y : ℝ)
    (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ)
    (α β : 𝓞 K → ℂ) (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) : ℂ :=
  ∑ w ∈ coprimeConeFinset b M X δ,
    ∑ z ∈ coprimeConeFinset b M Y ε, α (w : 𝓞 K) * β (z : 𝓞 K) * γ w z

end KernelAndBilinearSum

/-- **Koymans–Rome bilinear large sieve for $\ell$-th power-residue kernels**: for any number field
$K$, torsion-free unit basis $b$ of $K$, and rational prime $\ell$, there exists $C_K > 0$ such
that for every modulus $M \ge 1$ and constants $C_1 > 0$, $0 < C_2 < 1$, an implied constant
$C_{\mathrm{imp}} > 0$ bounds every bilinear sum with $\|\alpha\|_\infty, \|\beta\|_\infty \le 1$,
$2 \le X \le Y$, and $(\gamma, A_{\mathrm{bad}})$ satisfying `IsPowerResidueKernel`. -/
@[eval_problem]
theorem koymans_rome_bilinear_large_sieve {K : Type u} [Field K] [NumberField K]
    (b : FreeUnitBasis K) (l : ℕ) [Fact l.Prime] :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (M : ℕ), 1 ≤ M → ∀ (C₁ C₂ : ℝ), 0 < C₁ → 0 < C₂ → C₂ < 1 →
        ∃ C_imp : ℝ, 0 < C_imp ∧
          ∀ (γ : coprimeSubmonoid K M → coprimeSubmonoid K M → ℂ) (A_bad : Set ℕ),
            IsPowerResidueKernel l M C₁ C₂ γ A_bad →
            ∀ (X Y : ℝ), 2 ≤ X → X ≤ Y →
            ∀ (δ ε : (𝓞 K ⧸ Ideal.span {(M : 𝓞 K)})ˣ) (α β : 𝓞 K → ℂ),
              (∀ w, ‖α w‖ ≤ 1) → (∀ z, ‖β z‖ ≤ 1) →
                ‖bilinearKernelSum b M X Y δ ε α β γ‖ ≤
                  C_imp * (X ^ (-C₂ / (3 * (Module.finrank ℚ K : ℝ))) +
                    Y ^ (-(1 / (6 * (Module.finrank ℚ K : ℝ))))) *
                    X * Y * (Real.log (X * Y)) ^ C_K := by
  sorry

end LeanEval.NumberTheory.KoymansRomeBilinearLargeSieve
