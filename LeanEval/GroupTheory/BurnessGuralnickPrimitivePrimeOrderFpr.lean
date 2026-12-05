import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.GroupTheory.NormalSubgroup.Socle
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import EvalTools.Markers

/-!
# Burness–Guralnick fixed-point-ratio bound for finite primitive groups

Let $G$ be a finite group acting faithfully and primitively on a finite set $\Omega$, and let
$x \in G$ be an element of prime order $p$. The **fixed-point ratio** of $x$ is
$$\mathrm{fpr}(x) = \frac{|C_\Omega(x)|}{|\Omega|}.$$

Building on Liebeck–Saxl (1991) and Guralnick–Magaard (1998), T. C. Burness and R. M. Guralnick
(*Fixed point ratios for finite primitive groups and applications*, Advances in Mathematics **411**
(2022), Part B, Paper No. 108778, Theorem 1, Corollaries 1–3, Remark 2, and Table 1) classified
finite primitive permutation groups and prime-order elements with large fixed-point ratio. In
particular, for every finite faithful primitive permutation group $(G, \Omega)$ and every element
$x \in G$ of prime order $p$, at least one of the following holds:
1. $\mathrm{fpr}(x) \le 1 / p$;
2. $(G, \Omega)$ is permutationally equivalent to an alternating product action of a subgroup
   $\mathrm{Alt}(M)^e \le K \le \mathrm{Sym}(M) \wr \mathrm{Sym}(e)$ on $\binom{[M]}{\ell}^e$
   with $e \ge 1$, $1 \le \ell < M / 2$, and $M \ge 5$;
3. $p = 2$ and $\mathrm{fpr}(x) \le 4 / 7$; or
4. $(G, \Omega, x, p)$ belongs to the odd-prime Table 1 product-action exceptions:
   - $p = 3$, $|\Omega| = 28^e$, $\mathrm{Soc}(G) \cong \mathrm{Sp}_6(2)^e$, and
     $\mathrm{fpr}(x) = 5 / 14$; or
   - $p = 2^f - 1$ ($f \ge 3$), $|\Omega| = (2^f + 1)^e$,
     $\mathrm{Soc}(G) \cong \mathrm{PSL}_2(2^f)^e$, and $\mathrm{fpr}(x) = 2 / (2^f + 1)$.

## References

- T. C. Burness and R. M. Guralnick, *Fixed point ratios for finite primitive groups and
  applications*, Advances in Mathematics **411** (2022), Part B, Paper No. 108778, Theorem 1,
  Corollaries 1–3, Remark 2, and Table 1, DOI `10.1016/j.aim.2022.108778`.
- R. M. Guralnick and K. Magaard, *On the minimal degree of a primitive permutation group*,
  Journal of Algebra **207** (1998), no. 1, 127–145, Theorem 1, DOI `10.1006/jabr.1998.7451`.
- M. W. Liebeck and J. Saxl, *Minimal degrees of primitive permutation groups, with an application
  to monodromy groups of covers of Riemann surfaces*, Proc. London Math. Soc. (3) **63** (1991),
  no. 2, 266–314, DOI `10.1112/plms/s3-63.2.266`.
-/

namespace LeanEval.GroupTheory.BurnessGuralnickPrimitivePrimeOrderFpr

/-- The fixed-point ratio $\mathrm{fpr}(x) = |C_\Omega(x)| / |\Omega|$ of an element $x \in G$
acting on $\Omega$. -/
noncomputable def fixedPointRatio (G Ω : Type*) [Group G] [MulAction G Ω] (x : G) : ℝ :=
  (Nat.card (MulAction.fixedBy Ω x) : ℝ) / (Nat.card Ω : ℝ)

/-- Two group actions $(G_1, \Omega_1)$ and $(G_2, \Omega_2)$ are permutationally equivalent if
there exist a group isomorphism $e_G \colon G_1 \simeq^* G_2$ and a bijection
$e_\Omega \colon \Omega_1 \simeq \Omega_2$ intertwining the scalar actions. -/
def IsPermActionEquiv (G₁ Ω₁ G₂ Ω₂ : Type*) [Group G₁] [MulAction G₁ Ω₁]
    [Group G₂] [MulAction G₂ Ω₂] : Prop :=
  ∃ (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂), ∀ (g : G₁) (ω : Ω₁), eΩ (g • ω) = eG g • eΩ ω

/-- A group action $(G, \Omega)$ is an alternating product action if there exist $M, e, \ell \in
\mathbb{N}$ with $e \ge 1$, $1 \le \ell < M / 2$, $M \ge 5$, and a subgroup
$K \le \mathrm{Sym}(M) \wr \mathrm{Sym}(e)$ containing $\mathrm{Alt}(M)^e$ in its base group such
that $(G, \Omega)$ is permutationally equivalent to $K$ acting in product action on
$\binom{[M]}{\ell}^e$. -/
def IsAltProductAction (G Ω : Type*) [Group G] [MulAction G Ω] : Prop :=
  ∃ (M e ℓ : ℕ), 1 ≤ e ∧ 1 ≤ ℓ ∧ 2 * ℓ < M ∧ 5 ≤ M ∧
    ∃ K : Subgroup (TauCeti.WreathProduct (Equiv.Perm (Fin M)) (Fin e)),
      (∀ (i : Fin e) (a : Equiv.Perm (Fin M)),
        a ∈ alternatingGroup (Fin M) → SemidirectProduct.inl (Pi.mulSingle i a) ∈ K) ∧
      IsPermActionEquiv G Ω K (Fin e → Set.powersetCard (Fin M) ℓ)

/-- Product-action odd-prime ($p \ge 3$) exceptions in Table 1 of Burness and Guralnick
(*Advances in Mathematics* **411**, 2022, Paper No. 108778): there exists $e \ge 1$ such that
either
1. $p = 3$, $|\Omega| = 28^e$, $\mathrm{Soc}(G) \cong \mathrm{Sp}_6(2)^e$, and
   $\mathrm{fpr}(x) = 5 / 14$; or
2. $p = 2^f - 1$ for some $f \ge 3$, $|\Omega| = (2^f + 1)^e$,
   $\mathrm{Soc}(G) \cong \mathrm{PSL}_2(2^f)^e$, and $\mathrm{fpr}(x) = 2 / (2^f + 1)$. -/
def IsBGTableOneOddProductException (G Ω : Type*) [Group G] [MulAction G Ω]
    (x : G) (p : ℕ) : Prop :=
  ∃ e : ℕ, 1 ≤ e ∧
    ((p = 3 ∧ Nat.card Ω = 28 ^ e ∧
        Nonempty (Subgroup.socle G ≃* (Fin e → Matrix.symplecticGroup (Fin 3) (ZMod 2))) ∧
        fixedPointRatio G Ω x = 5 / 14) ∨
      (∃ f : ℕ, 3 ≤ f ∧ p = 2 ^ f - 1 ∧ Nat.card Ω = (2 ^ f + 1) ^ e ∧
        (have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
         Nonempty
           (Subgroup.socle G ≃*
             (Fin e → Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 f)))) ∧
        fixedPointRatio G Ω x = 2 / (((2 ^ f + 1 : ℕ) : ℝ))))

/-- **Burness–Guralnick primitive prime-order fixed-point-ratio bound**: for any finite faithful
preprimitive permutation group $(G, \Omega)$ and any element $x \in G$ of prime order $p$, at least
one of the following holds:
1. $\mathrm{fpr}(x) \le 1 / p$;
2. $(G, \Omega)$ is permutationally equivalent to an alternating product action
   `IsAltProductAction G Ω` ($e \ge 1$, $1 \le \ell < M / 2$, $M \ge 5$);
3. $p = 2$ and $\mathrm{fpr}(x) \le 4 / 7$; or
4. $(G, \Omega, x, p)$ lies in the product-action odd-prime Table 1 exceptions
   `IsBGTableOneOddProductException G Ω x p`. -/
@[eval_problem]
theorem burnessGuralnick_primitive_primeOrder_fpr
    {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω]
    [Finite Ω] (hprim : MulAction.IsPreprimitive G Ω) {p : ℕ} (hp : p.Prime)
    {x : G} (hx : orderOf x = p) :
    fixedPointRatio G Ω x ≤ 1 / (p : ℝ) ∨
      IsAltProductAction G Ω ∨
      (p = 2 ∧ fixedPointRatio G Ω x ≤ 4 / 7) ∨
      IsBGTableOneOddProductException G Ω x p := by
  sorry

end LeanEval.GroupTheory.BurnessGuralnickPrimitivePrimeOrderFpr
