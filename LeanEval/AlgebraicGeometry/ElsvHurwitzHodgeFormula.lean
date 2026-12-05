import Mathlib
import EvalTools.Markers

/-!
# Ekedahl–Lando–Shapiro–Vainshtein (ELSV) Hurwitz–Hodge Formula

The Ekedahl–Lando–Shapiro–Vainshtein (ELSV) formula relates simple Hurwitz numbers—counting
connected branched coverings of $\mathbb{P}^1$ of genus $g$ with prescribed labeled ramification
profile $\mu = (\mu_1, \dots, \mu_n)$ over $\infty$ and $r = 2g - 2 + \sum_i \mu_i + n$ ordered
simple finite branch points, weighted by inverse automorphism factors—to linear Hodge integrals
over the Deligne–Mumford moduli stack $\overline{\mathcal{M}}_{g,n}$ of stable $n$-pointed
genus-$g$ curves:
$$
  H_{g,\mu}
  = r! \prod_{i=1}^n \frac{\mu_i^{\mu_i}}{\mu_i!}
    \int_{\overline{\mathcal{M}}_{g,n}}
      \frac{1 - \lambda_1 + \lambda_2 - \cdots + (-1)^g \lambda_g}
           {\prod_{i=1}^n (1 - \mu_i \psi_i)}.
$$

In this standalone formalization:
* Simple Hurwitz numbers $H_{g,\mu}$ are defined directly via Hurwitz's symmetric-group monodromy
  factorization count (`MonodromyFactorization`, `simpleHurwitzNumber`).
* Gravitational $\psi$-class intersection numbers
  $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g = \int_{\overline{\mathcal{M}}_{g,n}}
  \psi_1^{d_1} \cdots \psi_n^{d_n}$ are defined constructively via the
  Dijkgraaf–Verlinde–Verlinde (DVV) Virasoro recursion (`wittenKontsevichPsi`), which uniquely
  determines them by Witten's conjecture / Kontsevich's theorem.
* Linear Hodge integrals
  $\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_k$ are defined
  constructively from `wittenKontsevichPsi` via Mumford's Grothendieck–Riemann–Roch formula for
  the odd Chern characters $\mathrm{ch}_{2m+1}(\mathbb{E})$ of the Hodge bundle and Newton's
  identity (`linearHodgeIntegral`, `linearHodgeIntegralFun`).

## References

* T. Ekedahl, S. Lando, M. Shapiro, and A. Vainshtein, *Hurwitz numbers and intersections on
  moduli spaces of curves*, Invent. Math. **146** (2001), 297–327, Theorem 1.1,
  DOI: 10.1007/s002220100164.
* T. Graber and R. Vakil, *Hodge integrals and Hurwitz numbers via virtual localization*,
  Compos. Math. **135** (2003), 25–36, DOI: 10.1023/A:1021791611677.
* D. Mumford, *Towards an enumerative geometry of the moduli space of curves*, in Arithmetic and
  Geometry, Vol. II, Progr. Math. **36**, Birkhäuser, 1983, 271–328.
* M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*,
  Comm. Math. Phys. **147** (1992), 1–23.
-/

open scoped BigOperators Nat

namespace LeanEval.AlgebraicGeometry.ElsvHurwitzHodgeFormula

/-! ### 1. Monodromy Factorizations and Ordered-Branch-Point Simple Hurwitz Numbers -/

/-- The Riemann–Hurwitz simple ramification count
$r(g, \mu) := 2g - 2 + \sum_{i=0}^{\ell-1} \mu_i + \ell \in \mathbb{Z}$ for a genus-$g$ branched
covering of $\mathbb{P}^1$ with $\ell$ labeled poles of orders $\mu$. -/
def ramificationNumber (g : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ) : ℤ :=
  2 * (g : ℤ) - 2 + ((∑ i, μ i : ℕ) : ℤ) + (ℓ : ℤ)

/-- A symmetric-group monodromy factorization tuple for a connected branched covering of
$\mathbb{P}^1$ of degree $d = \sum_i \mu_i$ with $r$ ordered simple finite branch points and
$\ell$ labeled poles of orders $\mu_0, \dots, \mu_{\ell - 1}$ over $\infty$. -/
structure MonodromyFactorization (r : ℕ) {ℓ : ℕ} (μ : Fin ℓ → ℕ) where
  /-- Assignment of each sheet in `Fin (∑ i, μ i)` to its incident labeled pole in `Fin ℓ`. -/
  poleAssign : Fin (∑ i, μ i) → Fin ℓ
  /-- Monodromy permutation around $\infty$. -/
  sigmaInf : Equiv.Perm (Fin (∑ i, μ i))
  /-- Monodromy transpositions around the $r$ ordered finite simple branch points. -/
  transpositions : Fin r → Equiv.Perm (Fin (∑ i, μ i))
  /-- Total covering degree is positive. -/
  degree_pos : 0 < ∑ i, μ i
  /-- Every labeled pole has positive order. -/
  part_pos : ∀ i, 0 < μ i
  /-- Each fiber `poleAssign ⁻¹' {i}` has cardinality `μ i`. -/
  card_fiber : ∀ i, (Finset.univ.filter (poleAssign · = i)).card = μ i
  /-- The infinity monodromy preserves each labeled pole fiber. -/
  poleAssign_sigmaInf : ∀ x, poleAssign (sigmaInf x) = poleAssign x
  /-- The infinity monodromy acts as a single transitive cycle on each pole fiber. -/
  isCycleOn_fiber : ∀ i, sigmaInf.IsCycleOn {x | poleAssign x = i}
  /-- Every finite-branch-point monodromy element is a transposition. -/
  isSwap_transpositions : ∀ k, (transpositions k).IsSwap
  /-- Global monodromy product relation $\tau_0 \cdots \tau_{r-1} \sigma_\infty = 1$. -/
  prod_mul_sigmaInf : (List.ofFn transpositions).prod * sigmaInf = 1
  /-- Connectedness of the covering: the monodromy group acts transitively on the $d$ sheets. -/
  isPretransitive :
    MulAction.IsPretransitive
      (Subgroup.closure (Set.range transpositions ∪ {sigmaInf}))
      (Fin (∑ i, μ i))

/-- Ordered-branch-point simple Hurwitz number $H_{g,\mu} \in \mathbb{Q}$ for genus `g` and
labeled pole profile `μ : Fin n → ℕ` over $\infty$, counting connected degree-$(\sum_i \mu_i)$
covers of $\mathbb{P}^1$ with $r = 2g - 2 + \sum_i \mu_i + n$ ordered simple finite branch points,
weighted by inverse automorphism factors (`1 / (∑ i, μ i)!`). -/
noncomputable def simpleHurwitzNumber (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) : ℚ :=
  if (∀ i, 0 < μ i) ∧ 0 ≤ ramificationNumber g μ then
    (Nat.card (MonodromyFactorization (ramificationNumber g μ).toNat μ) : ℚ) /
      (((∑ i, μ i)! : ℕ) : ℚ)
  else 0

/-- Multiplicative pole prefactor $\prod_{i=1}^n \frac{\mu_i^{\mu_i}}{\mu_i!} \in \mathbb{Q}$ in
the ELSV formula. -/
def hurwitzPoleFactor {n : ℕ} (μ : Fin n → ℕ) : ℚ :=
  ∏ i : Fin n, ((μ i : ℚ) ^ μ i) / (((μ i)! : ℕ) : ℚ)

/-! ### 2. Witten–Kontsevich Descendant Correlators and Linear Hodge Integrals -/

/-- Canonical submultiset of `S : Multiset ℕ` indexed by a subset `T : Finset (Fin S.card)` of
positions in the non-decreasing list `S.sort (· ≤ ·)`, parameterizing the $2^{|S|}$ ordered
marked-point bipartitions `S|_T ⊔ S|_{Tᶜ} = S`. -/
def sortedSubmultiset (S : Multiset ℕ) (T : Finset (Fin S.card)) : Multiset ℕ :=
  T.val.map fun i ↦ (S.sort (· ≤ ·))[i.1]'(by rw [Multiset.length_sort]; exact i.2)

/-- The higher-genus Witten–Kontsevich gravitational descendant correlator
$\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g \in \mathbb{Q}$ for genus `g : ℕ` and exponent
multiset `d : Multiset ℕ`, defined by well-founded recursion on `2 * g + d.card` via the stability
and virtual-dimension selection rules, the base normalizations $\langle \tau_0^3 \rangle_0 = 1$
and $\langle \tau_1 \rangle_1 = 1/24$, the string ($L_{-1}$) and dilaton ($L_0$) equations, and
the Dijkgraaf–Verlinde–Verlinde (DVV) Virasoro ($L_{m-1}$) recursion at the minimum entry
$m \ge 2$ of `d`. -/
def wittenKontsevichPsi (g : ℕ) (d : Multiset ℕ) : ℚ :=
  if hstab : 2 * g + d.card ≤ 2 then 0
  else if hdim : d.sum + 3 ≠ 3 * g + d.card then 0
  else if g = 0 ∧ d = {0, 0, 0} then 1
  else if g = 1 ∧ d = {1} then 1 / 24
  else if h0 : 0 ∈ d then
    ((d.erase 0).attach.map fun ⟨k, hk⟩ ↦
      if 1 ≤ k then
        have h1 : ((d.erase 0).erase k).card + 1 = (d.erase 0).card :=
          Multiset.card_erase_add_one hk
        have h2 : (d.erase 0).card + 1 = d.card := Multiset.card_erase_add_one h0
        wittenKontsevichPsi g (((d.erase 0).erase k).cons (k - 1))
      else 0).sum
  else if h1 : 1 ∈ d then
    have h2 : (d.erase 1).card + 1 = d.card := Multiset.card_erase_add_one h1
    (2 * (g : ℚ) - 2 + ((d.erase 1).card : ℚ)) * wittenKontsevichPsi g (d.erase 1)
  else
    have hd_pos : 0 < d.card := by
      by_contra hcard0
      have hd0 : d = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hd0; simp at hstab hdim; omega
    have hd_ne : d.toFinset.Nonempty :=
      Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp hd_pos)
    let m := d.toFinset.min' hd_ne
    have hm : m ∈ d := Multiset.mem_toFinset.mp (Finset.min'_mem d.toFinset hd_ne)
    have hScard : (d.erase m).card + 1 = d.card := Multiset.card_erase_add_one hm
    (((d.erase m).attach.map fun ⟨k, hk⟩ ↦
        have h1 : ((d.erase m).erase k).card + 1 = (d.erase m).card :=
          Multiset.card_erase_add_one hk
        (((2 * m + 2 * k - 1)‼ : ℚ) / ((2 * k - 1)‼ : ℚ)) *
          wittenKontsevichPsi g (((d.erase m).erase k).cons (m + k - 1))).sum +
      (1 / 2 : ℚ) * ∑ a ∈ Finset.range (m - 1),
        (((2 * a + 1)‼ : ℚ) * ((2 * (m - 2 - a) + 1)‼ : ℚ)) *
          ((if hg : 1 ≤ g then wittenKontsevichPsi (g - 1) (a ::ₘ (m - 2 - a) ::ₘ d.erase m)
            else 0) +
            ∑ g₁ ∈ (Finset.range (g + 1)).attach,
              ∑ T : Finset (Fin (d.erase m).card),
                if hsp : 3 ≤ 2 * g₁.1 + (T.card + 1) ∧
                    3 ≤ 2 * (g - g₁.1) + (Tᶜ.card + 1) then
                  have hTc : T.card + Tᶜ.card = (d.erase m).card := by
                    have hadd := Finset.card_add_card_compl T
                    rwa [Fintype.card_fin] at hadd
                  have hg1_lt : g₁.1 < g + 1 := Finset.mem_range.mp g₁.2
                  wittenKontsevichPsi g₁.1 (a ::ₘ sortedSubmultiset (d.erase m) T) *
                    wittenKontsevichPsi (g - g₁.1)
                      ((m - 2 - a) ::ₘ sortedSubmultiset (d.erase m) Tᶜ)
                else 0)) / ((2 * m + 1)‼ : ℚ)
termination_by 2 * g + d.card
decreasing_by
  all_goals
    try simp_all +zetaDelta only [Multiset.card_cons, sortedSubmultiset, Multiset.card_map,
      Finset.card_val]
    omega

/-- Constructive linear Hodge integral
$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_k \in \mathbb{Q}$
for genus `g : ℕ`, Hodge degree `k : ℕ`, and $\psi$-exponent multiset `b : Multiset ℕ`, defined by
well-founded recursion on `k` from `wittenKontsevichPsi` ($k = 0$) via Mumford's
Grothendieck–Riemann–Roch expression for $\mathrm{ch}_{2m+1}(\mathbb{E})$ and Newton's identity
$k \lambda_k = \sum_{2m+1 \le k} (2m+1)! \, \mathrm{ch}_{2m+1}(\mathbb{E}) \lambda_{k-2m-1}$. -/
noncomputable def linearHodgeIntegral (g k : ℕ) (b : Multiset ℕ) : ℚ :=
  if 2 * g + b.card ≤ 2 then 0
  else if g < k then 0
  else if b.sum + k + 3 ≠ 3 * g + b.card then 0
  else match k with
    | 0 => wittenKontsevichPsi g b
    | k₀ + 1 =>
      (1 / ((k₀ + 1 : ℕ) : ℚ)) *
        (Finset.range (k₀ / 2 + 1)).attach.sum fun m ↦
          have _hk : k₀ - 2 * m.1 < k₀ + 1 := by omega
          let r := 2 * m.1 + 1
          let kp := k₀ - 2 * m.1
          let pref : ℚ :=
            ((r ! : ℕ) : ℚ) * bernoulli' (2 * m.1 + 2) / (((2 * m.1 + 2)! : ℕ) : ℚ)
          let tKap : ℚ := linearHodgeIntegral g kp ((2 * m.1 + 2) ::ₘ b)
          let tPsi : ℚ := (b.map fun bi ↦ linearHodgeIntegral g kp ((bi + r) ::ₘ b.erase bi)).sum
          let tIrr : ℚ :=
            if 1 ≤ g then
              (1 / 2 : ℚ) * ∑ a ∈ Finset.range (2 * m.1 + 1),
                ((-1 : ℚ) ^ a) * linearHodgeIntegral (g - 1) kp (a ::ₘ (2 * m.1 - a) ::ₘ b)
            else 0
          let tSep : ℚ :=
            (1 / 2 : ℚ) * ∑ T ∈ (Finset.univ : Finset (Finset (Fin b.card))),
              ∑ g₁ ∈ Finset.range (g + 1),
                (Finset.range (kp + 1)).attach.sum fun k₁ ↦
                  have _hk1 : k₁.1 < k₀ + 1 := by
                    have := Finset.mem_range.mp k₁.2
                    omega
                  have _hk2 : kp - k₁.1 < k₀ + 1 := by omega
                  ∑ a ∈ Finset.range (2 * m.1 + 1),
                    ((-1 : ℚ) ^ a) *
                      linearHodgeIntegral g₁ k₁.1 (a ::ₘ sortedSubmultiset b T) *
                      linearHodgeIntegral (g - g₁) (kp - k₁.1)
                        ((2 * m.1 - a) ::ₘ sortedSubmultiset b Tᶜ)
          pref * (tKap - tPsi + tIrr + tSep)
termination_by k

/-- Indexed wrapper $\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_k$
for `b : Fin n → ℕ`. -/
noncomputable def linearHodgeIntegralFun (g k : ℕ) {n : ℕ} (b : Fin n → ℕ) : ℚ :=
  linearHodgeIntegral g k (Finset.univ.val.map b)

/-- ELSV Hodge integral functional
$\int_{\overline{\mathcal{M}}_{g,n}} \Lambda_g^\vee(1) \prod_{i=1}^n (1 - \mu_i \psi_i)^{-1}$
in $\mathbb{Q}$, expanded as a finite polynomial sum over multi-indices `b`. -/
noncomputable def elsvHodgeIntegral (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) : ℚ :=
  if 2 < 2 * g + n then
    ∑ k ∈ Finset.range (g + 1),
      ((-1 : ℚ) ^ k) *
        ∑ b ∈ Finset.piAntidiag Finset.univ (3 * g + n - (k + 3)),
          (∏ i : Fin n, ((μ i : ℚ) ^ b i)) * linearHodgeIntegralFun g k b
  else 0

/-- Full right-hand side $r! \prod_{i=1}^n \frac{\mu_i^{\mu_i}}{\mu_i!} \cdot
\mathrm{elsvHodgeIntegral}\;g\;\mu$ of the Ekedahl–Lando–Shapiro–Vainshtein formula. -/
noncomputable def elsvRhs (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) : ℚ :=
  (((ramificationNumber g μ).toNat ! : ℕ) : ℚ) *
    hurwitzPoleFactor μ * elsvHodgeIntegral g μ

/-! ### 3. Main Theorem -/

/-- **Ekedahl–Lando–Shapiro–Vainshtein (ELSV) Hurwitz–Hodge Formula**
(T. Ekedahl, S. Lando, M. Shapiro, and A. Vainshtein, *Hurwitz numbers and intersections on moduli
spaces of curves*, Invent. Math. **146** (2001), 297–327, Theorem 1.1; T. Graber and R. Vakil,
*Hodge integrals and Hurwitz numbers via virtual localization*, Compos. Math. **135** (2003),
25–36): for every genus `g : ℕ`, positive number of labeled poles `0 < n`, stability condition
`2 < 2 * g + n`, and positive partition profile `μ : Fin n → ℕ` (`∀ i, 0 < μ i`), the simple
Hurwitz number $H_{g,\mu}$ equals `elsvRhs g μ`. -/
@[eval_problem]
theorem elsv_hurwitz_hodge_formula (g : ℕ) {n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n)
    (μ : Fin n → ℕ) (hpos : ∀ i : Fin n, 0 < μ i) :
    simpleHurwitzNumber g μ = elsvRhs g μ := by
  sorry

end LeanEval.AlgebraicGeometry.ElsvHurwitzHodgeFormula
