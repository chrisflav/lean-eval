import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Pi
import EvalTools.Markers

/-!
# The Garsia–Haglund and Haiman $q,t$-Catalan Symmetry Theorem

A north-east lattice Dyck path `D : GridDyckPath n` of semilength `n` is a sequence of `2 * n + 1`
lattice points in `ℤ × ℤ` from `(0, 0)` to `(n, n)` taking unit north steps `(0, 1)` and unit east
steps `(1, 0)` while staying weakly above the main diagonal `y = x`.

Haglund's combinatorial $q,t$-Catalan polynomial is
$$C_n(q, t) = \sum_{D \in \mathcal{D}_n} q^{\operatorname{area}(D)} t^{\operatorname{bounce}(D)},$$
where:
- `D.area` counts the complete unit grid squares strictly above `y = x` and weakly to the right
  of `D`;
- `D.bounce` is computed from Haglund's diagonal bounce path `0 = j_0 < j_1 < \dots < j_b = n`,
  obtained by starting at `(0, 0)` and repeatedly moving north to the path (to ordinate `D.eastY j`)
  and then east to the diagonal `(D.eastY j, D.eastY j)`, via
  `D.bounce = ∑_{i=1}^{b-1} (n - j_i)`.

Combining Haiman's geometric proof of the $n!$ and Macdonald positivity conjectures (2001) with the
Garsia–Haglund combinatorial formula for $\langle \nabla e_n, e_n \rangle$ (2002), the universal
polynomial `qtCatalanPoly n ∈ MvPolynomial (Fin 2) ℤ` is symmetric under swapping the variables
`X 0` (`area`) and `X 1` (`bounce`).
-/

namespace LeanEval.Combinatorics.GarsiaHaglundQtCatalanSymmetry

/-- A north-east lattice Dyck path in `ℤ × ℤ` of semilength `n`: a sequence of `2 * n + 1`
lattice points from `(0, 0)` to `(n, n)` taking unit north steps `(0, 1)` and unit east steps
`(1, 0)` while staying weakly above the main diagonal `y = x`. -/
@[ext]
structure GridDyckPath (n : ℕ) where
  /-- Sequence of `2 * n + 1` lattice points in `ℤ × ℤ` visited by the path. -/
  pts : Fin (2 * n + 1) → ℤ × ℤ
  /-- The path starts at `(0, 0)`. -/
  pts_zero : pts 0 = (0, 0)
  /-- The path ends at `(n, n)`. -/
  pts_last : pts (Fin.last (2 * n)) = ((n : ℤ), (n : ℤ))
  /-- Every step is either a unit north step `(0, 1)` or a unit east step `(1, 0)`. -/
  step_mem : ∀ i : Fin (2 * n),
    pts i.succ - pts i.castSucc = (0, 1) ∨ pts i.succ - pts i.castSucc = (1, 0)
  /-- Every visited lattice point `(x, y)` lies weakly above the diagonal (`x ≤ y`). -/
  above_diag : ∀ i : Fin (2 * n + 1), (pts i).1 ≤ (pts i).2

namespace GridDyckPath

/-- Computable equality decision procedure for `GridDyckPath n` via `pts`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (GridDyckPath n) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.pts = D₂.pts) GridDyckPath.ext_iff.symm

/-- Finite enumeration instance on `GridDyckPath n`, induced by the injective step encoding into
`Fin (2 * n) → Bool`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (GridDyckPath n) := by
  classical
  refine Fintype.ofInjective
    (fun D : GridDyckPath n ↦ fun i : Fin (2 * n) ↦
      decide (D.pts i.succ - D.pts i.castSucc = (0, 1))) ?_
  intro D₁ D₂ h
  ext i : 2
  induction i using Fin.induction with
  | zero => rw [D₁.pts_zero, D₂.pts_zero]
  | succ j ih =>
    have hj := congrFun h j
    have hdiff : D₁.pts j.succ - D₁.pts j.castSucc = D₂.pts j.succ - D₂.pts j.castSucc := by
      rcases D₁.step_mem j with h₁ | h₁ <;> rcases D₂.step_mem j with h₂ | h₂
      · rw [h₁, h₂]
      · simp [h₁, h₂] at hj
      · simp [h₁, h₂] at hj
      · rw [h₁, h₂]
    calc
      D₁.pts j.succ = (D₁.pts j.succ - D₁.pts j.castSucc) + D₁.pts j.castSucc :=
        (sub_add_cancel _ _).symm
      _ = (D₂.pts j.succ - D₂.pts j.castSucc) + D₂.pts j.castSucc := by rw [hdiff, ih]
      _ = D₂.pts j.succ := sub_add_cancel _ _

/-- The abscissa `x ≤ y` where `D` takes its unique unit north step from height `y` to `y + 1`,
computed as the number of east steps occurring at ordinate at most `y`. -/
def northX {n : ℕ} (D : GridDyckPath n) (y : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦
    D.pts i.succ - D.pts i.castSucc = (1, 0) ∧ (D.pts i.castSucc).2 ≤ y.1).card

/-- The ordinate `y` (`x + 1 ≤ y ≤ n`) where `D` takes its unique unit east step from abscissa `x`
to `x + 1`, computed as the number of north steps occurring at abscissa at most `x`. -/
def eastY {n : ℕ} (D : GridDyckPath n) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦
    D.pts i.succ - D.pts i.castSucc = (0, 1) ∧ (D.pts i.castSucc).1 ≤ x.1).card

/-- Lower-left corners `c = (x, y)` of complete unit grid squares `[x, x + 1] × [y, y + 1]`
strictly above the main diagonal `y = x` (`x < y < n`) and weakly to the right of `D`
(`D.northX ⟨y, _⟩ ≤ x`). -/
def areaCells {n : ℕ} (D : GridDyckPath n) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun c ↦
    ∃ hy : c.2 < n, D.northX ⟨c.2, hy⟩ ≤ c.1 ∧ c.1 < c.2

/-- The area statistic of a grid Dyck path `D`, defined as the number of complete unit grid cells
between `D` and the main diagonal `y = x`. -/
def area {n : ℕ} (D : GridDyckPath n) : ℕ :=
  D.areaCells.card

/-- Fuel-bounded diagonal bounce recursion from ordinate `j`, stepping `j ↦ D.eastY ⟨j, hj⟩` while
`j < n` and terminating at `[n]`. -/
def bouncePointsGo {n : ℕ} (D : GridDyckPath n) : ℕ → ℕ → List ℕ
  | 0, _ => [n]
  | fuel + 1, j =>
    if hj : j < n then
      j :: bouncePointsGo D fuel (D.eastY ⟨j, hj⟩)
    else
      [n]

/-- Haglund's diagonal bounce points `0 = j_0 < j_1 < ... < j_b = n` of a grid Dyck path `D`,
generated from `0` by repeatedly stepping `j ↦ D.eastY ⟨j, hj⟩` until `n` is reached. -/
def bouncePoints {n : ℕ} (D : GridDyckPath n) : List ℕ :=
  bouncePointsGo D n 0

/-- Haglund's diagonal bounce statistic `bounce(D) = ∑_{i=1}^{b-1} (n - j_i)` on a grid Dyck path
`D : GridDyckPath n`. -/
def bounce {n : ℕ} (D : GridDyckPath n) : ℕ :=
  ((D.bouncePoints.dropLast.drop 1).map fun j ↦ n - j).sum

end GridDyckPath

/-- Garsia–Haglund combinatorial $q,t$-Catalan sum
`∑ D : GridDyckPath n, q ^ D.area * t ^ D.bounce` over a semiring `R`. -/
noncomputable def qtCatalan {R : Type*} [Semiring R] (n : ℕ) (q t : R) : R :=
  ∑ D : GridDyckPath n, q ^ D.area * t ^ D.bounce

/-- Universal combinatorial $q,t$-Catalan polynomial `C_n(X_0, X_1) ∈ MvPolynomial (Fin 2) ℤ`,
where `X 0` tracks `area` and `X 1` tracks `bounce`. -/
noncomputable def qtCatalanPoly (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  qtCatalan n (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- **Garsia–Haglund and Haiman $q,t$-Symmetry Theorem** (Haiman, 2001, *J. Amer. Math. Soc.* 14,
941–1006; Garsia–Haglund, 2002, *Discrete Math.* 256, 677–717): for every `n : ℕ`, the
combinatorial $q,t$-Catalan polynomial `qtCatalanPoly n ∈ MvPolynomial (Fin 2) ℤ` is invariant
under swapping the variables `X 0` (`area`) and `X 1` (`bounce`). -/
@[eval_problem]
theorem garsiaHaglund_qtCatalanPoly_symm (n : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (qtCatalanPoly n) = qtCatalanPoly n := by
  sorry

end LeanEval.Combinatorics.GarsiaHaglundQtCatalanSymmetry
