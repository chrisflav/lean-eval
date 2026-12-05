import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import EvalTools.Markers

namespace LeanEval.Analysis.DeBrangesTransferMatrixComparability

/-!
# de Branges Transfer-Matrix Comparability Theorem

For two-dimensional canonical differential systems $J u'(x) = -z H(x) u(x)$, a normalized
transfer matrix is an entire matrix function $T : \mathbb{C} \to \mathrm{SL}(2, \mathbb{C})$
that is real on $\mathbb{R}$, satisfies $T(0) = I_2$, and is $J$-contractive on the open
upper half-plane $\mathbb{H}$ in the sense that $i (T(z)^* J T(z) - J) \ge 0$ for all
$z \in \mathbb{H}$, where $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$.

Equivalently, for each $\tau \in \mathbb{H}$ the inverse Möbius action $T(\tau)^{-1}$ maps the
closed upper half-sphere $\overline{\mathbb{C}^+} \subseteq \widehat{\mathbb{C}}$ into itself.
de Branges's comparability (ordering) theorem asserts that if two normalized transfer matrices
$T_1, T_2$ admit a common generalized Herglotz function in the intersection of their Weyl disks—that
is, $T_2(\tau)^{-1} \cdot F(\tau) = T_1(\tau)^{-1} \cdot G(\tau)$ on $\mathbb{H}$ for some
generalized Herglotz functions $F, G : \mathbb{H} \to \overline{\mathbb{C}^+}$—then $T_1$ and
$T_2$ are comparable in the transfer-matrix order: either $T_1 T_2^{-1}$ or $T_2 T_1^{-1}$ is
itself a normalized transfer matrix.

## References

* L. de Branges, *"Some Hilbert spaces of entire functions"*, Trans. Amer. Math. Soc. **96**
  (1960), no. 2, 259–295; *"Some Hilbert spaces of entire functions. II"*, Trans. Amer. Math. Soc.
  **99** (1961), no. 1, 118–152.
* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice-Hall, 1968, Theorems 35 and 40.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics **70**,
  2018, Theorems 5.2 and 6.1.
-/

open Matrix
open scoped ComplexOrder Manifold OnePoint

section Definitions

/-- The canonical complex $2 \times 2$ symplectic matrix
$J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def symplecticJ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- The Hermitian $J$-form matrix $i (B^* J B - J)$ associated with $B \in M_2(\mathbb{C})$. -/
def jFormMatrix (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • (Bᴴ * symplecticJ * B - symplecticJ)

/-- A matrix-valued entire function $A : \mathbb{C} \to M_2(\mathbb{C})$ is an entire real
$\mathrm{SL}(2)$ function if it has entire entries, $\det A(z) = 1$ everywhere, and real entries
on $\mathbb{R}$. -/
def IsEntireRealSL2 (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ i j, Differentiable ℂ (fun z ↦ A z i j)) ∧
    (∀ z : ℂ, (A z).det = 1) ∧
    (∀ x : ℝ, ∀ i j, (A x i j).im = 0)

/-- A normalized transfer matrix function is an entire real $\mathrm{SL}(2)$ matrix function
normalized by $A(0) = I_2$ and satisfying the $J$-contractive condition
$i (A(z)^* J A(z) - J) \ge 0$ on the open upper half-plane $\mathbb{H}$. -/
def IsTransferMatrixFun (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsEntireRealSL2 A ∧ A 0 = 1 ∧
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (jFormMatrix (A z)).PosSemidef

/-- The closed upper half-plane together with $\infty$ embedded in the Riemann sphere
`OnePoint ℂ`. -/
def closedUpperHalfSphere : Set (OnePoint ℂ) :=
  insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 0 ≤ z.im})

/-- A generalized Herglotz function is a holomorphic map $F : \mathbb{H} \to \widehat{\mathbb{C}}$
whose values lie in `closedUpperHalfSphere`. -/
def IsHerglotz (F : UpperHalfPlane → OnePoint ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ τ : UpperHalfPlane, F τ ∈ closedUpperHalfSphere

/-- Homogeneous projection $\mathbb{C}^2 \to \widehat{\mathbb{C}} = \mathrm{OnePoint}\ \mathbb{C}$,
sending $(v_0, v_1)$ to $v_0 / v_1$ when $v_1 \neq 0$ and $\infty$ when $v_1 = 0$. -/
noncomputable def projSphere (v : Fin 2 → ℂ) : OnePoint ℂ :=
  if v 1 = 0 then ∞ else ((v 0 / v 1 : ℂ) : OnePoint ℂ)

/-- The projective Möbius action of a $2 \times 2$ complex matrix $B$ on the Riemann sphere
`OnePoint ℂ`. -/
noncomputable def moebiusAct (B : Matrix (Fin 2) (Fin 2) ℂ) (w : OnePoint ℂ) : OnePoint ℂ :=
  w.elim (projSphere ![B 0 0, B 1 0])
    (fun z : ℂ ↦ projSphere ![B 0 0 * z + B 0 1, B 1 0 * z + B 1 1])

end Definitions

/-- **de Branges Transfer-Matrix Comparability Theorem**: if $T_1, T_2 \in \mathcal{TM}$ are
normalized transfer matrices and $F, G \in \overline{\mathcal{F}}$ are generalized Herglotz
functions satisfying $T_2(\tau)^{-1} \cdot F(\tau) = T_1(\tau)^{-1} \cdot G(\tau)$ for all
$\tau \in \mathbb{H}$, then either $T_1 T_2^{-1} \in \mathcal{TM}$ or
$T_2 T_1^{-1} \in \mathcal{TM}$. -/
@[eval_problem]
theorem deBranges_transferMatrix_comparability {T₁ T₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hT₁ : IsTransferMatrixFun T₁) (hT₂ : IsTransferMatrixFun T₂)
    {F G : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F) (hG : IsHerglotz G)
    (hinter : ∀ τ : UpperHalfPlane,
      moebiusAct (T₂ τ)⁻¹ (F τ) = moebiusAct (T₁ τ)⁻¹ (G τ)) :
    IsTransferMatrixFun (fun z ↦ T₁ z * (T₂ z)⁻¹) ∨
      IsTransferMatrixFun (fun z ↦ T₂ z * (T₁ z)⁻¹) := by
  sorry

end LeanEval.Analysis.DeBrangesTransferMatrixComparability
