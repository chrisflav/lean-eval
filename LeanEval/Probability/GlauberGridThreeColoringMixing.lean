import EvalTools.Markers
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Probability.UniformOn
import TauCeti.Probability.MarkovChain.Mixing

/-!
# Goldberg–Martin–Paterson Polynomial Mixing Theorem for Grid 3-Colorings

This file formalizes Theorem 3.1 of L. A. Goldberg, R. Martin, and M. Paterson,
*Random sampling of 3-colourings in $\mathbb{Z}^2$*, Random Structures & Algorithms **24** (2004),
no. 3, 279–302: for all rectangular grid dimensions $2 \le m \le n$, the single-site uniform
Glauber dynamics on proper $3$-colorings of the $m \times n$ rectangular grid mixes to
total-variation distance $1 / 4$ from the uniform distribution in $O(m^4 n^9)$ steps.

At each step from a proper $3$-coloring $c$ of the $m \times n$ grid graph
`rectGridGraph m n = (SimpleGraph.pathGraph m).boxProd (SimpleGraph.pathGraph n)`, a vertex
$v \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ and a candidate color $k \in \mathrm{Fin}\,3$ are
chosen uniformly at random. If $k$ differs from $c(w)$ for every neighbor $w$ of $v$, the color at
$v$ is updated to $k$; otherwise the coloring remains unchanged.
-/

namespace LeanEval.Probability.GlauberGridThreeColoringMixing

open MeasureTheory ProbabilityTheory

/-- The finite `m × n` rectangular grid graph on `Fin m × Fin n`, defined as the Cartesian box
product of the path graphs `SimpleGraph.pathGraph m` and `SimpleGraph.pathGraph n`. -/
abbrev rectGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  (SimpleGraph.pathGraph m).boxProd (SimpleGraph.pathGraph n)

/-- Proper `3`-colorings of the `m × n` rectangular grid graph. -/
abbrev GridThreeColoring (m n : ℕ) : Type :=
  (rectGridGraph m n).Coloring (Fin 3)

/-- Discrete measurable space on proper `3`-colorings of `rectGridGraph m n`. -/
instance instMeasurableSpaceGridThreeColoring (m n : ℕ) :
    MeasurableSpace (GridThreeColoring m n) :=
  ⊤

/-- Every singleton in `GridThreeColoring m n` is measurable. -/
instance instMeasurableSingletonClassGridThreeColoring (m n : ℕ) :
    MeasurableSingletonClass (GridThreeColoring m n) :=
  ⟨fun _ ↦ trivial⟩

/-- Finiteness of the set of proper `3`-colorings of `rectGridGraph m n`. -/
instance instFiniteGridThreeColoring (m n : ℕ) : Finite (GridThreeColoring m n) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-- Single-site recoloring of a proper `3`-coloring `c` of `rectGridGraph m n` at vertex `v` to
color `k`, given that `k` differs from `c w` for every neighbor `w` of `v`. -/
def glauberRecolor {m n : ℕ} (c : GridThreeColoring m n) (v : Fin m × Fin n) (k : Fin 3)
    (h : ∀ w, (rectGridGraph m n).Adj v w → k ≠ c w) : GridThreeColoring m n :=
  SimpleGraph.Coloring.mk (Function.update c v k) <| by
    intro u w hadj
    rcases eq_or_ne u v with rfl | huv
    · have hwv : w ≠ u := ((rectGridGraph m n).ne_of_adj hadj).symm
      simpa [Function.update_self, Function.update_of_ne hwv] using h w hadj
    · rcases eq_or_ne w v with rfl | hwv
      · simpa [Function.update_self, Function.update_of_ne huv] using (h u hadj.symm).symm
      · simpa [Function.update_of_ne huv, Function.update_of_ne hwv] using c.valid hadj

/-- Deterministic outcome of proposing color `k` at vertex `v` from proper `3`-coloring `c`:
recolors `v` to `k` if no neighbor of `v` has color `k`, and retains `c` otherwise. -/
noncomputable def glauberStep {m n : ℕ} (c : GridThreeColoring m n)
    (v : Fin m × Fin n) (k : Fin 3) : GridThreeColoring m n := by
  classical
  exact if h : ∀ w, (rectGridGraph m n).Adj v w → k ≠ c w then glauberRecolor c v k h else c

/-- Transition kernel of single-site uniform Glauber dynamics on proper `3`-colorings of
`rectGridGraph m n`: from a proper `3`-coloring `c`, choose a vertex-color pair
`(v, k) ∈ (Fin m × Fin n) × Fin 3` uniformly at random and apply `glauberStep c v k`. -/
noncomputable def glauberKernel (m n : ℕ) :
    Kernel (GridThreeColoring m n) (GridThreeColoring m n) :=
  Kernel.ofFunOfCountable fun c ↦
    (uniformOn (Set.univ : Set ((Fin m × Fin n) × Fin 3))).map fun p ↦
      glauberStep c p.1 p.2

/-- **Goldberg–Martin–Paterson Polynomial Mixing Theorem for Grid `3`-Colorings**
(L. A. Goldberg, R. Martin, and M. Paterson, *Random sampling of 3-colourings in `ℤ²`*,
*Random Structures & Algorithms* **24** (2004), no. 3, 279–302, Theorem 3.1): there exists a
universal constant `C : ℕ` such that for all `2 ≤ m ≤ n`, the mixing time to total-variation
distance `1 / 4` from the uniform distribution of single-site uniform Glauber dynamics on proper
`3`-colorings of the `m × n` rectangular grid is at most `C * m ^ 4 * n ^ 9`. -/
@[eval_problem]
theorem glauber_grid_three_coloring_mixing :
    ∃ C : ℕ, ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (glauberKernel m n).mixingTime
        (uniformOn (Set.univ : Set (GridThreeColoring m n))) (1 / 4) ≤
        (C * m ^ 4 * n ^ 9 : ℕ) := by
  sorry

end LeanEval.Probability.GlauberGridThreeColoringMixing
