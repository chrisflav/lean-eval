import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import EvalTools.Markers

namespace LeanEval.Combinatorics.MolloyReedBrooksStability

/-!
# The Molloy–Reed Brooks Stability Theorem

By Brooks' theorem, a finite simple graph `G` of maximum degree at most `Δ ≥ 3` is `Δ`-colorable
if and only if every induced subgraph on at most `Δ + 1` vertices is `Δ`-colorable (equivalently,
`G` contains no `K_{Δ + 1}`). Molloy and Reed (*J. Combin. Theory Ser. B* **109** (2014),
134–195, Theorem 1), resolving a stability question of Reed (*J. Combin. Theory Ser. B* **76**
(1999), 136–149), determined the sharp threshold below `Δ` at which this `(Δ + 1)`-vertex local
characterization of `c`-colorability persists for all sufficiently large `Δ`.

Defining the Brooks stability threshold
`k_Δ = ⌊√(Δ + 1/4) - 3/2⌋ = max {k ∈ ℤ | (k + 1) * (k + 2) ≤ Δ}`,
Molloy and Reed proved that there exists `Δ₀ : ℕ` such that for every `Δ ≥ Δ₀`, every finite
simple graph `G` with `G.maxDegree ≤ Δ`, and every `c : ℕ` satisfying `c ≥ Δ + 1 - k_Δ`, the
graph `G` is `c`-colorable if and only if every induced subgraph of `G` on at most `Δ + 1`
vertices is `c`-colorable.

The color bound `c ≥ Δ + 1 - k_Δ` is sharp: at `Δ = (k + 1) * (k + 2)` and `c = Δ - k_Δ`, joining
an independent set of size `k + 2` completely to a `(c - 1)`-clique and via balanced residue
fibers to a `c`-clique produces a `(c + 1)`-vertex-critical graph of maximum degree `Δ` on
`2 * Δ - k + 1 > Δ + 1` vertices whose every induced subgraph on at most `Δ + 1` vertices is
`c`-colorable.
-/

/-- The **Brooks stability threshold** `k_Δ = ⌊√(Δ + 1/4) - 3/2⌋ : ℤ` of Molloy and Reed (2014),
equal to the greatest integer `k` satisfying `(k + 1) * (k + 2) ≤ Δ`. -/
noncomputable def brooksThresholdK (Δ : ℕ) : ℤ :=
  ⌊Real.sqrt ((Δ : ℝ) + 1 / 4) - 3 / 2⌋

/-- **Molloy–Reed Brooks Stability Theorem** (Molloy & Reed, *J. Combin. Theory Ser. B* **109**
(2014), 134–195, Theorem 1): there exists `Δ₀ : ℕ` such that for all `Δ ≥ Δ₀`, every finite
simple graph `G` on `Fin n` with `G.maxDegree ≤ Δ`, and every `c : ℕ` with
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, `G` is `c`-colorable if and only if every induced
subgraph of `G` on at most `Δ + 1` vertices is `c`-colorable. -/
@[eval_problem]
theorem molloy_reed_brooks_stability :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ (c : ℤ) →
        (G.Colorable c ↔
          ∀ S : Finset (Fin n), S.card ≤ Δ + 1 → (G.induce (S : Set (Fin n))).Colorable c) := by
  sorry

end LeanEval.Combinatorics.MolloyReedBrooksStability
