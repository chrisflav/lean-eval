import Mathlib
import EvalTools.Markers

namespace LeanEval.GroupTheory.OsinTwoConjugacyClassesEmbedding

/-!
# Osin's Two-Conjugacy-Class Embedding Theorem

Every countable torsion-free group $H$ embeds into a $2$-generated torsion-free group $G$
having exactly two conjugacy classes (that is, $G$ is nontrivial and all non-identity elements
of $G$ are conjugate).

Proved by Denis Osin (2010, *Ann. of Math.* (2) 172(1), 1–39, Corollary 1.2, deduced from
Theorem 1.1 via small cancellation theory over relatively hyperbolic groups). In particular,
applying this theorem to $\mathbb{Z}$ yields the first examples of infinite finitely generated
(indeed $2$-generated) groups with exactly two conjugacy classes, resolving a long-standing
question of Higman, Neumann, and Neumann.

The statement requires **zero new definitions** beyond Mathlib (`Group`, `Countable`,
`IsMulTorsionFree`, `MonoidHom`, `Function.Injective`, `Subgroup.closure`, `ConjClasses`,
`Nat.card`). Note that since `Nat.card` assigns `0` to infinite types, the equality
`Nat.card (ConjClasses G) = 2` asserts precisely that `ConjClasses G` is finite of
cardinality `2`.
-/

universe u

/-- **Osin's two-conjugacy-class embedding theorem** (Osin 2010, *Ann. of Math.* (2) 172(1),
1–39, Corollary 1.2): every countable torsion-free group $H$ embeds into a $2$-generated
torsion-free group $G$ with exactly two conjugacy classes. -/
@[eval_problem]
theorem osin_two_conjugacy_classes_embedding
    (H : Type u) [Group H] [Countable H] [IsMulTorsionFree H] :
    ∃ (G : Type u) (_ : Group G) (φ : H →* G),
      Function.Injective φ ∧
      (∃ a b : G, Subgroup.closure {a, b} = ⊤) ∧
      IsMulTorsionFree G ∧
      Nat.card (ConjClasses G) = 2 := by
  sorry

end LeanEval.GroupTheory.OsinTwoConjugacyClassesEmbedding
