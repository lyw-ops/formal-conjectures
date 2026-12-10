/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Degree-four sum-of-squares bounds for Paley cliques

Randomstrasse 101, Conjecture 28. The degree-four clique relaxation is the moment
matrix program of Kunisky and Yu, equation (10) with $d=2$.

*References:*
- [Randomstrasse 101, Problems 25–29](https://randomstrasse101.math.ethz.ch/posts/PaleyGraph/).
- [Kunisky and Yu, *A degree 4 sum-of-squares lower bound for the clique number
  of the Paley graph*](https://doi.org/10.4230/LIPIcs.CCC.2023.30).
-/

@[expose] public section

namespace PaleyCliqueSumOfSquares

/-- Square-free monomials of degree at most two index the rows and columns. -/
abbrev Idx (V : Type*) := {S : Finset V // S.card ≤ 2}

/-- The constant monomial. -/
def emptyIndex {V : Type*} : Idx V := ⟨∅, by simp⟩

/-- A degree-one monomial. -/
def vertexIndex {V : Type*} (v : V) : Idx V := ⟨{v}, by simp⟩

/-- Feasibility in the degree-four clique SDP. Each entry is a moment indexed by
the union of its two monomials, and moments containing a nonedge vanish. -/
def Feasible {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Matrix (Idx V) (Idx V) ℝ) : Prop :=
  M emptyIndex emptyIndex = 1 ∧
    (∀ i j k l : Idx V, i.val ∪ j.val = k.val ∪ l.val → M i j = M k l) ∧
    (∀ i j : Idx V, ¬ G.IsClique (↑(i.val ∪ j.val) : Set V) → M i j = 0) ∧
    M.PosSemidef

/-- **Randomstrasse 101, Conjecture 28.** Every feasible degree-four clique moment
matrix for the Paley graph has objective $O(p^{1/2-\varepsilon})$, uniformly over
sufficiently large primes congruent to one modulo four. -/
@[category research open, AMS 5 90]
theorem paley_clique_sum_of_squares :
    ∃ (ε C : ℝ) (p₀ : ℕ), 0 < ε ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → p % 4 = 1 →
        ∀ M : Matrix (Idx (ZMod p)) (Idx (ZMod p)) ℝ, Feasible (PaleyGraph.paleyGraph p) M →
          ∑ v, M emptyIndex (vertexIndex v) ≤ C * (p : ℝ) ^ (1 / 2 - ε) := by
  sorry

/-- Idempotence identifies the first moment of a vertex with its diagonal entry. -/
@[category test, AMS 5]
theorem paley_clique_sum_of_squares.test.vertex_diagonal {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M : Matrix (Idx V) (Idx V) ℝ} (hM : Feasible G M) (v : V) :
    M emptyIndex (vertexIndex v) = M (vertexIndex v) (vertexIndex v) := by
  apply hM.2.1
  simp [emptyIndex, vertexIndex]

/-- Evaluation at the empty clique yields a feasible moment matrix for every finite graph. -/
@[category test, AMS 5]
theorem paley_clique_sum_of_squares.test.feasible_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ∃ M, Feasible G M := by
  classical
  refine ⟨fun i j => if i.val ∪ j.val = ∅ then 1 else 0, ?_, ?_, ?_, ?_⟩
  · simp [emptyIndex]
  · intro i j k l h
    simp only [h]
  · intro i j h
    change (if i.val ∪ j.val = ∅ then (1 : ℝ) else 0) = 0
    split_ifs with hu
    · exact (h (by simp [hu])).elim
    · rfl
  · let v : Idx V → ℝ := fun i => if i.val = ∅ then 1 else 0
    have heq : (fun i j : Idx V => if i.val ∪ j.val = ∅ then (1 : ℝ) else 0) =
        Matrix.vecMulVec v (star v) := by
      ext i j
      by_cases hi : i.val = ∅ <;> by_cases hj : j.val = ∅ <;>
        simp [Matrix.vecMulVec, v, hi, hj]
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star v

end PaleyCliqueSumOfSquares
