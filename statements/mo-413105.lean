import Mathlib

/-!
# A directed graph on sets of primes

Source: https://mathoverflow.net/questions/413105
Credit: @romius

James Propp asks whether the underlying undirected graph has infinite diameter
and whether infinitely many ordered pairs admit at least two distinct arcs.
Each integer greater than one is one directed arc. The finite examples and
the table of small prime supports in the post illustrate these questions.
-/

namespace OMA.S_mo_413105

/-- A nonempty finite set of primes. -/
abbrev Vertex := {S : Finset ℕ // S.Nonempty ∧ ∀ p ∈ S, Nat.Prime p}

/-- Integer `n` witnesses a particular directed arc from `S` to `T`. -/
def IsArc (n : ℕ) (S T : Vertex) : Prop :=
  1 < n ∧ n.primeFactors = S.val ∧ (n + 1).primeFactors = T.val

/-- Forget arc direction and multiplicity to measure graph distance. -/
def graph : SimpleGraph Vertex where
  Adj S T := S ≠ T ∧ ((∃ n, IsArc n S T) ∨ ∃ n, IsArc n T S)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The two questions on diameter and multiple directed arcs. -/
theorem main :
    (∀ D : ℕ, ∃ S T : Vertex, D < graph.dist S T) ∧
      {e : Vertex × Vertex | ∃ n m : ℕ,
        n ≠ m ∧ IsArc n e.1 e.2 ∧ IsArc m e.1 e.2}.Infinite := by
  sorry

end OMA.S_mo_413105

