import Mathlib

/-!
# Conjugate solutions of a one-variable equation in a free group

Source: https://mathoverflow.net/questions/125844
Credit: @romius

The ordered product has one factor per exponent, as in the one-factor example.
The question gives integer exponents. A zero exponent erases a variable factor,
and the author's one-factor argument for uniqueness uses a nonzero exponent.
This formulation retains the printed range.
-/

namespace OMA.S_mo_125844

/-- Evaluate the word at the conjugate y of u, keeping the coefficient order. -/
def word {G : Type*} [Group G] {n : ℕ} (a : Fin (n + 1) → G) (k : Fin n → ℤ)
    (y : G) : G :=
  (List.ofFn fun i : Fin n => a i.castSucc * y ^ k i).prod * a (Fin.last n)

/-- Two conjugators represent the same solution exactly when they give the same y. -/
def solutionConjugates {G : Type*} [Group G] {n : ℕ} (a : Fin (n + 1) → G)
    (k : Fin n → ℤ) (u : G) : Set G :=
  {y | (∃ x : G, x⁻¹ * u * x = y) ∧ ∃ l : ℤ, word a k y = u ^ l}

/-- Kvashchuk's proposed bound for a nontrivial u which is not a proper power. -/
theorem main :
    ∀ (rank n : ℕ), 2 ≤ rank → 0 < n →
    ∀ (a : Fin (n + 1) → FreeGroup (Fin rank)), (∀ i, a i ≠ 1) →
    ∀ (k : Fin n → ℤ) (u : FreeGroup (Fin rank)), u ≠ 1 →
    (∀ (v : FreeGroup (Fin rank)) (m : ℕ), 2 ≤ m → v ^ m ≠ u) →
    (solutionConjugates a k u).encard ≤ n := by
  sorry

end OMA.S_mo_125844

