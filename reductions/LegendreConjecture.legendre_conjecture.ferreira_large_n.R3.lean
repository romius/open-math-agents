import FormalConjectures.Wikipedia.LegendreConjecture
import Mathlib

/-!
A fourth-moment sufficient condition for a prime between all sufficiently
large consecutive squares. Center the logarithmic prime weight of a window
of length N at N. A missing square interval contains at least N such
windows, contributing at least N^5 to the fourth moment of the whole block.
The required upper bound is an open analytic input. For the underlying moment method, see Lemma 1 of
Distribution of Large Gaps Between Primes, https://arxiv.org/abs/1802.07609.
Credit: @romius
-/

open Filter Finset

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3

/-- A fourth-moment estimate for logarithmic prime weights in windows of
length N starting at integers in [N²,16N²). -/
def H1 : Prop :=
  let mass (N x : ℕ) : ℝ := ∑ p ∈ (Ioc x (x+N)).filter Nat.Prime, Real.log p
  ∀ᶠ N : ℕ in atTop, (∑ x ∈ Ico (N^2) (16*N^2), (mass N x - N)^4) < (N:ℝ)^5

/-- Deterministic cost of any empty consecutive-square interval indexed by
k in the block [N,4N). -/
def H2 : Prop :=
  let mass (N x : ℕ) : ℝ := ∑ p ∈ (Ioc x (x+N)).filter Nat.Prime, Real.log p
  ∀ N k : ℕ, 0 < N → k ∈ Ico N (4*N) →
    (∀ p ∈ Set.Ioo (k^2) ((k+1)^2), ¬ Nat.Prime p) →
    (N:ℝ)^5 ≤ ∑ x ∈ Ico (N^2) (16*N^2), (mass N x - N)^4

theorem main : H1 → H2 → type_of% @LegendreConjecture.legendre_conjecture.ferreira_large_n := by
  intro upper lower
  filter_upwards [upper,eventually_gt_atTop (0 : ℕ)] with N hu hN
  by_contra! h
  exact hu.not_ge (lower N N hN (mem_Ico.2 ⟨le_rfl,by omega⟩) h)

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3
