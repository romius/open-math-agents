import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3

/-!
The deterministic fourth-moment cost of an empty square interval.
Credit: @romius
-/

open Finset
open scoped Classical

namespace SquarePrimes

noncomputable def mass (N x : ℕ) : ℝ := ∑ p ∈ (Ioc x (x+N)).filter Nat.Prime, Real.log p

noncomputable def moment (N : ℕ) : ℝ := ∑ x ∈ Ico (N^2) (16*N^2), (mass N x - N)^4

/-- Missing each prime in one square interval makes every one of N
consecutive length-N windows carry zero prime weight. -/
theorem empty_square_cost {N k : ℕ} (hN : 0 < N) (hk : k ∈ Ico N (4*N))
    (hempty : ∀ p ∈ Set.Ioo (k^2) ((k+1)^2), ¬ Nat.Prime p) :
    (N:ℝ)^5 ≤ moment N := by
  let starts := Ico (k^2) (k^2 + N)
  obtain ⟨hlo,hhi⟩ := mem_Ico.1 hk
  have hleft := Nat.pow_le_pow_left hlo 2
  have hright := Nat.pow_le_pow_left (show k+1 ≤ 4*N by omega) 2
  have hsub : starts ⊆ Ico (N^2) (16*N^2) := by
    intro x hx
    obtain ⟨hx0,hx1⟩ := mem_Ico.1 hx
    exact mem_Ico.2 ⟨hleft.trans hx0,by nlinarith⟩
  have hmass (x : ℕ) (hx : x ∈ starts) : mass N x = 0 := by
    obtain ⟨hx0,hx1⟩ := mem_Ico.1 hx
    have he : (Ioc x (x+N)).filter Nat.Prime = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro p hp
      obtain ⟨hwin,hp'⟩ := mem_filter.1 hp
      obtain ⟨hxp,hpx⟩ := mem_Ioc.1 hwin
      exact hempty p ⟨hx0.trans_lt hxp,by nlinarith⟩ hp'
    simp [mass,he]
  have hcard : starts.card = N := by simp [starts]
  calc
    (N:ℝ)^5 = ∑ _x ∈ starts, (N:ℝ)^4 := by simp [hcard]; ring
    _ = ∑ x ∈ starts, (mass N x - N)^4 := by
      apply sum_congr rfl
      intro x hx
      rw [hmass x hx,zero_sub]
      ring
    _ ≤ moment N := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)

end SquarePrimes

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3.H2 := by
  intro N k hN hk he
  exact SquarePrimes.empty_square_cost hN hk he

