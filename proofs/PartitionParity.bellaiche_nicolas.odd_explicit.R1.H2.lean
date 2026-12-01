import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1

-- Step PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2: hypothesis H2 of reduction PartitionParity.bellaiche_nicolas.odd_explicit.R1
-- Credit: @romius
-- H2 := ∀ x : ℝ, 2 ≤ x → exp (exp 24) / 8 < x →   ∃ h : ℕ, log (log x) ≤ 8 * (h : ℝ) ∧     0.28 * exp ((h : ℝ) - 2) * sqrt x / log x ≤       ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1.H2 := by
  sorry

