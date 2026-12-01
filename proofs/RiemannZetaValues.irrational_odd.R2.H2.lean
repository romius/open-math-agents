import OMAReductions.R_RiemannZetaValues_irrational_odd_R2

-- Step RiemannZetaValues.irrational_odd.R2.H2: hypothesis H2 of reduction RiemannZetaValues.irrational_odd.R2
-- Credit: @romius
-- H2 := ∀ q : ℕ, 0 < q → ∃ M : ℕ, 0 < M ∧   ∀ n : ℕ, 0 < n → 2 ^ (2*n-1) ≤ q →   let A := ∑ k ∈ Finset.range M, (1 : ℚ) / ((k : ℚ) + 1) ^ (2*n+1)   (q : ℚ) * (A + 1 / ((M : ℚ) * (M + 1) ^ (2*n-1))) < (⌊(q : ℚ) * A⌋ : ℚ) + 1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R2.H2 := by
  sorry

