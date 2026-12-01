import OMAReductions.R_mo_253899_R1

-- Step mo-253899.R1.H3: hypothesis H3 of reduction mo-253899.R1
-- Credit: @romius
-- H3 := ∀ M N : Multiset ℕ, (∀ n ∈ M, n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10) →     (∀ n ∈ N, n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10) → prod M = prod N → M = N  private lemma prod_add' (M N : Multiset ℕ) : prod (M+N) = prod M * prod N := by   simp [prod]  private lemma prod_pos' (M : Multiset ℕ) (h : ∀ n ∈ M, 4 ≤ n) : 0 < prod M := by   induction M using Multiset.induction_on with   | empty => simp [prod]   | cons n T ih =>     have hn : 4 ≤ n := h _ (by simp)     have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)     have hc : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by       linarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < n), Real.pi_pos], by       apply (div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mpr       nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hn')]⟩     simpa [prod] using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hc)       (ih (fun i hi => h i (by simp [hi])))  private lemma invert {a b c x y : ℤ} (hd : a*c-b^2 ≠ 0)     (hx : a*x+b*y=0) (hy : b*x+c*y=0) : x=0 ∧ y=0 := by   constructor   · apply (mul_eq_zero.mp (show (a*c-b^2)*x=0 by linear_combination c*hx-b*hy)).resolve_left hd   · apply (mul_eq_zero.mp (show (a*c-b^2)*y=0 by linear_combination a*hy-b*hx)).resolve_left hd

theorem OMA.solution : OMA.R_mo_253899_R1.H3 := by
  sorry

