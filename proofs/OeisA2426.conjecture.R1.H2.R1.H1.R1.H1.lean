import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H1_R1

namespace TrinomialLift

open Polynomial Finset

-- The coefficient identification is reused from the merged proof of the prime direction.
noncomputable abbrev T : ℤ[X] := 1 + X + X^2

lemma central (n : ℕ) : (T^n).coeff n = (OeisA2426.a n : ℤ) := by
  have expandTwo (j : ℕ) : (1 + X^2 : ℤ[X])^j = expand ℤ 2 ((1 + X)^j) := by simp
  rw [show T = (1 + X^2) + X by ring, add_pow, finsetSum_coeff]
  simp only [coeff_mul_natCast, coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ j ∈ (range (n+1)).filter (fun j => 2 ∣ j),
          (j.choose (j/2) : ℤ) * n.choose j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.sub_sub_self hjn, expandTwo, coeff_expand (by decide), coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold OeisA2426.a
      push_cast
      refine sum_bij' (fun j _ => j/2) (fun k _ => 2*k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨h, _⟩ := mem_filter.mp hj
        simp only [mem_range] at *
        omega
      · intro k hk
        apply mem_filter.mpr
        refine ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
        simp only [mem_range] at hk
        omega
      · intro j hj
        exact Nat.mul_div_cancel' (mem_filter.mp hj).2
      · intro k _
        omega
      · intro j hj
        rw [Nat.mul_div_cancel' (mem_filter.mp hj).2, mul_comm]

lemma frobenius_dvd (F : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    (p : ℤ[X]) ∣ F^p - expand ℤ p F := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← Polynomial.C_eq_natCast, C_dvd_iff_dvd_coeff]
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod p)) _ = _
  rw [← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand, ← ZMod.expand_card,
    sub_self, coeff_zero]

lemma coefficient_step (F : ℤ[X]) {p : ℕ} (hp : p.Prime) (j i : ℕ) :
    (F^(p^(j+1))).coeff (p*i) ≡ (F^(p^j)).coeff i [ZMOD (p:ℤ)^(j+1)] := by
  have hd := dvd_sub_pow_of_dvd_sub (frobenius_dvd F hp) j
  rw [← pow_mul, ← map_pow, ← Polynomial.C_eq_natCast, ← map_pow,
    C_dvd_iff_dvd_coeff] at hd
  specialize hd (p*i)
  rw [coeff_sub, coeff_expand_mul' hp.pos, ← pow_succ'] at hd
  exact (Int.modEq_iff_dvd.mpr hd).symm

lemma power_step {p : ℕ} (hp : p.Prime) (j : ℕ) :
    OeisA2426.a (p^(j+1)) ≡ OeisA2426.a (p^j) [MOD p^(j+1)] := by
  have hc := coefficient_step T hp j (p^j)
  rw [← pow_succ', central, central] at hc
  exact_mod_cast hc

lemma stable_from {p : ℕ} (hp : p.Prime) (j k : ℕ) (hjk : j ≤ k) :
    OeisA2426.a (p^k) ≡ OeisA2426.a (p^j) [MOD p^(j+1)] := by
  induction k, hjk using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ k h ih => exact ((power_step hp k).of_dvd (pow_dvd_pow _ (by omega))).trans ih

lemma three_power_residue (k : ℕ) (hk : 0 < k) : OeisA2426.a (3^k) ≡ 7 [MOD 9] := by
  simpa [OeisA2426.a_3] using stable_from Nat.prime_three 1 k hk

end TrinomialLift

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1.H1 := TrinomialLift.three_power_residue

