import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H1_R1

/-! The integral trace identity follows Pan and Sun, Lemma 2.1. The proof of fourth-power stability below uses the binomial theorem and coefficientwise Frobenius. The coefficient identification is reused from the merged prime-direction proof. -/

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

end TrinomialLift

namespace TrinomialLift

open Polynomial Finset

def weight (s : ℕ) : ℤ := if 3 ∣ s then 2 else -1

lemma square_root_relations {w : ℂ} (h3 : w^3 = 1) (hs : w+w^2 = -1) :
    (w^2)^3 = 1 ∧ w^2+(w^2)^2 = -1 := by
  constructor
  · calc
      _ = (w^3)^2 := by ring
      _ = _ := by rw [h3]; norm_num
  · calc
      _ = w^2+w^3*w := by ring
      _ = _ := by rw [h3, one_mul, add_comm, hs]

lemma trace_weight {w : ℂ} (h3 : w^3 = 1) (hs : w+w^2 = -1) (s : ℕ) :
    w^s + (w^2)^s = (weight s : ℂ) := by
  have hw := square_root_relations h3 hs
  have period (x : ℂ) (hx : x^3 = 1) : x^s = x^(s%3) := by
    conv_lhs => rw [← Nat.mod_add_div s 3, pow_add, pow_mul, hx, one_pow, mul_one]
  rw [period w h3, period _ hw.1]
  have hr : s%3 = 0 ∨ s%3 = 1 ∨ s%3 = 2 := by omega
  rcases hr with h | h | h
  · norm_num [weight, Nat.dvd_iff_mod_eq_zero, h]
  · simpa [weight, Nat.dvd_iff_mod_eq_zero, h] using hs
  · simpa [weight, Nat.dvd_iff_mod_eq_zero, h] using hw.2

lemma weighted_expansion {w : ℂ} (h3 : w^3 = 1) (hs : w+w^2 = -1) (n : ℕ) :
    (OeisA2426.a n : ℂ) =
    (-1)^n * ∑ i ∈ range (n+1), (n.choose i : ℂ)^2 * w^(n+i) := by
  have hC := congrArg (C : ℂ →+* ℂ[X]) hs
  have hD := congrArg (C : ℂ →+* ℂ[X]) h3
  simp only [map_add, map_pow, map_neg, map_one] at hC hD
  have hfactor : T.map (Int.castRingHom ℂ) = (X+C (-w))*(X+C (-(w^2))) := by
    simp only [T, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow,
      map_neg, map_pow]
    linear_combination (X : ℂ[X])*hC - hD
  have hc : ((T.map (Int.castRingHom ℂ))^n).coeff n = (OeisA2426.a n : ℂ) := by
    rw [← Polynomial.map_pow, coeff_map, central]
    simp
  rw [← hc, hfactor, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow, Nat.sub_sub_self hi', Nat.choose_symm hi']
  rw [show -w = (-1)*w by ring, show -(w^2) = (-1)*(w^2) by ring, mul_pow, mul_pow, ← pow_mul]
  have he : n-i+2*i=n+i := by omega
  calc
    _ = (((-1:ℂ)^(n-i)*(-1)^i) * (w^(n-i)*w^(2*i))) * (n.choose i : ℂ)^2 := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi', ← pow_add, he]; ring

lemma binomial_trace (n : ℕ) :
    2*(OeisA2426.a n : ℤ) =
    (-1)^n * ∑ i ∈ range (n+1), (n.choose i : ℤ)^2 * weight (n+i) := by
  let w := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hw : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have h3 := hw.pow_eq_one
  have hp : (w-1)*(w+w^2+1)=0 := by linear_combination h3
  have hzero := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (hw.ne_one (by decide)))
  have hs : w+w^2 = -1 := by linear_combination hzero
  have hs' := square_root_relations h3 hs
  have h1 := weighted_expansion h3 hs n
  have h2 := weighted_expansion hs'.1 hs'.2 n
  have h : 2*(OeisA2426.a n : ℂ) =
      (-1)^n * ∑ i ∈ range (n+1), (n.choose i : ℂ)^2 * (weight (n+i) : ℂ) := by
    rw [show 2*(OeisA2426.a n : ℂ) = OeisA2426.a n + (OeisA2426.a n : ℂ) by ring]
    calc
      _ = _ := congrArg₂ (· + ·) h1 h2
      _ = _ := by
        rw [← mul_add, ← sum_add_distrib]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [← mul_add, trace_weight h3 hs]
  exact_mod_cast h

end TrinomialLift

namespace TrinomialLift

open Polynomial Finset

noncomputable abbrev B : ℤ[X] := 1+X

lemma binomial_any {p : ℕ} (hp : p.Prime) (j i : ℕ) :
    ((p^(j+1)).choose i : ℤ) ≡
      (if p ∣ i then ((p^j).choose (i/p) : ℤ) else 0) [ZMOD (p:ℤ)^(j+1)] := by
  have hd := dvd_sub_pow_of_dvd_sub (frobenius_dvd B hp) j
  rw [← pow_mul, ← map_pow, ← Polynomial.C_eq_natCast, ← map_pow, C_dvd_iff_dvd_coeff] at hd
  specialize hd i
  rw [coeff_sub, ← pow_succ', coeff_expand hp.pos] at hd
  simpa only [B, coeff_one_add_X_pow] using (Int.modEq_iff_dvd.mpr hd).symm

lemma thin_product (p : ℕ) (hp : 0 < p) (D H : ℤ[X]) (hD : ∀ k, D.coeff (p*k) = 0)
    (i : ℕ) : (D * expand ℤ p H).coeff (p*i) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  intro u hu
  have hsum : u.1 + u.2 = p*i := mem_antidiagonal.mp hu
  by_cases hv : p ∣ u.2
  · have hh : p ∣ u.1 := (Nat.dvd_add_iff_left hv).mpr (hsum ▸ dvd_mul_right p i)
    obtain ⟨v,hv'⟩ := hh
    rw [hv', hD, zero_mul]
  · rw [coeff_expand hp, if_neg hv, mul_zero]

lemma binomial_block_three {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (j : ℕ) (hj : 0 < j) (i : ℕ) :
    ((p^(j+1)).choose (p*i) : ℤ) ≡ ((p^j).choose i : ℤ) [ZMOD (p:ℤ)^3] := by
  let G := expand ℤ p B
  let D := B^p-G
  let n := p^j
  have hd : (p : ℤ[X]) ∣ D := frobenius_dvd B hp
  have hD (k : ℕ) : D.coeff (p*k) = 0 := by
    change (B^p - expand ℤ p B).coeff (p*k) = 0
    rw [coeff_sub, coeff_expand_mul' hp.pos, sub_eq_zero]
    cases k with
    | zero => simp [B, coeff_one_add_X_pow, coeff_one, coeff_X]
    | succ k =>
      cases k with
      | zero => simp [B, coeff_one_add_X_pow, coeff_one, coeff_X]
      | succ k =>
        have ht : p < p * (k+1+1) := by nlinarith [hp.pos]
        rw [show (B^p).coeff (p*(k+1+1)) = (p.choose (p*(k+1+1)) : ℤ) by exact coeff_one_add_X_pow ..,
          Nat.choose_eq_zero_of_lt ht]
        simp [B, coeff_one, coeff_X]
  have hlarge : 2 < n := by
    have hple : p ≤ p^j := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ j by omega)
    dsimp [n]; have := hp.two_le; omega
  have hc : (p : ℤ) ∣ n.choose 2 := by exact_mod_cast hp.dvd_choose_pow (by decide : (2 : ℕ) ≠ 0) hlarge.ne
  let term (k : ℕ) := D^k * G^(n-k) * (n.choose k : ℤ[X])
  have he : B^(p^(j+1)) = ∑ k ∈ range (n+1), term k := by
    rw [pow_succ', pow_mul]
    change (B^p)^n = _
    rw [show B^p = D+G by dsimp [D]; ring, add_pow]
  have hfirst : (term 1).coeff (p*i) = 0 := by
    dsimp only [term]
    rw [pow_one, coeff_mul_natCast]
    have htt : (D * G^(n-1)).coeff (p*i) = 0 := by
      simpa only [G, map_pow] using thin_product p hp.pos D (B^(n-1)) hD i
    rw [htt, zero_mul]
  have hterm (k : ℕ) (hk : k ≠ 0) : (term k).coeff (p*i) ≡ 0 [ZMOD (p:ℤ)^3] := by
    by_cases h1 : k = 1
    · subst k; rw [hfirst]
    have hpoly : (p:ℤ[X])^3 ∣ term k := by
      by_cases h2 : k = 2
      · subst k
        obtain ⟨v,hv⟩ := hd
        obtain ⟨e,he'⟩ := hc
        have hcast : (n.choose 2 : ℤ[X]) = (p:ℤ[X]) * C e := by
          simpa using congrArg (C : ℤ →+* ℤ[X]) he'
        refine ⟨v^2*G^(n-2)*C e, ?_⟩
        dsimp only [term]; rw [hv, hcast]; ring
      · have hk3 : 3 ≤ k := by omega
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          ((pow_dvd_pow _ hk3).trans (pow_dvd_pow_of_dvd hd k)) _) _
    rw [← Polynomial.C_eq_natCast, ← map_pow, C_dvd_iff_dvd_coeff] at hpoly
    exact Int.modEq_zero_iff_dvd.mpr (hpoly _)
  have heq : (B^(p^(j+1))).coeff (p*i) ≡ (G^n).coeff (p*i) [ZMOD (p:ℤ)^3] := by
    rw [he, finsetSum_coeff]
    calc
      _ ≡ ∑ k ∈ range (n+1), (if k = 0 then (G^n).coeff (p*i) else 0) [ZMOD (p:ℤ)^3] := by
        apply Int.ModEq.sum
        intro k _
        by_cases hk : k = 0
        · subst k; simp [term, Int.ModEq.refl]
        · simpa only [if_neg hk] using hterm k hk
      _ = _ := by simp
  simpa only [B, G, ← map_pow, coeff_expand_mul' hp.pos, coeff_one_add_X_pow, n] using heq

lemma lift_square {p : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p:ℤ)^3]) (hb : (p:ℤ) ∣ b) :
    a^2 ≡ b^2 [ZMOD (p:ℤ)^4] := by
  obtain ⟨d,hd⟩ := h.dvd
  obtain ⟨e,he⟩ := hb
  apply Int.modEq_iff_dvd.mpr
  refine ⟨d*(2*e-(p:ℤ)^2*d), ?_⟩
  rw [show a=b-(p:ℤ)^3*d by linarith, he]
  ring

end TrinomialLift

namespace TrinomialLift

open Finset

lemma square_row {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) (hj : 0 < j) (i : ℕ)
    (hi : i ≤ p^(j+1)) :
    ((p^(j+1)).choose i : ℤ)^2 ≡
      (if p ∣ i then ((p^j).choose (i/p) : ℤ)^2 else 0) [ZMOD (p:ℤ)^4] := by
  by_cases hd : p ∣ i
  · rw [if_pos hd]
    obtain ⟨k,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp.pos]
    by_cases h0 : k = 0
    · simp [h0, Int.ModEq.refl]
    have hle : k ≤ p^j := Nat.le_of_mul_le_mul_left (by simpa only [pow_succ'] using hi) hp.pos
    rcases eq_or_lt_of_le hle with he | hlt
    · subst k; simp [pow_succ', Int.ModEq.refl]
    apply lift_square (binomial_block_three hp hp2 j hj k)
    exact_mod_cast hp.dvd_choose_pow h0 hlt.ne
  · rw [if_neg hd]
    have h := binomial_any hp j i
    rw [if_neg hd] at h
    obtain ⟨d,he⟩ := (pow_dvd_pow (p:ℤ) (show 2 ≤ j+1 by omega)).trans
      (Int.modEq_zero_iff_dvd.mp h)
    apply Int.modEq_zero_iff_dvd.mpr
    exact ⟨d^2, by rw [he]; ring⟩

lemma weight_prime_mul {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (m : ℕ) :
    weight (p*m) = weight m := by
  have hn : ¬ 3 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  simp [weight, Nat.Prime.dvd_mul Nat.prime_three, hn]

lemma sum_multiples (f : ℕ → ℤ) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (∑ i ∈ range (p*n+1), if p ∣ i then f (i/p) else 0) = ∑ k ∈ range (n+1), f k := by
  rw [← sum_filter]
  refine sum_bij' (fun i _ => i/p) (fun k _ => p*k) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := mem_filter.mp hi
    have he := Nat.mul_div_cancel' h.2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left
      (he.le.trans (Nat.le_of_lt_succ (mem_range.mp h.1))) hp))
  · intro k hk
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ (mem_range.mp hk)))), dvd_mul_right p k⟩
  · intro i hi; exact Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intro k _; exact Nat.mul_div_cancel_left k hp
  · intro i _; rfl

lemma fourth_step {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (j : ℕ) (hj : 0 < j) :
    OeisA2426.a (p^(j+1)) ≡ OeisA2426.a (p^j) [MOD p^4] := by
  have hp2 : p ≠ 2 := by omega
  have hsum : (∑ i ∈ range (p^(j+1)+1), ((p^(j+1)).choose i : ℤ)^2 * weight (p^(j+1)+i)) ≡
      ∑ k ∈ range (p^j+1), ((p^j).choose k : ℤ)^2 * weight (p^j+k) [ZMOD (p:ℤ)^4] := by
    calc
      _ ≡ ∑ i ∈ range (p^(j+1)+1), (if p ∣ i then
          ((p^j).choose (i/p) : ℤ)^2 * weight (p^j+i/p) else 0) [ZMOD (p:ℤ)^4] := by
        apply Int.ModEq.sum
        intro i hi
        have h := (square_row hp hp2 j hj i (Nat.le_of_lt_succ (mem_range.mp hi))).mul_right
          (weight (p^(j+1)+i))
        by_cases hd : p ∣ i
        · rw [if_pos hd] at h ⊢
          have hw : weight (p^(j+1)+i) = weight (p^j+i/p) := by
            obtain ⟨k,rfl⟩ := hd
            rw [pow_succ', ← Nat.mul_add, weight_prime_mul hp hp3, Nat.mul_div_cancel_left _ hp.pos]
          simpa only [hw] using h
        · simpa only [if_neg hd, zero_mul] using h
      _ = _ := by
        simpa only [pow_succ' p j] using sum_multiples
          (fun k => ((p^j).choose k : ℤ)^2 * weight (p^j+k)) hp.pos (p^j)
  have ho := hp.odd_of_ne_two hp2
  have hdouble : 2*(OeisA2426.a (p^(j+1)) : ℤ) ≡ 2*(OeisA2426.a (p^j) : ℤ) [ZMOD (p:ℤ)^4] := by
    rw [binomial_trace, binomial_trace, (show Odd (p^(j+1)) from ho.pow).neg_one_pow, (show Odd (p^j) from ho.pow).neg_one_pow]
    exact hsum.mul_left _
  apply Nat.ModEq.cancel_left_of_coprime (c := 2) (show Odd (p^4) from ho.pow).coprime_two_right.gcd_eq_one
  exact_mod_cast hdouble

lemma fourth_all {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (k : ℕ) (hk : 1 ≤ k) :
    OeisA2426.a (p^k) ≡ OeisA2426.a p [MOD p^4] := by
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.ModEq.refl]
  | succ k h ih => exact (fourth_step hp hp3 k h).trans ih

end TrinomialLift

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1.H2 := fun _ hp h3 => TrinomialLift.fourth_all hp h3

