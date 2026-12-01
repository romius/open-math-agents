import OMAReductions.R_oeis_a275169_R1_H2_R1

/-! Small lattice vectors in a congruence class for the form z²+2y². -/

namespace CubeNorm

def BinaryNorm (m : ℕ) : Prop := ∃ y z : ℕ, m=2*y^2+z^2

private lemma square_of_difference (m : ℕ) (u v : Fin (m+1)) :
    ((u.val:ℤ)-(v.val:ℤ))^2 ≤ (m:ℤ)^2 := by
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (Int.natCast_nonneg m)]
  apply abs_le.mpr
  have := u.isLt
  have := v.isLt
  omega

theorem norm_of_prime_root {p : ℕ} (hp : p.Prime) (t : ZMod p) (ht : t^2=(-2:ZMod p)) :
    BinaryNorm p := by
  let m := p.sqrt
  let f : Fin (m+1) × Fin (m+1) → ZMod p := fun u => (u.1.val:ZMod p)-t*(u.2.val:ZMod p)
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m+1) × Fin (m+1)) := by
    simpa [m,ZMod.card] using Nat.lt_succ_sqrt p
  obtain ⟨u,v,huv,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let A : ℤ := (u.1.val:ℤ)-v.1.val
  let B : ℤ := (u.2.val:ℤ)-v.2.val
  let N := A.natAbs^2+2*B.natAbs^2
  have hN : (N:ℤ)=A^2+2*B^2 := by simp [N,sq_abs]
  have hpos : 0<N := by
    by_contra! h
    have hz : N=0 := by omega
    have hab : A=0 ∧ B=0 := by simpa [N] using hz
    dsimp [A,B] at hab
    apply huv
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hsq : m^2<p := (Nat.sqrt_le' p).lt_of_ne (by
    intro he
    exact hp.prime.not_isSquare ⟨m,by simpa [pow_two] using he.symm⟩)
  have hlim : N<3*p := by
    have ha := square_of_difference m u.1 v.1
    have hb := square_of_difference m u.2 v.2
    have hsq' : (m:ℤ)^2 < (p:ℤ) := by exact_mod_cast hsq
    change A^2 ≤ (m:ℤ)^2 at ha
    change B^2 ≤ (m:ℤ)^2 at hb
    exact_mod_cast (show (N:ℤ)<3*(p:ℤ) by linarith)
  have hAB : (A:ZMod p)=t*(B:ZMod p) := by
    dsimp [A,B]
    push_cast
    dsimp [f] at heq
    linear_combination heq
  have hdiv : p ∣ N := by
    apply (ZMod.natCast_eq_zero_iff N p).mp
    have hcast := congrArg (fun w : ℤ => (w:ZMod p)) hN
    push_cast at hcast
    calc
      _ = (A:ZMod p)^2+2*(B:ZMod p)^2 := hcast
      _ = (t^2+2)*(B:ZMod p)^2 := by rw [hAB]; ring
      _ = 0 := by rw [ht]; ring
  obtain ⟨k,hk⟩ := hdiv
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun he => hpos.ne' (by simpa [he] using hk))
  have hksmall : k<3 := Nat.lt_of_mul_lt_mul_left (by simpa [←hk,mul_comm p 3] using hlim : p*k < p*3)
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · simp only [mul_one] at hk
    exact ⟨B.natAbs,A.natAbs,by dsimp [N] at hk; omega⟩
  · change A.natAbs^2+2*B.natAbs^2=p*2 at hk
    have hd : 2 ∣ A.natAbs^2 := by omega
    obtain ⟨s,hs⟩ := Nat.prime_two.dvd_of_dvd_pow hd
    exact ⟨s,B.natAbs,by rw [hs] at hk; nlinarith⟩

theorem norm_of_good_prime {p : ℕ} (hp : p.Prime) (h : p=2 ∨ p%8=1 ∨ p%8=3) : BinaryNorm p := by
  rcases h with rfl|h
  · exact ⟨1,0,rfl⟩
  have h2 : p≠2 := by rintro rfl; norm_num at h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := (ZMod.exists_sq_eq_neg_two_iff h2).mpr h
  exact norm_of_prime_root hp t (by simpa only [pow_two] using ht.symm)

end CubeNorm

/-! Prime factor criterion for the norm from ℚ(√-2), over natural coordinates. -/

namespace CubeNorm
open Finset

def Admissible (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p%8=5 ∨ p%8=7) → Even (m.factorization p)

lemma binary_mul {a b : ℕ} (ha : BinaryNorm a) (hb : BinaryNorm b) : BinaryNorm (a*b) := by
  obtain ⟨y,z,rfl⟩ := ha
  obtain ⟨u,v,rfl⟩ := hb
  refine ⟨y*v+z*u,((z:ℤ)*v-2*y*u).natAbs,?_⟩
  zify
  simp only [sq_abs]
  ring

lemma binary_pow {a : ℕ} (ha : BinaryNorm a) (k : ℕ) : BinaryNorm (a^k) := by
  induction k with
  | zero => exact ⟨0,1,rfl⟩
  | succ k ih => rw [pow_succ]; exact binary_mul ih ha

lemma binary_prod (s : Finset ℕ) (g : ℕ → ℕ) (h : ∀ i ∈ s, BinaryNorm (g i)) :
    BinaryNorm (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,by simp⟩
  | insert p s hps ih =>
    rw [prod_insert hps]
    exact binary_mul (h _ (mem_insert_self ..)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem binary_of_admissible (m : ℕ) (hm : Admissible m) : BinaryNorm m := by
  by_cases hz : m=0
  · subst m; exact ⟨0,0,rfl⟩
  have prod := Nat.prod_primeFactors_pow_factorization hz
  have result : BinaryNorm (∏ p ∈ m.primeFactors, p^m.factorization p) := by
    apply binary_prod
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases hres : p=2 ∨ p%8=1 ∨ p%8=3
    · exact binary_pow (norm_of_good_prime hprime hres) _
    · have h2 : p≠2 := fun h => hres (Or.inl h)
      have hpar := (Nat.Prime.mod_two_eq_one_iff_ne_two hprime).mpr h2
      have hbad : p%8=5 ∨ p%8=7 := by omega
      obtain ⟨j,hj⟩ := hm p hprime hbad
      exact ⟨0,p^j,by rw [hj,pow_add]; simp [pow_two]⟩
  exact prod.symm ▸ result


end CubeNorm
    
theorem OMA.solution : OMA.R_oeis_a275169_R1_H2_R1.H1 := CubeNorm.binary_of_admissible
