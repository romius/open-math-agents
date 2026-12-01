import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2
import Mathlib

/-! Effective square-root transfer from quadratic witnesses to a counting bound. Credit: @romius -/

section

/- An effective squarefree count in the residue class 23 modulo 24. -/
open Finset Nat

namespace PartitionExplicit

def discriminants (t : ℕ) : Finset ℕ :=
  (range (24*t^2+1)).filter fun D => D%24=23 ∧ Squarefree D

private theorem residue_factors {m D : ℕ} (h : (m^2 * D)%24=23) :
    D%24=23 ∧ m%2=1 ∧ m%3≠0 := by
  have tab : ∀ a b : Fin 24, (a.val^2*b.val)%24=23 →
      b.val=23 ∧ a.val%2=1 ∧ a.val%3≠0 := by decide
  obtain ⟨hb,h2,h3⟩ := tab ⟨m%24,Nat.mod_lt _ (by decide)⟩ ⟨D%24,Nat.mod_lt _ (by decide)⟩
    (by simpa [Nat.mul_mod,Nat.pow_mod] using h)
  exact ⟨hb,by simpa [Nat.mod_mod_of_dvd _ (by decide : 2∣24)] using h2,
    by simpa [Nat.mod_mod_of_dvd _ (by decide : 3∣24)] using h3⟩

theorem odd_square_tail (J K : ℕ) :
    ((∑ i ∈ range K, J/(5+2*i)^2 : ℕ):ℝ) ≤ (J:ℝ)/8-J/(4*(K+2:ℝ)) := by
  induction K with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_add,Nat.cast_succ]
    have hd : ((J/(5+2*k)^2:ℕ):ℝ) ≤ (J:ℝ)/(5+2*(k:ℝ))^2 := by
      exact_mod_cast (Nat.cast_div_le (m:=J) (n:=(5+2*k)^2) (α:=ℝ))
    have ht : (J:ℝ)/(5+2*(k:ℝ))^2 ≤ J/(4*(k+2:ℝ))-J/(4*(k+1+2:ℝ)) := by
      field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) J]
    linarith

theorem many_squarefree_discriminants (t : ℕ) (ht : 128 ≤ t) :
    5*t^2 ≤ 6*(discriminants t).card := by
  classical
  let J := t^2
  let S := (range J).image (fun j => 24*j+23)
  let L := (range (5*t)).biUnion (fun i =>
    (range (J/(5+2*i)^2+1)).image (fun j : ℕ => (5+2*i)^2*(24*j+23)))
  have cover : S ⊆ discriminants t ∪ L := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have hj0 := mem_range.mp hj
    have hmax : 24*j+23 ≤ 24*t^2 := by change j<t^2 at hj0; omega
    obtain ⟨D,m,hD,hm,he,hsq⟩ := Nat.sq_mul_squarefree_of_pos (show 0<24*j+23 by omega)
    obtain ⟨hr,h2,h3⟩ := residue_factors (m:=m) (D:=D) (by rw [he]; omega)
    by_cases h1 : m=1
    · subst m
      have hD' : D=24*j+23 := by simpa using he
      subst D
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hr,hsq⟩)
    · have h5 : 5 ≤ m := by omega
      have hms : m^2 ≤ 24*t^2 := by
        calc m^2 = m^2 * 1 := by simp
             _ ≤ m^2 * D := Nat.mul_le_mul_left _ hD
             _ ≤ _ := he.le.trans hmax
      have hmt : m ≤ 5*t := by
        by_contra! h
        nlinarith [Nat.pow_le_pow_left (show 5 * t ≤ m by omega) 2, sq_pos_of_pos (show 0 < (t:ℤ) by exact_mod_cast (show 0 < t by omega))]
      have hrep : 5+2*((m-5)/2)=m := by omega
      have hDrep : 24*(D/24)+23=D := by omega
      have hbound : D/24 ≤ J/m^2 := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        change D/24*m^2 ≤ t^2
        have hprod : m^2*(24*(D/24)+23) ≤ 24*t^2 := by rw [hDrep]; exact he.le.trans hmax
        nlinarith only [hprod,Nat.zero_le (23*m^2)]
      apply mem_union_right _ (mem_biUnion.mpr ⟨(m-5)/2,mem_range.mpr (by omega),?_⟩)
      rw [hrep]
      exact mem_image.mpr ⟨D/24,mem_range.mpr (by omega),by rw [hDrep,he]⟩
  have hL : L.card ≤ (∑ i ∈ range (5*t), J/(5+2*i)^2)+5*t := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ i ∈ range (5*t), (J/(5+2*i)^2+1) :=
           sum_le_sum fun _ _ => card_image_le.trans (card_range _).le
         _ = _ := by simp [sum_add_distrib]
  have hS : S.card=J := by
    rw [show S = _ from rfl,Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega),card_range]
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [hS] at total
  have total' : (J:ℝ) ≤ (discriminants t).card+
      ((∑ i ∈ range (5*t), J/(5+2*i)^2:ℕ):ℝ)+5*t := by exact_mod_cast (by omega :
      J ≤ (discriminants t).card+(∑ i ∈ range (5*t), J/(5+2*i)^2)+5*t)
  have tail := odd_square_tail J (5*t)
  have hn : (0:ℝ) ≤ J/(4*((5*t:ℕ)+2:ℝ)) := by positivity
  have htr : (128:ℝ) ≤ t := by exact_mod_cast ht
  have eJ : (J:ℝ)=(t:ℝ)^2 := by simp [J]
  rw [eJ] at total' tail hn
  have hpoly := mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (show (0:ℝ) ≤ t-120 by linarith)
  exact_mod_cast (by nlinarith only [total',tail,hn,hpoly] : 5*(t:ℝ)^2 ≤ 6*(discriminants t).card)

end PartitionExplicit

end

section

/- Residue classes of reduced quadratic forms of discriminant minus 23 modulo 24. -/
open Finset Nat

namespace PartitionExplicit

def allowedCode (a r s : ℕ) : Prop :=
  ((r:ℤ)-a)%2 = 1 ∧ ((a:ℤ)*((s:ℤ)+a))%6 = (if ((r:ℤ)-a)%3=0 then 2 else 0)

instance (a r s : ℕ) : Decidable (allowedCode a r s) := by unfold allowedCode; infer_instance

def residuePairs (a : ℕ) : Finset (ℕ×ℕ) :=
  ((range 6) ×ˢ (range 6)).filter fun rs => allowedCode (a%6) rs.1 rs.2

theorem residue_gate (a b c : ℤ) (h : (4*a*c-b^2)%24=23) :
    allowedCode (a%6).toNat ((b+a)%6).toNat ((c-a)%6).toNat := by
  have table : ∀ i j k : Fin 24, (4*(i.val:ℤ)*k.val-(j.val:ℤ)^2)%24=23 →
      allowedCode (i.val%6) ((j.val+i.val)%6) ((k.val+24-i.val)%6) := by decide
  let f (z : ℤ) : Fin 24 := ⟨(z%24).toNat,by omega⟩
  have e (z : ℤ) : ((f z).val:ℤ)=z%24 := by dsimp [f]; omega
  have hs : (4*((f a).val:ℤ)*(f c).val-((f b).val:ℤ)^2)%24=23 := by
    simp only [e]
    simpa [pow_two,Int.sub_emod,Int.mul_emod] using h
  have v := table (f a) (f b) (f c) hs
  have e1 : (f a).val%6 = (a%6).toNat := by dsimp [f]; omega
  have e2 : ((f b).val+(f a).val)%6 = ((b+a)%6).toNat := by dsimp [f]; omega
  have e3 : ((f c).val+24-(f a).val)%6 = ((c-a)%6).toNat := by dsimp [f]; omega
  rwa [e1,e2,e3] at v

theorem residue_period (a : ℕ) : residuePairs (a+6) = residuePairs a := by
  simp [residuePairs]

theorem residue_max (a : ℕ) : (residuePairs a).card ≤ 12 := by
  have tab : ∀ r : Fin 6, (residuePairs r.val).card ≤ 12 := by decide
  simpa [residuePairs] using tab ⟨a%6,Nat.mod_lt _ (by decide)⟩

theorem residue_six (a : ℕ) :
    (∑ i ∈ range 6, (residuePairs (6*a+i+1)).card) = 36 := by
  have hp (i : ℕ) : residuePairs (6*a+i+1) = residuePairs (i+1) := by
    unfold residuePairs
    rw [show (6*a+i+1)%6=(i+1)%6 by omega]
  simp_rw [hp]
  decide

theorem residue_blocks (k : ℕ) :
    (∑ i ∈ range (6*k), (residuePairs (i+1)).card) = 36*k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,sum_range_add,ih,residue_six,Nat.mul_succ]

theorem residue_sum (t : ℕ) :
    (∑ a ∈ Icc 1 (3*t), (residuePairs a).card) ≤ 18*t+36 := by
  have he : (∑ a ∈ Icc 1 (3*t), (residuePairs a).card) =
      ∑ i ∈ range (3*t), (residuePairs (i+1)).card := by
    apply sum_nbij' (fun a => a-1) (fun i => i+1)
    · intro a ha; simp only [mem_Icc] at ha; simp; omega
    · intro i hi; simp only [mem_range] at hi; simp; omega
    · intro a ha; have := (mem_Icc.mp ha).1; omega
    · intro i _; omega
    · intro a ha; rw [show a-1+1=a by have := (mem_Icc.mp ha).1; omega]
  rw [he]
  calc _ ≤ ∑ i ∈ range (6*(3*t/6+1)), (residuePairs (i+1)).card :=
         sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
       _ = _ := residue_blocks _
       _ ≤ 18*t+36 := by omega

end PartitionExplicit

end

section

/- Effective count of the residue-class boxes for reduced quadratic forms. -/
open Finset Real

namespace PartitionExplicit

abbrev FormCode := (_a : ℕ) × ((ℕ×ℕ)×(ℕ×ℕ))

def rowCodes (t a : ℕ) : Finset ((ℕ×ℕ)×(ℕ×ℕ)) :=
  residuePairs a ×ˢ (range (a/3+1) ×ˢ range (t^2/a+1))

def formBoxes (t : ℕ) : Finset FormCode :=
  (Icc 1 (3*t)).sigma fun a => rowCodes t a

theorem harmonic_three_scale {t : ℕ} (ht : 128 ≤ t) :
    (harmonic (3*t) : ℝ) ≤ 6+(t:ℝ)/128 := by
  have ht0 : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have he : (384:ℝ) ≤ exp 6 := by
    calc _ ≤ (27/10:ℝ)^6 := by norm_num
         _ ≤ (exp 1)^6 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
         _ = _ := by rw [← exp_nat_mul]; norm_num
  have hlog : log 384 ≤ 6 := (log_le_iff_le_exp (by norm_num)).mpr he
  have es : log (3*(t:ℝ)) = log 384+log ((t:ℝ)/128) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have hH := harmonic_le_one_add_log (3*t)
  push_cast at hH
  rw [es] at hH
  linarith [log_le_sub_one_of_pos (show 0<(t:ℝ)/128 by positivity)]

private theorem row_majorant {t a : ℕ} (ha : a ∈ Icc 1 (3*t)) :
    ((rowCodes t a).card:ℝ) ≤ ((residuePairs a).card:ℝ)*((t:ℝ)^2/3+t+1) +
      (12*(t:ℝ)^2) * (a:ℝ)⁻¹ := by
  let W := ((residuePairs a).card:ℝ)
  have ha0 : (0:ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
  have hia : (a:ℝ) ≤ 3*t := by exact_mod_cast (mem_Icc.mp ha).2
  have hW : W ≤ 12 := by dsimp [W]; exact_mod_cast residue_max a
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  have hx : ((a/3:ℕ):ℝ) ≤ (a:ℝ)/3 := by exact_mod_cast (Nat.cast_div_le (m:=a) (n:=3) (α:=ℝ))
  have hy : ((t^2/a:ℕ):ℝ) ≤ (t:ℝ)^2/a := by exact_mod_cast (Nat.cast_div_le (m:=t^2) (n:=a) (α:=ℝ))
  simp only [rowCodes,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  calc _ ≤ W*(((a:ℝ)/3+1)*((t:ℝ)^2/a+1)) := by dsimp [W]; gcongr
       _ = W*((t:ℝ)^2/3+(a:ℝ)/3+1) + W*((t:ℝ)^2/a) := by field_simp [ha0.ne']; ring
       _ ≤ W*((t:ℝ)^2/3+t+1) + 12*((t:ℝ)^2/a) := by
             apply add_le_add
             · apply mul_le_mul_of_nonneg_left _ hW0
               linarith
             · apply mul_le_mul_of_nonneg_right hW
               positivity
       _ = _ := by dsimp [W]; ring

theorem formBoxes_bound (t : ℕ) (ht : 128 ≤ t) :
    (formBoxes t).card ≤ 7*t^3 := by
  let T := (t:ℝ)
  let W := fun a : ℕ => ((residuePairs a).card:ℝ)
  have ht' : 128 ≤ T := by dsimp [T]; exact_mod_cast ht
  have hsum : (∑ a ∈ Icc 1 (3*t), W a) ≤ 18*T+36 := by
    dsimp [W,T]
    exact_mod_cast residue_sum t
  have hH : (∑ a ∈ Icc 1 (3*t), (a:ℝ)⁻¹) ≤ 6+T/128 := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_three_scale ht
  have hB : ((formBoxes t).card:ℝ) ≤ (18*T+36)*(T^2/3+T+1)+12*T^2*(6+T/128) := by
    rw [formBoxes,card_sigma,Nat.cast_sum]
    calc _ ≤ ∑ a ∈ Icc 1 (3*t), (W a*(T^2/3+T+1)+(12*T^2)*(a:ℝ)⁻¹) :=
            sum_le_sum fun _ ha => row_majorant ha
         _ = (∑ a ∈ Icc 1 (3*t), W a)*(T^2/3+T+1)+12*T^2*(∑ a ∈ Icc 1 (3*t), (a:ℝ)⁻¹) := by
            rw [sum_add_distrib,sum_mul,mul_sum]
         _ ≤ _ := by dsimp [T] at *; gcongr
  have hFinal : (18*T+36)*(T^2/3+T+1)+12*T^2*(6+T/128) ≤ 7*T^3 := by
    set v := T-128 with hv
    have hv0 : 0 ≤ v := by linarith
    have he : T=128+v := by linarith
    rw [he]
    nlinarith only [hv0,sq_nonneg v,pow_nonneg hv0 3]
  have hh := hB.trans hFinal
  dsimp [T] at hh
  exact_mod_cast hh

end PartitionExplicit

end

section

/- Encoding reduced forms in the counted residue boxes and applying the finite first moment. -/
open Finset Nat

namespace PartitionExplicit

def decodeForm (z : FormCode) : ℤ×ℤ×ℤ :=
  (z.1, 6*(z.2.2.1:ℤ)+z.2.1.1-z.1, 6*(z.2.2.2:ℤ)+z.2.1.2+z.1)

def codeDiscriminant (z : FormCode) : ℕ :=
  (4*(decodeForm z).1*(decodeForm z).2.2-(decodeForm z).2.1^2).toNat

noncomputable def formNumber (D : ℕ) : ℕ :=
  {p : ℤ×ℤ×ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard

theorem form_has_code {D t : ℕ} (ht : 128 ≤ t) (hD : D ∈ discriminants t) {a b c : ℤ}
    (h : PartitionParity.IsReducedForm D a b c) :
    ∃ z ∈ formBoxes t, decodeForm z=(a,b,c) ∧ codeDiscriminant z=D := by
  obtain ⟨hbnd,hmod,_hsq⟩ := mem_filter.mp hD
  have hDle : D ≤ 24*t^2 := by have := mem_range.mp hbnd; omega
  have hD0 : 0 < D := by omega
  obtain ⟨he,hb,hac,_,_⟩ := h
  have ha0 : 0 < a := by
    by_contra! h
    obtain ⟨h1,h2⟩ := abs_le.mp hb
    have ha : a=0 := by omega
    have hb' : b=0 := by omega
    simp [ha,hb'] at he
    omega
  obtain ⟨hneg,hpos⟩ := abs_le.mp hb
  have hsq : b^2 ≤ a^2 := by nlinarith only [mul_nonneg (show 0≤a-b by omega) (show 0≤a+b by omega)]
  have hdle : (D:ℤ) ≤ 24*(t:ℤ)^2 := by exact_mod_cast hDle
  have htpos : (0:ℤ) < t := by exact_mod_cast (show 0<t by omega)
  have haa := mul_nonneg ha0.le (sub_nonneg.mpr hac)
  have hat : a ≤ 3*(t:ℤ) := by
    by_contra! hh
    nlinarith only [he,hsq,haa,hdle, sq_pos_of_pos htpos,
      mul_self_le_mul_self (show (0:ℤ)≤3*t by positivity) hh.le]
  let A := a.toNat
  let U := (b+a).toNat
  let V := (c-a).toNat
  have hA : (A:ℤ)=a := by dsimp [A]; omega
  have hU : (U:ℤ)=b+a := by dsimp [U]; omega
  have hV : (V:ℤ)=c-a := by dsimp [V]; omega
  have hAU : U ≤ 2*A := by omega
  have hAV : A*V ≤ 6*t^2 := by
    exact_mod_cast (by rw [hA,hV]; nlinarith only [he,hsq,haa,hdle,sq_nonneg a] :
      (A:ℤ)*(V:ℤ) ≤ 6*(t:ℤ)^2)
  have h0A : 0 < A := by omega
  have hv : V/6 ≤ t^2/A := by
    apply (Nat.le_div_iff_mul_le h0A).mpr
    nlinarith only [Nat.mul_le_mul_right A (Nat.div_mul_le_self V 6),hAV]
  have hr : allowedCode (A%6) (U%6) (V%6) := by
    have hd : (4*a*c-b^2)%24=23 := by
      have e : 4*a*c-b^2=(D:ℤ) := by linarith only [he]
      rw [e]
      exact_mod_cast hmod
    have gate := residue_gate a b c hd
    rwa [show (a%6).toNat=A%6 by omega,show ((b+a)%6).toNat=U%6 by omega,
      show ((c-a)%6).toNat=V%6 by omega] at gate
  let z : FormCode := ⟨A,(U%6,V%6),(U/6,V/6)⟩
  have hz : z ∈ formBoxes t := by
    apply mem_sigma.mpr
    dsimp only [z]
    refine ⟨mem_Icc.mpr ⟨h0A,by omega⟩,?_⟩
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      mem_range.mpr (Nat.mod_lt _ (by decide))⟩,hr⟩,?_⟩
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [z]; omega),mem_range.mpr (by dsimp [z]; omega)⟩
  have decode : decodeForm z=(a,b,c) := by
    simp only [decodeForm,z,Prod.mk.injEq]
    exact ⟨hA,by omega,by omega⟩
  refine ⟨z,hz,decode,?_⟩
  unfold codeDiscriminant
  rw [decode]
  change (4*a*c-b^2).toNat=D
  omega

theorem formNumber_total (t : ℕ) (ht : 128 ≤ t) :
    (∑ D ∈ discriminants t, formNumber D) ≤ 7*t^3 := by
  classical
  have cover (D : ℕ) (hD : D ∈ discriminants t) :
      {p : ℤ×ℤ×ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2} ⊆
        (((formBoxes t).filter (fun z => codeDiscriminant z=D)).image decodeForm : Set (ℤ×ℤ×ℤ)) := by
    rintro ⟨a,b,c⟩ h
    obtain ⟨z,hz,he,hd⟩ := form_has_code ht hD h
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hd⟩,he⟩
  calc _ ≤ ∑ D ∈ discriminants t, ((formBoxes t).filter (fun z => codeDiscriminant z=D)).card := by
           refine sum_le_sum fun D hD => ?_
           exact (Set.ncard_le_ncard (cover D hD) (Finset.finite_toSet _)).trans
             (by rw [Set.ncard_coe_finset]; exact card_image_le)
       _ = _ := sum_card_fiberwise_eq_card_filter _ _ _
       _ ≤ (formBoxes t).card := card_filter_le _ _
       _ ≤ _ := formBoxes_bound t ht

theorem good_discriminants (t : ℕ) (ht : 128 ≤ t) :
    ∃ G : Finset ℕ, 5*t^2 ≤ 12*G.card ∧
      ∀ D ∈ G, D ∈ discriminants t ∧ formNumber D ≤ 17*t := by
  classical
  let A := discriminants t
  let G := A.filter fun D => formNumber D ≤ 17*t
  have bad : (A \ G).card*(17*t) ≤ 7*t^3 := calc
    _ = ∑ _ ∈ A \ G, 17*t := by simp
    _ ≤ ∑ D ∈ A \ G, formNumber D := by
      apply sum_le_sum
      intro D hd
      obtain ⟨ha,hg⟩ := mem_sdiff.mp hd
      exact Nat.le_of_lt (lt_of_not_ge (fun hh => hg (mem_filter.mpr ⟨ha,hh⟩)))
    _ ≤ ∑ D ∈ A, formNumber D := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
    _ ≤ _ := formNumber_total _ ht
  have bad' : (A \ G).card*17 ≤ 7*t^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=t) _ (by omega)
    nlinarith only [bad]
  have size := many_squarefree_discriminants t ht
  have split : (A \ G).card+G.card=A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change 5*t^2 ≤ 6*A.card at size
  refine ⟨G,by omega,fun D hD => mem_filter.mp hD⟩

end PartitionExplicit

end

section

/- A uniform square-root bound from quadratic witnesses, with an explicit finite cutoff.
The index congruence and prime-valuation uniqueness arguments are from the project's
finite Zheng reduction, `reductions/PartitionParity.zheng.odd.R2.lean`. -/
open Finset Nat
open scoped BigOperators

namespace PartitionExplicit

def FormWitness (f : ℕ → Prop) : Prop :=
  ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 → ∃ m : ℕ,
    m.Coprime 6 ∧ m ≤ 12*formNumber D+2 ∧ f ((D*m^2+1)/24)

private lemma index_eq {m D : ℕ} (hm : m.Coprime 6) (hD : D % 24 = 23) :
    24 * ((D * m ^ 2 + 1) / 24) = D * m ^ 2 + 1 := by
  have tab : ∀ a : Fin 24, (a.val % 6).Coprime 6 → a.val ^ 2 % 24 = 1 := by decide
  have h6 : (m % 24 % 6).Coprime 6 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 24)]
    exact (ZMod.coprime_mod_iff_coprime _ _).mpr hm
  have h1 := tab ⟨m % 24, Nat.mod_lt _ (by decide)⟩ h6
  have h1' : m ^ 2 % 24 = 1 := by simpa [Nat.pow_mod] using h1
  apply Nat.mul_div_cancel'
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mul_mod, hD, h1']

/-- The parity of each prime valuation recovers the squarefree discriminant. -/
private lemma disc_unique {D E m k : ℕ} (hd : Squarefree D) (he : Squarefree E)
    (hm : m ≠ 0) (hk : k ≠ 0) (h : D * m ^ 2 = E * k ^ 2) : D = E := by
  apply Nat.factorization_inj hd.ne_zero he.ne_zero
  ext p
  have hf := congrArg (fun n : ℕ => n.factorization p) h
  simp only [Nat.factorization_mul hd.ne_zero (pow_ne_zero _ hm),
    Nat.factorization_mul he.ne_zero (pow_ne_zero _ hk), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
  have hd1 := (Nat.squarefree_iff_factorization_le_one hd.ne_zero).mp hd p
  have he1 := (Nat.squarefree_iff_factorization_le_one he.ne_zero).mp he p
  omega

theorem finite_witness_count {f : ℕ → Prop} (hw : FormWitness f) {t : ℕ} (ht : 128 ≤ t)
    {x : ℝ} (hx : ((205*t^2:ℕ):ℝ)^2 ≤ x) :
    5*t^2 ≤ 12*{n : ℕ | (n:ℝ) ≤ x ∧ f n}.ncard := by
  classical
  obtain ⟨G,hs,hG⟩ := good_discriminants _ ht
  have witnesses (D : ℕ) (h : D ∈ G) : ∃ m : ℕ, m ≠ 0 ∧ m ≤ 205*t ∧
      24*((D*m^2+1)/24)=D*m^2+1 ∧ f ((D*m^2+1)/24) := by
    obtain ⟨hdisc,hform⟩ := hG D h
    obtain ⟨_,hmod,hsq⟩ := mem_filter.mp hdisc
    obtain ⟨m,hcop,hle,hf⟩ := hw D (by omega) hsq hmod
    have hm : m ≠ 0 := by rintro rfl; norm_num at hcop
    exact ⟨m,hm,by omega,index_eq hcop hmod,hf⟩
  choose! m hm using witnesses
  let idx := fun D => (D*(m D)^2+1)/24
  let T := {n : ℕ | (n:ℝ) ≤ x ∧ f n}
  have hcard : G.card ≤ T.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn idx ?_ ?_ ?_
    · intro D hD
      obtain ⟨_,hmle,he,hf⟩ := hm D hD
      have hDb := mem_range.mp (mem_filter.mp (hG D hD).1).1
      have hDt : D ≤ 24*t^2 := by omega
      have prod := Nat.mul_le_mul hDt (Nat.pow_le_pow_left hmle 2)
      have hi : idx D ≤ (205*t^2)^2 := by dsimp [idx]; nlinarith only [he,prod]
      exact ⟨(by exact_mod_cast hi : (idx D:ℝ) ≤ ((205*t^2:ℕ):ℝ)^2).trans hx,hf⟩
    · intro D hD E hE he
      apply disc_unique (mem_filter.mp (hG D hD).1).2.2 (mem_filter.mp (hG E hE).1).2.2
        (hm D hD).1 (hm E hE).1
      have hd := (hm D hD).2.2.1
      have hh := (hm E hE).2.2.1
      change idx D=idx E at he
      change 24*idx D=_ at hd
      change 24*idx E=_ at hh
      omega
    · exact (Set.finite_le_nat ⌊x⌋₊).subset fun n (h : n ∈ T) => Nat.le_floor h.1
  exact hs.trans (Nat.mul_le_mul_left _ hcard)

theorem effective_sqrt_bound {f : ℕ → Prop} (hw : FormWitness f) {x : ℝ}
    (hx : 20000000000000 ≤ x) :
    Real.sqrt x ≤ 510 * ({n : ℕ | (n:ℝ) ≤ x ∧ f n}.ncard:ℝ) := by
  let y := Real.sqrt (Real.sqrt x/205)
  let t := ⌊y⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hroot := Real.sq_sqrt hx0
  have hpos := Real.sqrt_nonneg x
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy : y^2 = Real.sqrt x/205 := Real.sq_sqrt (by positivity)
  have hc : (205:ℝ)*128^2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0).mpr (by norm_num; linarith)
  have ht : 128 ≤ t := (Nat.le_floor_iff hy0).mpr (by
    norm_num
    nlinarith only [hc,hy0,hy, sq_nonneg (y-128)])
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have ht' : (128:ℝ) ≤ t := by exact_mod_cast ht
  have hty : (t:ℝ) ≤ y := Nat.floor_le hy0
  have hyT : y < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have hcap : ((205*t^2:ℕ):ℝ)^2 ≤ x := by
    push_cast
    have hle : 205*(t:ℝ)^2 ≤ Real.sqrt x := by
      nlinarith only [hy,sq_le_sq' (show -y ≤ (t:ℝ) by linarith) hty]
    nlinarith only [hroot,sq_le_sq' (show -Real.sqrt x ≤ 205*(t:ℝ)^2 by nlinarith [sq_nonneg (t:ℝ)]) hle]
  have hcount := finite_witness_count hw ht hcap
  have hcount' : 5*(t:ℝ)^2 ≤ 12*({n : ℕ | (n:ℝ) ≤ x ∧ f n}.ncard:ℝ) := by exact_mod_cast hcount
  have hu : y ≤ (129/128:ℝ)*t := by linarith
  have hu' := sq_le_sq' (show -((129/128:ℝ)*t) ≤ y by linarith) hu
  nlinarith only [hy,hu',hcount',sq_nonneg (t:ℝ)]

end PartitionExplicit

end

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2.H2 := by
  intro f hw x hx
  exact PartitionExplicit.effective_sqrt_bound (f:=f) hw hx
