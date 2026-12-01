import OMAReductions.R_oeis_a370394_R1_H3_R1_H1_R1

/-! For periods through 1000, the minimum of any positive cycle is at most 250000. Every candidate minimum has a descending iterate. -/

/-! Exact first return to even integers for the iteration in OEIS A370394. -/

namespace TernaryOrbit

open OMA.S_oeis_a370394

def mu (x : ℕ) := if x % 3 = 2 then 5 else 1

def h (x : ℕ) := if x % 3 = 2 then 5*(x/3)+3 else x/3

def weight : ℕ → ℕ → ℕ
  | 0,_ => 1
  | d+1,x => mu x * weight d (h x)

def Reaches (x y : ℕ) : Prop := ∃ k : ℕ, f^[k] x = y

lemma reaches_trans {a b c : ℕ} (u : Reaches a b) (v : Reaches b c) : Reaches a c := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact ⟨j+i, by rw [Function.iterate_add_apply, hi, hj]⟩

lemma even_return (x : ℕ) : ∃ t : ℕ, 1 ≤ t ∧ f^[t] (2*x) = 2*h x := by
  by_cases hx : x%3=2
  · refine ⟨2, by decide, ?_⟩
    change f (f (2*x)) = _
    simp only [f,h,if_pos hx]
    split_ifs <;> omega
  · refine ⟨1,by decide,?_⟩
    change f (2*x)=_
    simp only [f,h,if_neg hx]
    split_ifs <;> omega

lemma even_iter (d x : ℕ) : Reaches (2*x) (2*h^[d] x) := by
  induction d generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ d ih =>
    obtain ⟨t,_,ht⟩ := even_return x
    rw [Function.iterate_succ_apply]
    exact reaches_trans ⟨t,ht⟩ (ih (h x))

lemma start_odd (n : ℕ) (hn : n%2=1) : Reaches n (2*((5*n+1)/2)) := by
  refine ⟨1,?_⟩
  change f n=_
  rw [f,if_pos hn]; omega

lemma mu_translate (q x : ℕ) : mu (3*q+x) = mu x := by
  simp [mu, Nat.add_mod]

lemma h_translate (q x : ℕ) : h (3*q+x) = mu x*q+h x := by
  have hm : (3*q+x)%3=x%3 := by omega
  have hd : (3*q+x)/3=q+x/3 := by omega
  simp only [h,mu,hm,hd]
  split_ifs <;> omega

lemma mu_unit (x : ℕ) : ¬ 3 ∣ mu x := by
  unfold mu
  split_ifs <;> decide

lemma one_bound (x : ℕ) : 3*h x ≤ mu x*x := by
  simp only [h,mu]
  split_ifs <;> omega

lemma multiplier_bound (d x : ℕ) : 3^d * h^[d] x ≤ weight d x * x := by
  induction d generalizing x with
  | zero => simp [weight]
  | succ d ih =>
    rw [pow_succ' 3 d, Function.iterate_succ_apply, weight]
    calc
      _ = 3*(3^d*h^[d] (h x)) := by ring
      _ ≤ 3*(weight d (h x)*h x) := Nat.mul_le_mul_left _ (ih _)
      _ = weight d (h x)*(3*h x) := by ring
      _ ≤ weight d (h x)*(mu x*x) := Nat.mul_le_mul_left _ (one_bound x)
      _ = _ := by ring

lemma translate (d x q : ℕ) :
    weight d (3^d*q+x) = weight d x ∧
    h^[d] (3^d*q+x) = weight d x*q+h^[d] x := by
  induction d generalizing x q with
  | zero => simp [weight]
  | succ d ih =>
    simp only [pow_succ' 3 d, Nat.mul_assoc, weight, Function.iterate_succ_apply,
      mu_translate, h_translate]
    rw [show mu x*(3^d*q) = 3^d*(mu x*q) by ring]
    have hi := ih (h x) (mu x*q)
    rw [hi.1,hi.2]
    constructor <;> ring

end TernaryOrbit

/-! A bound on the minimum of any positive cycle in the exact even-return map. -/

namespace TernaryOrbit
open Function

lemma mu_pos (x : ℕ) : 1 ≤ mu x := by unfold mu; split_ifs <;> decide

lemma one_lower (x : ℕ) : mu x*x ≤ 3*h x+1 := by
  simp only [mu,h]
  split_ifs <;> omega

lemma weight_last (d x : ℕ) : weight (d+1) x = weight d x * mu (h^[d] x) := by
  induction d generalizing x with
  | zero => simp [weight]
  | succ d ih =>
    calc
      _ = mu x * weight (d+1) (h x) := rfl
      _ = _ := by rw [ih]; simp only [weight,Function.iterate_succ_apply]; ring

lemma weight_five (d x : ℕ) : ∃ j : ℕ, weight d x = 5^j := by
  induction d generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ d ih =>
    obtain ⟨j,hj⟩ := ih (h x)
    rw [weight,hj,mu]
    split_ifs
    · exact ⟨j+1,(pow_succ' ..).symm⟩
    · exact ⟨j,one_mul _⟩

lemma rounding_bound (d x : ℕ) (hx : 0<x) (hmin : ∀ i : ℕ, x ≤ h^[i] x) :
    weight d x*x ≤ 3^d*h^[d] x+d*weight d x := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    let w := weight d x
    let y := h^[d] x
    have hg : 3^d ≤ w := Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ (hmin d)).trans (multiplier_bound d x)) hx
    have hwu : w ≤ w*mu y := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left w (mu_pos y)
    rw [weight_last, Function.iterate_succ_apply']
    change (w*mu y)*x ≤ 3^(d+1)*h y+(d+1)*(w*mu y)
    calc
      _ = mu y*(w*x) := by ring
      _ ≤ mu y*(3^d*y+d*w) := Nat.mul_le_mul_left _ ih
      _ = 3^d*(mu y*y)+d*(w*mu y) := by ring
      _ ≤ 3^d*(3*h y+1)+d*(w*mu y) := Nat.add_le_add_right (Nat.mul_le_mul_left _ (one_lower y)) _
      _ = 3^(d+1)*h y + d*(w*mu y)+3^d := by ring
      _ ≤ 3^(d+1)*h y + d*(w*mu y)+(w*mu y) := Nat.add_le_add_left (hg.trans hwu) _
      _ = _ := by ring

lemma cycle_minimum {x d : ℕ} (hx : 0<x) (hd : 0<d) (hp : h^[d] x=x) :
    ∃ m : ℕ, 0 < m ∧ (∀ j : ℕ, m ≤ h^[j] m) ∧ h^[d] m=m := by
  let s := Set.range (fun j : ℕ => h^[j] x)
  let m := sInf s
  have hm : m∈s := Nat.sInf_mem (show s.Nonempty from ⟨x,0,rfl⟩)
  obtain ⟨i,hi⟩ := hm
  change h^[i] x=m at hi
  have hp' : IsPeriodicPt h d x := hp
  have hpos : 0 < m := by
    by_contra! hz
    have he : h^[i] x=0 := hi.trans (by omega)
    have hle : i ≤ i*d := by simpa using Nat.mul_le_mul_left i hd
    have hh := (hp'.const_mul i).eq
    rw [← Nat.sub_add_cancel hle,Function.iterate_add_apply,he,
      Function.iterate_fixed (by decide : h 0=0)] at hh
    omega
  refine ⟨m,hpos,?_,?_⟩
  · intro j
    apply Nat.sInf_le
    exact ⟨j+i,by change h^[j+i] x=h^[j] m; rw [Function.iterate_add_apply,hi]⟩
  · rw [← hi,← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,hp]

def periodTest (B d : ℕ) : Bool :=
  decide (d≤B ∧ (B+1)*3^d < (B+1-d)*5^(Nat.log 5 (3^d)+1))

lemma minimum_le_of_test {m d B : ℕ} (hm : 0 < m) (hd : 0<d) (hmin : ∀ j, m≤h^[j] m)
    (hp : h^[d] m=m) (hcheck : periodTest B d = true) : m≤B := by
  let w := weight d m
  have h0 := multiplier_bound d m
  rw [hp] at h0
  have hg0 : 3^d ≤ w := Nat.le_of_mul_le_mul_right h0 hm
  obtain ⟨j,hj⟩ := weight_five d m
  have hg : 3^d<w := by
    apply lt_of_le_of_ne hg0
    intro he
    have h3 : 3 ∣ 5^j := (he.trans hj) ▸ dvd_pow_self 3 hd.ne'
    exact (by decide : ¬ 3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow h3)
  have he : Nat.log 5 (3^d)<j := (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr (by simpa only [w,hj] using hg)
  have hw : 5^(Nat.log 5 (3^d)+1) ≤ w := by
    dsimp [w]; rw [hj]; exact Nat.pow_le_pow_right (by decide) he
  have hnum := of_decide_eq_true hcheck
  have hnum' := hnum.2.trans_le (Nat.mul_le_mul_left (B+1-d) hw)
  have hdle := hnum.1
  have hsub : (B+1-d)*w + d*w=(B+1)*w := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have hwsub : (B+1)*(w-3^d)+(B+1)*3^d=(B+1)*w := by rw [← Nat.mul_add,Nat.sub_add_cancel hg0]
  have hstrict : d*w < (B+1)*(w-3^d) := by omega
  have hr := rounding_bound d m hm hmin
  rw [hp] at hr
  have horb : m*(w-3^d) ≤ d*w := by
    have htotal : m*(w-3^d)+m*3^d=m*w := by rw [← Nat.mul_add,Nat.sub_add_cancel hg0]
    change w*m ≤ 3^d*m+d*w at hr
    rw [Nat.mul_comm w m,Nat.mul_comm (3^d) m] at hr
    omega
  by_contra! hb
  exact (not_lt_of_ge ((Nat.mul_le_mul_right (w-3^d) hb).trans horb)) hstrict

end TernaryOrbit

/-! Boolean certificates for period bounds and for descent of every small minimum. -/

namespace TernaryOrbit
open Function

def traceDrop : ℕ → ℕ → ℕ → Bool
  | 0,m,x => decide (x < m)
  | d+1,m,x => if x < m then true else traceDrop d m (h x)

lemma trace_sound (d m x : ℕ) (u : traceDrop d m x=true) : ∃ k : ℕ, h^[k] x < m := by
  induction d generalizing x with
  | zero => exact ⟨0,of_decide_eq_true u⟩
  | succ d ih =>
    rw [traceDrop] at u
    split_ifs at u with hx
    · exact ⟨0,hx⟩
    · obtain ⟨k,hk⟩ := ih _ u
      exact ⟨k+1,by simpa only [Function.iterate_succ_apply] using hk⟩

def lowTest : ℕ → ℕ → Bool
  | 0,a => traceDrop 64 (a+1) (a+1)
  | d+1,a => lowTest d a && lowTest d (a+2^d)

lemma low_sound (d a : ℕ) (u : lowTest d a=true) (m : ℕ) (ha : a < m) (hm : m≤a+2^d) :
    ∃ k : ℕ, h^[k] m < m := by
  induction d generalizing a with
  | zero =>
    have he : m=a+1 := by rw [pow_zero] at hm; omega
    subst m
    exact trace_sound _ _ _ u
  | succ d ih =>
    simp only [lowTest,Bool.and_eq_true] at u
    by_cases hw : m≤a+2^d
    · exact ih a u.1 ha hw
    · apply ih (a+2^d) u.2 (by omega)
      rw [pow_succ] at hm
      omega

def trial (B d e : ℕ) := decide
  (0 < e ∧ 5^(e-1) ≤ 3^d ∧ d ≤ B ∧ (B+1)*3^d < (B+1-d)*5^e)

lemma trial_sound (B d e : ℕ) (hh : trial B d e = true) : periodTest B d = true := by
  have he := of_decide_eq_true hh
  have hlog := (Nat.le_log_iff_pow_le (by decide : 1<5) (by positivity : 3^d≠0)).mpr he.2.1
  apply decide_eq_true
  refine ⟨he.2.2.1,he.2.2.2.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_))⟩
  omega

def window (B : ℕ) : ℕ → List ℕ → Bool
  | _,[] => true
  | start,e::es => trial B start e && window B (start+1) es

lemma window_sound (B start : ℕ) (es : List ℕ) (hh : window B start es=true)
    (d : ℕ) (hl : start≤d) (hu : d<start+es.length) : periodTest B d=true := by
  induction es generalizing start with
  | nil => simp at hu; omega
  | cons e es ih =>
    simp only [window,Bool.and_eq_true] at hh
    by_cases he : d=start
    · subst d; exact trial_sound _ _ _ hh.1
    · apply ih (start+1) hh.2 (by omega)
      simp only [List.length_cons] at hu
      omega

theorem no_short_cycle (B D : ℕ) (small : ∀ m : ℕ, 0 < m → m ≤ B → ∃ k : ℕ, h^[k] m < m)
    (periods : ∀ d : ℕ, 0 < d → d ≤ D → periodTest B d=true)
    (x d : ℕ) (hx : 0 < x) (hd : 0 < d) (hu : d≤D) : h^[d] x≠x := by
  intro hp
  obtain ⟨m,hm,hmin,hcycle⟩ := cycle_minimum hx hd hp
  have hb := minimum_le_of_test hm hd hmin hcycle (periods d hd hu)
  obtain ⟨k,hk⟩ := small m hm hb
  exact (hmin k).not_gt hk

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

def exponents00 : List ℕ := [1,2,3,3,4,5,5,6,7,7,8,9,9,10,11,11,12,13,13,14,15,16,16,17,18,18,19,20,20,21,22,22,23,24,24,25,26,26,27,28,28,29,30,31,31,32,33,33,34,35,35,36,37,37,38,39,39,40,41,41,42,43,44,44,45,46,46,47,48,48,49,50,50,51,52,52,53,54,54,55,56,56,57,58,59,59,60,61,61,62,63,63,64,65,65,66,67,67,68,69]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow00 : window 250000 1 exponents00 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod00 (d : ℕ) (hl : 1 ≤ d) (hu : d < 101) : periodTest 250000 d=true := by
  apply window_sound 250000 1 exponents00 certifiedWindow00 d hl
  simpa only [show exponents00.length=100 by decide] using hu

def exponents01 : List ℕ := [69,70,71,71,72,73,74,74,75,76,76,77,78,78,79,80,80,81,82,82,83,84,84,85,86,87,87,88,89,89,90,91,91,92,93,93,94,95,95,96,97,97,98,99,99,100,101,102,102,103,104,104,105,106,106,107,108,108,109,110,110,111,112,112,113,114,114,115,116,117,117,118,119,119,120,121,121,122,123,123,124,125,125,126,127,127,128,129,130,130,131,132,132,133,134,134,135,136,136,137]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow01 : window 250000 101 exponents01 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod01 (d : ℕ) (hl : 101 ≤ d) (hu : d < 201) : periodTest 250000 d=true := by
  apply window_sound 250000 101 exponents01 certifiedWindow01 d hl
  simpa only [show exponents01.length=100 by decide] using hu

def exponents02 : List ℕ := [138,138,139,140,140,141,142,142,143,144,145,145,146,147,147,148,149,149,150,151,151,152,153,153,154,155,155,156,157,157,158,159,160,160,161,162,162,163,164,164,165,166,166,167,168,168,169,170,170,171,172,173,173,174,175,175,176,177,177,178,179,179,180,181,181,182,183,183,184,185,185,186,187,188,188,189,190,190,191,192,192,193,194,194,195,196,196,197,198,198,199,200,201,201,202,203,203,204,205,205]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow02 : window 250000 201 exponents02 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod02 (d : ℕ) (hl : 201 ≤ d) (hu : d < 301) : periodTest 250000 d=true := by
  apply window_sound 250000 201 exponents02 certifiedWindow02 d hl
  simpa only [show exponents02.length=100 by decide] using hu

def exponents03 : List ℕ := [206,207,207,208,209,209,210,211,211,212,213,213,214,215,216,216,217,218,218,219,220,220,221,222,222,223,224,224,225,226,226,227,228,228,229,230,231,231,232,233,233,234,235,235,236,237,237,238,239,239,240,241,241,242,243,244,244,245,246,246,247,248,248,249,250,250,251,252,252,253,254,254,255,256,256,257,258,259,259,260,261,261,262,263,263,264,265,265,266,267,267,268,269,269,270,271,271,272,273,274]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow03 : window 250000 301 exponents03 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod03 (d : ℕ) (hl : 301 ≤ d) (hu : d < 401) : periodTest 250000 d=true := by
  apply window_sound 250000 301 exponents03 certifiedWindow03 d hl
  simpa only [show exponents03.length=100 by decide] using hu

def exponents04 : List ℕ := [274,275,276,276,277,278,278,279,280,280,281,282,282,283,284,284,285,286,287,287,288,289,289,290,291,291,292,293,293,294,295,295,296,297,297,298,299,299,300,301,302,302,303,304,304,305,306,306,307,308,308,309,310,310,311,312,312,313,314,314,315,316,317,317,318,319,319,320,321,321,322,323,323,324,325,325,326,327,327,328,329,330,330,331,332,332,333,334,334,335,336,336,337,338,338,339,340,340,341,342]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow04 : window 250000 401 exponents04 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod04 (d : ℕ) (hl : 401 ≤ d) (hu : d < 501) : periodTest 250000 d=true := by
  apply window_sound 250000 401 exponents04 certifiedWindow04 d hl
  simpa only [show exponents04.length=100 by decide] using hu

def exponents05 : List ℕ := [342,343,344,345,345,346,347,347,348,349,349,350,351,351,352,353,353,354,355,355,356,357,358,358,359,360,360,361,362,362,363,364,364,365,366,366,367,368,368,369,370,370,371,372,373,373,374,375,375,376,377,377,378,379,379,380,381,381,382,383,383,384,385,385,386,387,388,388,389,390,390,391,392,392,393,394,394,395,396,396,397,398,398,399,400,401,401,402,403,403,404,405,405,406,407,407,408,409,409,410]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow05 : window 250000 501 exponents05 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod05 (d : ℕ) (hl : 501 ≤ d) (hu : d < 601) : periodTest 250000 d=true := by
  apply window_sound 250000 501 exponents05 certifiedWindow05 d hl
  simpa only [show exponents05.length=100 by decide] using hu

def exponents06 : List ℕ := [411,411,412,413,413,414,415,416,416,417,418,418,419,420,420,421,422,422,423,424,424,425,426,426,427,428,428,429,430,431,431,432,433,433,434,435,435,436,437,437,438,439,439,440,441,441,442,443,444,444,445,446,446,447,448,448,449,450,450,451,452,452,453,454,454,455,456,456,457,458,459,459,460,461,461,462,463,463,464,465,465,466,467,467,468,469,469,470,471,471,472,473,474,474,475,476,476,477,478,478]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow06 : window 250000 601 exponents06 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod06 (d : ℕ) (hl : 601 ≤ d) (hu : d < 701) : periodTest 250000 d=true := by
  apply window_sound 250000 601 exponents06 certifiedWindow06 d hl
  simpa only [show exponents06.length=100 by decide] using hu

def exponents07 : List ℕ := [479,480,480,481,482,482,483,484,484,485,486,487,487,488,489,489,490,491,491,492,493,493,494,495,495,496,497,497,498,499,499,500,501,502,502,503,504,504,505,506,506,507,508,508,509,510,510,511,512,512,513,514,515,515,516,517,517,518,519,519,520,521,521,522,523,523,524,525,525,526,527,527,528,529,530,530,531,532,532,533,534,534,535,536,536,537,538,538,539,540,540,541,542,542,543,544,545,545,546,547]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow07 : window 250000 701 exponents07 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod07 (d : ℕ) (hl : 701 ≤ d) (hu : d < 801) : periodTest 250000 d=true := by
  apply window_sound 250000 701 exponents07 certifiedWindow07 d hl
  simpa only [show exponents07.length=100 by decide] using hu

def exponents08 : List ℕ := [547,548,549,549,550,551,551,552,553,553,554,555,555,556,557,558,558,559,560,560,561,562,562,563,564,564,565,566,566,567,568,568,569,570,570,571,572,573,573,574,575,575,576,577,577,578,579,579,580,581,581,582,583,583,584,585,585,586,587,588,588,589,590,590,591,592,592,593,594,594,595,596,596,597,598,598,599,600,601,601,602,603,603,604,605,605,606,607,607,608,609,609,610,611,611,612,613,613,614,615]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow08 : window 250000 801 exponents08 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod08 (d : ℕ) (hl : 801 ≤ d) (hu : d < 901) : periodTest 250000 d=true := by
  apply window_sound 250000 801 exponents08 certifiedWindow08 d hl
  simpa only [show exponents08.length=100 by decide] using hu

def exponents09 : List ℕ := [616,616,617,618,618,619,620,620,621,622,622,623,624,624,625,626,626,627,628,628,629,630,631,631,632,633,633,634,635,635,636,637,637,638,639,639,640,641,641,642,643,644,644,645,646,646,647,648,648,649,650,650,651,652,652,653,654,654,655,656,656,657,658,659,659,660,661,661,662,663,663,664,665,665,666,667,667,668,669,669,670,671,672,672,673,674,674,675,676,676,677,678,678,679,680,680,681,682,682,683]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedWindow09 : window 250000 901 exponents09 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certifiedPeriod09 (d : ℕ) (hl : 901 ≤ d) (hu : d < 1001) : periodTest 250000 d=true := by
  apply window_sound 250000 901 exponents09 certifiedWindow09 d hl
  simpa only [show exponents09.length=100 by decide] using hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem periods1000 (d : ℕ) (hd : 0 < d) (hu : d≤1000) : periodTest 250000 d=true := by
  by_cases h0 : d<101
  · exact certifiedPeriod00 d (by omega) h0
  by_cases h1 : d<201
  · exact certifiedPeriod01 d (by omega) h1
  by_cases h2 : d<301
  · exact certifiedPeriod02 d (by omega) h2
  by_cases h3 : d<401
  · exact certifiedPeriod03 d (by omega) h3
  by_cases h4 : d<501
  · exact certifiedPeriod04 d (by omega) h4
  by_cases h5 : d<601
  · exact certifiedPeriod05 d (by omega) h5
  by_cases h6 : d<701
  · exact certifiedPeriod06 d (by omega) h6
  by_cases h7 : d<801
  · exact certifiedPeriod07 d (by omega) h7
  by_cases h8 : d<901
  · exact certifiedPeriod08 d (by omega) h8
  exact certifiedPeriod09 d (by omega) (by omega)

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_0 : lowTest 12 0=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_1 : lowTest 12 4096=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_2 : lowTest 12 8192=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_3 : lowTest 12 12288=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_4 : lowTest 12 16384=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_5 : lowTest 12 20480=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_6 : lowTest 12 24576=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_7 : lowTest 12 28672=true := by decide +kernel

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_8 : lowTest 12 32768=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_9 : lowTest 12 36864=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_10 : lowTest 12 40960=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_11 : lowTest 12 45056=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_12 : lowTest 12 49152=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_13 : lowTest 12 53248=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_14 : lowTest 12 57344=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_15 : lowTest 12 61440=true := by decide +kernel

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_16 : lowTest 12 65536=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_17 : lowTest 12 69632=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_18 : lowTest 12 73728=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_19 : lowTest 12 77824=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_20 : lowTest 12 81920=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_21 : lowTest 12 86016=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_22 : lowTest 12 90112=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_23 : lowTest 12 94208=true := by decide +kernel

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_24 : lowTest 12 98304=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_25 : lowTest 12 102400=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_26 : lowTest 12 106496=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_27 : lowTest 12 110592=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_28 : lowTest 12 114688=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_29 : lowTest 12 118784=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_30 : lowTest 12 122880=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_31 : lowTest 12 126976=true := by decide +kernel

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_32 : lowTest 12 131072=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_33 : lowTest 12 135168=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_34 : lowTest 12 139264=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_35 : lowTest 12 143360=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_36 : lowTest 12 147456=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_37 : lowTest 12 151552=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_38 : lowTest 12 155648=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_39 : lowTest 12 159744=true := by decide +kernel

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_40 : lowTest 12 163840=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_41 : lowTest 12 167936=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_42 : lowTest 12 172032=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_43 : lowTest 12 176128=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_44 : lowTest 12 180224=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_45 : lowTest 12 184320=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_46 : lowTest 12 188416=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_47 : lowTest 12 192512=true := by decide +kernel

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_48 : lowTest 12 196608=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_49 : lowTest 12 200704=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_50 : lowTest 12 204800=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_51 : lowTest 12 208896=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_52 : lowTest 12 212992=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_53 : lowTest 12 217088=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_54 : lowTest 12 221184=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_55 : lowTest 12 225280=true := by decide +kernel

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_56 : lowTest 12 229376=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_57 : lowTest 12 233472=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_58 : lowTest 12 237568=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_59 : lowTest 12 241664=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_60 : lowTest 12 245760=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_61 : lowTest 12 249856=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_62 : lowTest 12 253952=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_12_63 : lowTest 12 258048=true := by decide +kernel

end TernaryOrbit

/-! Kernel certificates for the possible minima of short cycles. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_0 : lowTest 13 0=true := by
  change (lowTest 12 0 && lowTest 12 4096) = true
  rw [low_12_0,low_12_1]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_1 : lowTest 13 8192=true := by
  change (lowTest 12 8192 && lowTest 12 12288) = true
  rw [low_12_2,low_12_3]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_2 : lowTest 13 16384=true := by
  change (lowTest 12 16384 && lowTest 12 20480) = true
  rw [low_12_4,low_12_5]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_3 : lowTest 13 24576=true := by
  change (lowTest 12 24576 && lowTest 12 28672) = true
  rw [low_12_6,low_12_7]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_4 : lowTest 13 32768=true := by
  change (lowTest 12 32768 && lowTest 12 36864) = true
  rw [low_12_8,low_12_9]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_5 : lowTest 13 40960=true := by
  change (lowTest 12 40960 && lowTest 12 45056) = true
  rw [low_12_10,low_12_11]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_6 : lowTest 13 49152=true := by
  change (lowTest 12 49152 && lowTest 12 53248) = true
  rw [low_12_12,low_12_13]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_7 : lowTest 13 57344=true := by
  change (lowTest 12 57344 && lowTest 12 61440) = true
  rw [low_12_14,low_12_15]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_8 : lowTest 13 65536=true := by
  change (lowTest 12 65536 && lowTest 12 69632) = true
  rw [low_12_16,low_12_17]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_9 : lowTest 13 73728=true := by
  change (lowTest 12 73728 && lowTest 12 77824) = true
  rw [low_12_18,low_12_19]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_10 : lowTest 13 81920=true := by
  change (lowTest 12 81920 && lowTest 12 86016) = true
  rw [low_12_20,low_12_21]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_11 : lowTest 13 90112=true := by
  change (lowTest 12 90112 && lowTest 12 94208) = true
  rw [low_12_22,low_12_23]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_12 : lowTest 13 98304=true := by
  change (lowTest 12 98304 && lowTest 12 102400) = true
  rw [low_12_24,low_12_25]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_13 : lowTest 13 106496=true := by
  change (lowTest 12 106496 && lowTest 12 110592) = true
  rw [low_12_26,low_12_27]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_14 : lowTest 13 114688=true := by
  change (lowTest 12 114688 && lowTest 12 118784) = true
  rw [low_12_28,low_12_29]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_15 : lowTest 13 122880=true := by
  change (lowTest 12 122880 && lowTest 12 126976) = true
  rw [low_12_30,low_12_31]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_16 : lowTest 13 131072=true := by
  change (lowTest 12 131072 && lowTest 12 135168) = true
  rw [low_12_32,low_12_33]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_17 : lowTest 13 139264=true := by
  change (lowTest 12 139264 && lowTest 12 143360) = true
  rw [low_12_34,low_12_35]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_18 : lowTest 13 147456=true := by
  change (lowTest 12 147456 && lowTest 12 151552) = true
  rw [low_12_36,low_12_37]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_19 : lowTest 13 155648=true := by
  change (lowTest 12 155648 && lowTest 12 159744) = true
  rw [low_12_38,low_12_39]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_20 : lowTest 13 163840=true := by
  change (lowTest 12 163840 && lowTest 12 167936) = true
  rw [low_12_40,low_12_41]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_21 : lowTest 13 172032=true := by
  change (lowTest 12 172032 && lowTest 12 176128) = true
  rw [low_12_42,low_12_43]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_22 : lowTest 13 180224=true := by
  change (lowTest 12 180224 && lowTest 12 184320) = true
  rw [low_12_44,low_12_45]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_23 : lowTest 13 188416=true := by
  change (lowTest 12 188416 && lowTest 12 192512) = true
  rw [low_12_46,low_12_47]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_24 : lowTest 13 196608=true := by
  change (lowTest 12 196608 && lowTest 12 200704) = true
  rw [low_12_48,low_12_49]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_25 : lowTest 13 204800=true := by
  change (lowTest 12 204800 && lowTest 12 208896) = true
  rw [low_12_50,low_12_51]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_26 : lowTest 13 212992=true := by
  change (lowTest 12 212992 && lowTest 12 217088) = true
  rw [low_12_52,low_12_53]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_27 : lowTest 13 221184=true := by
  change (lowTest 12 221184 && lowTest 12 225280) = true
  rw [low_12_54,low_12_55]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_28 : lowTest 13 229376=true := by
  change (lowTest 12 229376 && lowTest 12 233472) = true
  rw [low_12_56,low_12_57]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_29 : lowTest 13 237568=true := by
  change (lowTest 12 237568 && lowTest 12 241664) = true
  rw [low_12_58,low_12_59]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_30 : lowTest 13 245760=true := by
  change (lowTest 12 245760 && lowTest 12 249856) = true
  rw [low_12_60,low_12_61]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_13_31 : lowTest 13 253952=true := by
  change (lowTest 12 253952 && lowTest 12 258048) = true
  rw [low_12_62,low_12_63]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_0 : lowTest 14 0=true := by
  change (lowTest 13 0 && lowTest 13 8192) = true
  rw [low_13_0,low_13_1]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_1 : lowTest 14 16384=true := by
  change (lowTest 13 16384 && lowTest 13 24576) = true
  rw [low_13_2,low_13_3]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_2 : lowTest 14 32768=true := by
  change (lowTest 13 32768 && lowTest 13 40960) = true
  rw [low_13_4,low_13_5]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_3 : lowTest 14 49152=true := by
  change (lowTest 13 49152 && lowTest 13 57344) = true
  rw [low_13_6,low_13_7]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_4 : lowTest 14 65536=true := by
  change (lowTest 13 65536 && lowTest 13 73728) = true
  rw [low_13_8,low_13_9]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_5 : lowTest 14 81920=true := by
  change (lowTest 13 81920 && lowTest 13 90112) = true
  rw [low_13_10,low_13_11]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_6 : lowTest 14 98304=true := by
  change (lowTest 13 98304 && lowTest 13 106496) = true
  rw [low_13_12,low_13_13]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_7 : lowTest 14 114688=true := by
  change (lowTest 13 114688 && lowTest 13 122880) = true
  rw [low_13_14,low_13_15]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_8 : lowTest 14 131072=true := by
  change (lowTest 13 131072 && lowTest 13 139264) = true
  rw [low_13_16,low_13_17]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_9 : lowTest 14 147456=true := by
  change (lowTest 13 147456 && lowTest 13 155648) = true
  rw [low_13_18,low_13_19]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_10 : lowTest 14 163840=true := by
  change (lowTest 13 163840 && lowTest 13 172032) = true
  rw [low_13_20,low_13_21]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_11 : lowTest 14 180224=true := by
  change (lowTest 13 180224 && lowTest 13 188416) = true
  rw [low_13_22,low_13_23]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_12 : lowTest 14 196608=true := by
  change (lowTest 13 196608 && lowTest 13 204800) = true
  rw [low_13_24,low_13_25]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_13 : lowTest 14 212992=true := by
  change (lowTest 13 212992 && lowTest 13 221184) = true
  rw [low_13_26,low_13_27]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_14 : lowTest 14 229376=true := by
  change (lowTest 13 229376 && lowTest 13 237568) = true
  rw [low_13_28,low_13_29]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_14_15 : lowTest 14 245760=true := by
  change (lowTest 13 245760 && lowTest 13 253952) = true
  rw [low_13_30,low_13_31]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_15_0 : lowTest 15 0=true := by
  change (lowTest 14 0 && lowTest 14 16384) = true
  rw [low_14_0,low_14_1]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_15_1 : lowTest 15 32768=true := by
  change (lowTest 14 32768 && lowTest 14 49152) = true
  rw [low_14_2,low_14_3]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_15_2 : lowTest 15 65536=true := by
  change (lowTest 14 65536 && lowTest 14 81920) = true
  rw [low_14_4,low_14_5]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_15_3 : lowTest 15 98304=true := by
  change (lowTest 14 98304 && lowTest 14 114688) = true
  rw [low_14_6,low_14_7]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_15_4 : lowTest 15 131072=true := by
  change (lowTest 14 131072 && lowTest 14 147456) = true
  rw [low_14_8,low_14_9]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_15_5 : lowTest 15 163840=true := by
  change (lowTest 14 163840 && lowTest 14 180224) = true
  rw [low_14_10,low_14_11]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_15_6 : lowTest 15 196608=true := by
  change (lowTest 14 196608 && lowTest 14 212992) = true
  rw [low_14_12,low_14_13]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_15_7 : lowTest 15 229376=true := by
  change (lowTest 14 229376 && lowTest 14 245760) = true
  rw [low_14_14,low_14_15]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_16_0 : lowTest 16 0=true := by
  change (lowTest 15 0 && lowTest 15 32768) = true
  rw [low_15_0,low_15_1]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_16_1 : lowTest 16 65536=true := by
  change (lowTest 15 65536 && lowTest 15 98304) = true
  rw [low_15_2,low_15_3]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_16_2 : lowTest 16 131072=true := by
  change (lowTest 15 131072 && lowTest 15 163840) = true
  rw [low_15_4,low_15_5]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_16_3 : lowTest 16 196608=true := by
  change (lowTest 15 196608 && lowTest 15 229376) = true
  rw [low_15_6,low_15_7]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_17_0 : lowTest 17 0=true := by
  change (lowTest 16 0 && lowTest 16 65536) = true
  rw [low_16_0,low_16_1]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_17_1 : lowTest 17 131072=true := by
  change (lowTest 16 131072 && lowTest 16 196608) = true
  rw [low_16_2,low_16_3]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low_18_0 : lowTest 18 0=true := by
  change (lowTest 17 0 && lowTest 17 131072) = true
  rw [low_17_0,low_17_1]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem low262144 (m : ℕ) (hm : 0 < m) (hu : m ≤ 262144) : ∃ k : ℕ, h^[k] m < m :=
  low_sound 18 0 low_18_0 m hm hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem no_period_through_1000 (x d : ℕ) (hx : 0 < x) (hd : 0 < d) (hu : d ≤ 1000) : h^[d] x≠x :=
  no_short_cycle 250000 1000 (fun m h h' => low262144 m h (by omega)) periods1000 x d hx hd hu

end TernaryOrbit

theorem OMA.solution : OMA.R_oeis_a370394_R1_H3_R1_H1_R1.H1 := fun x d hx hd hu => TernaryOrbit.no_period_through_1000 x d hx hd hu
