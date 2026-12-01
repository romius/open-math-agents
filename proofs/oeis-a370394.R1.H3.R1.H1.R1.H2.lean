import OMAReductions.R_oeis_a370394_R1_H3_R1_H1_R1

/-! Exact stopping-time bounds for 1048576 indices in each arithmetic progression, with interval certificates checked by the kernel. -/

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

/-! Quantitative transfer of ternary multipliers to the two assigned residue classes. -/

namespace TernaryOrbit
open OMA.S_oeis_a370394

def ReachIn (bound x y : ℕ) : Prop := ∃ k : ℕ, k ≤ bound ∧ f^[k] x = y

def DescWithin (n bound : ℕ) : Prop := ∃ k : ℕ, k ≤ bound ∧ f^[k] n < n

lemma bounded_trans {a b c u v : ℕ} (h1 : ReachIn u a b) (h2 : ReachIn v b c) :
    ReachIn (u+v) a c := by
  obtain ⟨i,hi,he⟩ := h1
  obtain ⟨j,hj,hf⟩ := h2
  exact ⟨j+i,by omega,by rw [Function.iterate_add_apply,he,hf]⟩

lemma bounded_return (x : ℕ) : ReachIn 2 (2*x) (2*h x) := by
  by_cases hx : x%3=2
  · refine ⟨2,by decide,?_⟩
    change f (f (2*x))=_
    simp only [f,h,if_pos hx]
    split_ifs <;> omega
  · refine ⟨1,by decide,?_⟩
    change f (2*x)=_
    simp only [f,h,if_neg hx]
    split_ifs <;> omega

lemma bounded_iter (d x : ℕ) : ReachIn (2*d) (2*x) (2*h^[d] x) := by
  induction d generalizing x with
  | zero => exact ⟨0,by decide,rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply,show 2*(d+1)=2+2*d by ring]
    exact bounded_trans (bounded_return x) (ih (h x))

def offset (r : ℕ) := if r=531 then 1896 else 5368

lemma seven_returns (q r : ℕ) (hr : r=531 ∨ r=1503) :
    ReachIn 15 (4374*q+r) (2*(15625*q+offset r)) := by
  let n := 4374*q+r
  let x := (5*n+1)/2
  have hn : n%2=1 := by rcases hr with rfl | rfl <;> dsimp [n] <;> omega
  have h1 : ReachIn 1 n (2*x) := by
    refine ⟨1,by decide,?_⟩
    change f n=2*((5*n+1)/2)
    rw [f,if_pos hn]; omega
  have h7 : h^[7] x=15625*q+offset r := by
    rcases hr with rfl | rfl
    · have he : x=3^7*(5*q)+1328 := by dsimp [x,n]; norm_num; omega
      rw [he,(translate 7 _ _).2,show weight 7 1328=3125 by decide,show h^[7] 1328=1896 by decide]
      simp [offset]; ring
    · have he : x=3^7*(5*q)+3758 := by dsimp [x,n]; norm_num; omega
      rw [he,(translate 7 _ _).2,show weight 7 3758=3125 by decide,show h^[7] 3758=5368 by decide]
      simp [offset]; ring
  have hd := bounded_trans h1 (bounded_iter 7 x)
  rw [h7] at hd
  exact hd

lemma descent_of_weight (d q r : ℕ) (hr : r=531 ∨ r=1503)
    (hw : 8*weight d (15625*q+offset r) < 3^d) :
    DescWithin (4374*q+r) (15+2*d) := by
  let n := 4374*q+r
  let x := 15625*q+offset r
  have hpos : 0 < n := by dsimp [n]; omega
  have hx : 2*x ≤ 8*n := by
    rcases hr with rfl | rfl <;> simp [x,n,offset] <;> omega
  have hh : 2*h^[d] x<n := by
    apply Nat.lt_of_mul_lt_mul_right (a := 3^d)
    calc
      _ = 2*(3^d*h^[d] x) := by ring
      _ ≤ 2*(weight d x*x) := Nat.mul_le_mul_left _ (multiplier_bound d x)
      _ = weight d x*(2*x) := by ring
      _ ≤ weight d x*(8*n) := Nat.mul_le_mul_left _ hx
      _ = (8*weight d x)*n := by ring
      _ < 3^d*n := Nat.mul_lt_mul_of_pos_right hw hpos
      _ = _ := by ring
  obtain ⟨k,hk,he⟩ := bounded_trans (seven_returns q r hr) (bounded_iter d x)
  exact ⟨k,hk,by rw [he]; exact hh⟩

end TernaryOrbit

/-! A binary certificate for bounded stopping times in two arithmetic progressions. -/

namespace TernaryOrbit
open OMA.S_oeis_a370394

def checkDrop : ℕ → ℕ → ℕ → Bool
  | 0,n,x => decide (x<n)
  | fuel+1,n,x => if x<n then true else checkDrop fuel n (f x)

lemma checkDrop_iff (fuel n x : ℕ) :
    checkDrop fuel n x = true ↔ ∃ k : ℕ, k ≤ fuel ∧ f^[k] x < n := by
  induction fuel generalizing x with
  | zero => simp [checkDrop]
  | succ fuel ih =>
    rw [checkDrop]
    split_ifs with h
    · exact ⟨fun _ => ⟨0,by omega,h⟩,fun _ => rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨k,hk,hv⟩
        exact ⟨k+1,by omega,by simpa only [Function.iterate_succ_apply] using hv⟩
      · rintro ⟨k,hk,hv⟩
        cases k with
        | zero => exact (h hv).elim
        | succ k => exact ⟨k,by omega,by simpa only [Function.iterate_succ_apply] using hv⟩

def checkBoth (q : ℕ) :=
  let n := 4374*q+531
  let m := 4374*q+1503
  checkDrop 82 n n && checkDrop 79 m m

def segment : ℕ → ℕ → Bool
  | 0,q => checkBoth q
  | d+1,q => segment d q && segment d (q+2^d)

lemma segment_sound (d a : ℕ) (h : segment d a = true) (q : ℕ) (h0 : a ≤ q) (h1 : q < a+2^d) :
    DescWithin (4374*q+531) 82 ∧ DescWithin (4374*q+1503) 79 := by
  induction d generalizing a with
  | zero =>
    have he : a=q := by simp only [pow_zero] at h1; omega
    subst a
    simp only [segment, checkBoth, Bool.and_eq_true] at h
    obtain ⟨hl,hr⟩ := h
    exact ⟨(checkDrop_iff ..).mp hl,(checkDrop_iff ..).mp hr⟩
  | succ d ih =>
    simp only [segment, Bool.and_eq_true] at h
    by_cases hw : q < a+2^d
    · exact ih a h.1 h0 hw
    · apply ih (a+2^d) h.2 (by omega)
      rw [pow_succ] at h1
      omega

end TernaryOrbit

/-! A bounded interval certificate prunes an entire ternary class as soon as its affine image descends. -/

namespace TernaryOrbit
open OMA.S_oeis_a370394

def checkLeaf (fuel width a b : ℕ) : Bool :=
  (List.range width).all fun q => checkDrop fuel (a*q+b) (a*q+b)

def prune : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,width,fuel,a,b,_,_ => checkLeaf fuel width a b
  | d+1,width,fuel,a,b,s,x =>
    if width=0 then true
    else if 2*s ≤ a ∧ 2*x < b then true
    else (List.range 3).all fun i =>
      prune d ((width+2-i)/3) fuel (3*a) (a*i+b) (mu (s*i+x)*s) (h (s*i+x))

lemma prune_join (d width fuel a b s x : ℕ)
    (h0 : prune d ((width+2-0)/3) fuel (3*a) (a*0+b) (mu (s*0+x)*s) (h (s*0+x)) = true)
    (h1 : prune d ((width+2-1)/3) fuel (3*a) (a*1+b) (mu (s*1+x)*s) (h (s*1+x)) = true)
    (h2 : prune d ((width+2-2)/3) fuel (3*a) (a*2+b) (mu (s*2+x)*s) (h (s*2+x)) = true) :
    prune (d+1) width fuel a b s x = true := by
  rw [prune]
  split_ifs
  · rfl
  · rfl
  · apply List.all_eq_true.mpr
    intro i hi
    have hlt := List.mem_range.mp hi
    interval_cases i <;> assumption

lemma prune_sound (d width fuel a b s x t : ℕ)
    (ht : t+2*d ≤ fuel)
    (he : ∀ q < width, ReachIn t (a*q+b) (2*(s*q+x)))
    (hc : prune d width fuel a b s x = true) :
    ∀ q < width, DescWithin (a*q+b) fuel := by
  induction d generalizing width a b s x t with
  | zero =>
    intro q hq
    exact (checkDrop_iff ..).mp (List.all_eq_true.mp hc _ (List.mem_range.mpr hq))
  | succ d ih =>
    simp only [prune] at hc
    split_ifs at hc with hw hdesc
    · omega
    · intro q hq
      obtain ⟨j,hj,hj'⟩ := he q hq
      refine ⟨j,by omega,?_⟩
      rw [hj']
      calc
        _ = (2*s)*q+2*x := by ring
        _ < _ := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q hdesc.1) hdesc.2
    · intro q hq
      let i := q%3
      let j := q/3
      have hi : i<3 := Nat.mod_lt _ (by decide)
      have hq' : q=3*j+i := by dsimp [i,j]; omega
      have hji : j<(width+2-i)/3 := by omega
      have hbranch := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
      have step (u : ℕ) (hu : u<(width+2-i)/3) :
          ReachIn (t+2) ((3*a)*u+(a*i+b)) (2*((mu (s*i+x)*s)*u+h (s*i+x))) := by
        have hindex : 3*u+i < width := by omega
        have hh := bounded_trans (he (3*u+i) hindex) (bounded_return (s*(3*u+i)+x))
        rw [show s*(3*u+i)+x=3*(s*u)+(s*i+x) by ring, h_translate] at hh
        simpa only [show a*(3*u+i)+b=(3*a)*u+(a*i+b) by ring, Nat.mul_assoc] using hh
      have hd := ih ((width+2-i)/3) (3*a) (a*i+b) (mu (s*i+x)*s) (h (s*i+x))
        (t+2) (by omega) step hbranch j hji
      simpa only [show (3*a)*j+(a*i+b)=a*q+b by rw [hq']; ring] using hd

theorem certified_interval (r width depth fuel : ℕ) (hr : r=531 ∨ r=1503)
    (ht : 15+2*depth ≤ fuel)
    (hc : prune depth width fuel 4374 r 15625 (offset r) = true) :
    ∀ q < width, DescWithin (4374*q+r) fuel :=
  prune_sound depth width fuel 4374 r 15625 (offset r) 15 ht (fun q _ => seven_returns q r hr) hc

end TernaryOrbit

/-! Finite stopping-time certificates for A370394. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_000 : prune 11 38837 82 118098 531 78125 351 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_001 : prune 11 38836 82 118098 39897 390625 131963 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_002 : prune 11 38836 82 118098 79263 78125 52434 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_00 : prune 12 116509 82 39366 531 78125 1053 = true := by
  exact prune_join 11 116509 82 39366 531 78125 1053 certificate_531_000 certificate_531_001 certificate_531_002

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_010 : prune 11 38837 82 118098 13653 15625 1806 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_011 : prune 11 38836 82 118098 53019 78125 35073 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_012 : prune 11 38836 82 118098 92385 15625 12223 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_01 : prune 12 116509 82 39366 13653 15625 5419 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_020 : prune 11 38836 82 118098 26775 15625 3542 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_021 : prune 11 38836 82 118098 66141 78125 43753 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_022 : prune 11 38836 82 118098 105507 15625 13959 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_02 : prune 12 116508 82 39366 26775 15625 10627 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_0 : prune 13 349526 82 13122 531 15625 632 = true := by
  exact prune_join 12 349526 82 13122 531 15625 632 certificate_531_00 certificate_531_01 certificate_531_02

end TernaryOrbit

/-! Finite stopping-time certificates for A370394. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_100 : prune 11 38837 82 118098 4905 78125 3244 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_101 : prune 11 38836 82 118098 44271 78125 29286 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_102 : prune 11 38836 82 118098 83637 390625 276638 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_10 : prune 12 116509 82 39366 4905 78125 9733 = true := by
  exact prune_join 11 116509 82 39366 4905 78125 9733 certificate_531_100 certificate_531_101 certificate_531_102

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_110 : prune 11 38836 82 118098 18027 15625 2385 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_111 : prune 11 38836 82 118098 57393 15625 7593 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_112 : prune 11 38836 82 118098 96759 78125 64008 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_11 : prune 12 116508 82 39366 18027 15625 7155 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_120 : prune 11 38836 82 118098 31149 15625 4121 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_121 : prune 11 38836 82 118098 70515 15625 9329 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_122 : prune 11 38836 82 118098 109881 78125 72688 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_12 : prune 12 116508 82 39366 31149 15625 12363 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_1 : prune 13 349525 82 13122 4905 15625 5840 = true := by
  exact prune_join 12 349525 82 13122 4905 15625 5840 certificate_531_10 certificate_531_11 certificate_531_12

end TernaryOrbit

/-! Finite stopping-time certificates for A370394. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_200 : prune 11 38837 82 118098 9279 78125 6138 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_201 : prune 11 38836 82 118098 48645 390625 160898 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_202 : prune 11 38836 82 118098 88011 78125 58221 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_20 : prune 12 116509 82 39366 9279 78125 18414 = true := by
  exact prune_join 11 116509 82 39366 9279 78125 18414 certificate_531_200 certificate_531_201 certificate_531_202

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_210 : prune 11 38836 82 118098 22401 390625 74093 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_211 : prune 11 38836 82 118098 61767 78125 40860 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_212 : prune 11 38836 82 118098 101133 78125 66902 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_21 : prune 12 116508 82 39366 22401 78125 44456 = true := by
  exact prune_join 11 116508 82 39366 22401 78125 44456 certificate_531_210 certificate_531_211 certificate_531_212

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_220 : prune 11 38836 82 118098 35523 390625 117496 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_221 : prune 11 38836 82 118098 74889 390625 247704 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_222 : prune 11 38836 82 118098 114255 1953125 1889563 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_22 : prune 12 116508 82 39366 35523 390625 352488 = true := by
  exact prune_join 11 116508 82 39366 35523 390625 352488 certificate_531_220 certificate_531_221 certificate_531_222

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_2 : prune 13 349525 82 13122 9279 78125 55243 = true := by
  exact prune_join 12 349525 82 13122 9279 78125 55243 certificate_531_20 certificate_531_21 certificate_531_22

end TernaryOrbit

/-! Finite stopping-time certificates for A370394. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_000 : prune 11 38837 79 118098 1503 78125 993 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_001 : prune 11 38836 79 118098 40869 15625 5407 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_002 : prune 11 38836 79 118098 80235 15625 10615 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_00 : prune 12 116509 79 39366 1503 15625 596 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_010 : prune 11 38837 79 118098 14625 78125 9674 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_011 : prune 11 38836 79 118098 53991 78125 35716 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_012 : prune 11 38836 79 118098 93357 390625 308788 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_01 : prune 12 116509 79 39366 14625 78125 29023 = true := by
  exact prune_join 11 116509 79 39366 14625 78125 29023 certificate_1503_010 certificate_1503_011 certificate_1503_012

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_020 : prune 11 38836 79 118098 27747 15625 3671 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_021 : prune 11 38836 79 118098 67113 15625 8879 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_022 : prune 11 38836 79 118098 106479 78125 70438 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_02 : prune 12 116508 79 39366 27747 15625 11013 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_0 : prune 13 349526 79 13122 1503 15625 1789 = true := by
  exact prune_join 12 349526 79 13122 1503 15625 1789 certificate_1503_00 certificate_1503_01 certificate_1503_02

end TernaryOrbit

/-! Finite stopping-time certificates for A370394. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_100 : prune 11 38837 79 118098 5877 1953125 97188 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_101 : prune 11 38836 79 118098 45243 390625 149646 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_102 : prune 11 38836 79 118098 84609 390625 279854 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_10 : prune 12 116509 79 39366 5877 390625 58313 = true := by
  exact prune_join 11 116509 79 39366 5877 390625 58313 certificate_1503_100 certificate_1503_101 certificate_1503_102

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_110 : prune 11 38836 79 118098 18999 78125 12568 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_111 : prune 11 38836 79 118098 58365 390625 193048 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_112 : prune 11 38836 79 118098 97731 78125 64651 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_11 : prune 12 116508 79 39366 18999 78125 37704 = true := by
  exact prune_join 11 116508 79 39366 18999 78125 37704 certificate_1503_110 certificate_1503_111 certificate_1503_112

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_120 : prune 11 38836 79 118098 32121 390625 106243 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_121 : prune 11 38836 79 118098 71487 78125 47290 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_122 : prune 11 38836 79 118098 110853 78125 73332 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_12 : prune 12 116508 79 39366 32121 78125 63746 = true := by
  exact prune_join 11 116508 79 39366 32121 78125 63746 certificate_1503_120 certificate_1503_121 certificate_1503_122

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_1 : prune 13 349525 79 13122 5877 78125 34988 = true := by
  exact prune_join 12 349525 79 13122 5877 78125 34988 certificate_1503_10 certificate_1503_11 certificate_1503_12

end TernaryOrbit

/-! Finite stopping-time certificates for A370394. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_200 : prune 11 38837 79 118098 10251 78125 6781 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_201 : prune 11 38836 79 118098 49617 390625 164113 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_202 : prune 11 38836 79 118098 88983 78125 58864 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_20 : prune 12 116509 79 39366 10251 78125 20343 = true := by
  exact prune_join 11 116509 79 39366 10251 78125 20343 certificate_1503_200 certificate_1503_201 certificate_1503_202

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_210 : prune 11 38836 79 118098 23373 15625 3092 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_211 : prune 11 38836 79 118098 62739 78125 41503 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_212 : prune 11 38836 79 118098 102105 15625 13509 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_21 : prune 12 116508 79 39366 23373 15625 9277 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_220 : prune 11 38836 79 118098 36495 15625 4828 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_221 : prune 11 38836 79 118098 75861 78125 50183 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_222 : prune 11 38836 79 118098 115227 15625 15245 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_22 : prune 12 116508 79 39366 36495 15625 14485 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_2 : prune 13 349525 79 13122 10251 15625 12206 = true := by
  exact prune_join 12 349525 79 13122 10251 15625 12206 certificate_1503_20 certificate_1503_21 certificate_1503_22

end TernaryOrbit

/-! Finite stopping-time certificates for A370394. -/
namespace TernaryOrbit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_531_root : prune 14 1048576 82 4374 531 15625 1896 = true := by
  exact prune_join 13 1048576 82 4374 531 15625 1896 certificate_531_0 certificate_531_1 certificate_531_2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem bound531 (q : ℕ) (hq : q<1048576) : DescWithin (4374*q+531) 82 :=
  certified_interval 531 1048576 14 82 (by decide) (by decide) certificate_531_root q hq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sharp531 : ¬ DescWithin 1413629217 81 := by
  intro h
  have bad := (checkDrop_iff 81 1413629217 1413629217).mpr h
  exact (by decide +kernel : ¬ checkDrop 81 1413629217 1413629217=true) bad

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certificate_1503_root : prune 14 1048576 79 4374 1503 15625 5368 = true := by
  exact prune_join 13 1048576 79 4374 1503 15625 5368 certificate_1503_0 certificate_1503_1 certificate_1503_2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem bound1503 (q : ℕ) (hq : q<1048576) : DescWithin (4374*q+1503) 79 :=
  certified_interval 1503 1048576 14 79 (by decide) (by decide) certificate_1503_root q hq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sharp1503 : ¬ DescWithin 4508921907 78 := by
  intro h
  have bad := (checkDrop_iff 78 4508921907 4508921907).mpr h
  exact (by decide +kernel : ¬ checkDrop 78 4508921907 4508921907=true) bad

end TernaryOrbit

theorem OMA.solution : OMA.R_oeis_a370394_R1_H3_R1_H1_R1.H2 := fun q hq => ⟨TernaryOrbit.bound531 q hq,TernaryOrbit.bound1503 q hq⟩
