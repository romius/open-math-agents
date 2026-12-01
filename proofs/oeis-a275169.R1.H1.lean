import OMAReductions.R_oeis_a275169_R1

/-! Kernel verification of the finite part of OEIS A275169. The sequence and its listed exceptions are due to Zhi-Wei Sun, https://oeis.org/A275169. -/

/-! Exact bit semantics for a shifted sumset of cubes and squares. -/

namespace CubeNorm

def Represented (n : ℕ) : Prop := ∃ x y z : ℕ, n = x^3+2*y^2+z^2

def overlay (w : ℕ → ℕ) (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => overlay w bits k ||| (bits <<< (w k))

lemma overlay_spec (w : ℕ → ℕ) (bits k n : ℕ) :
    (overlay w bits k).testBit n = true ↔
      ∃ i < k, ∃ j, bits.testBit j = true ∧ n = w i + j := by
  induction k with
  | zero => simp [overlay]
  | succ k ih =>
    rw [overlay,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi,j,hj,he⟩ | ⟨hl,ht⟩)
      · exact ⟨i, by omega, j, hj, he⟩
      · exact ⟨k, by omega, n-w k, ht, by omega⟩
    · rintro ⟨i,hi,j,hj,rfl⟩
      by_cases he : i=k
      · subst i; right; simpa using hj
      · exact Or.inl ⟨i,by omega,j,hj,rfl⟩

def mask (nx ny nz : ℕ) : ℕ :=
  overlay (fun x => x^3) (overlay (fun y => 2*y^2) (overlay (fun z => z^2) 1 nz) ny) nx

theorem mask_spec (nx ny nz n : ℕ) :
    (mask nx ny nz).testBit n = true ↔
      ∃ x < nx, ∃ y < ny, ∃ z < nz, n = x^3+2*y^2+z^2 := by
  simp only [mask,overlay_spec,Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨x,hx,j,⟨y,hy,k,⟨z,hz,_,rfl,rfl⟩,rfl⟩,rfl⟩
    exact ⟨x,hx,y,hy,z,hz,by omega⟩
  · rintro ⟨x,hx,y,hy,z,hz,rfl⟩
    exact ⟨x,hx,_,⟨y,hy,_,⟨z,hz,0,rfl,rfl⟩,rfl⟩,by omega⟩

theorem mask_complete (nx ny nz n : ℕ) (hx : n < nx^3) (hy : n < 2*ny^2) (hz : n < nz^2) :
    (mask nx ny nz).testBit n = true ↔ Represented n := by
  rw [mask_spec]
  constructor
  · rintro ⟨x,_,y,_,z,_,he⟩; exact ⟨x,y,z,he⟩
  · rintro ⟨x,y,z,he⟩
    refine ⟨x,?_,y,?_,z,?_,he⟩
    · by_contra! h
      have := Nat.pow_le_pow_left h 3
      omega
    · by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    · by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega

def marks : List ℕ → ℕ
  | [] => 0
  | e::es => (1 <<< e) ||| marks es

lemma marks_spec (es : List ℕ) (n : ℕ) : (marks es).testBit n = true ↔ n ∈ es := by
  induction es with
  | nil => simp [marks]
  | cons e es ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,ih,List.mem_cons]
    have he : (n ≥ e ∧ n-e=0) ↔ n=e := by omega
    exact or_congr he Iff.rfl

def missing (bits L : ℕ) : ℕ := ((1 <<< L)-1) ^^^ (bits &&& ((1 <<< L)-1))

lemma missing_spec (bits L n : ℕ) (hn : n<L) : (missing bits L).testBit n = true ↔ bits.testBit n = false := by
  simp [missing,Nat.shiftLeft_eq,Nat.testBit_xor,hn]

lemma exception_iff (nx ny nz L n : ℕ) (es : List ℕ)
    (hx : L ≤ nx^3) (hy : L ≤ 2*ny^2) (hz : L ≤ nz^2) (hn : n<L)
    (cert : missing (mask nx ny nz) L = marks es) : ¬ Represented n ↔ n ∈ es := by
  rw [← mask_complete nx ny nz n (hn.trans_le hx) (hn.trans_le hy) (hn.trans_le hz),
    ← marks_spec,← cert,missing_spec _ _ _ hn]
  cases (mask nx ny nz).testBit n <;> decide

theorem scale_sixth {n : ℕ} (h : Represented n) (k : ℕ) : Represented (k^6*n) := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact ⟨k^2*x,k^3*y,k^3*z,by ring⟩

end CubeNorm

/-! The exception list in the computed initial interval for OEIS A275169. -/

namespace CubeNorm

def exceptions : List ℕ := [
    15, 21, 47, 53, 79, 85, 92, 111, 117, 120, 181, 183,
    245, 309, 311, 335, 372, 373, 398, 405, 421, 437, 447, 501,
    565, 573, 629, 636, 645, 655, 693, 757, 791, 807, 820, 821,
    853, 869, 885, 888, 949, 967, 1013, 1045, 1077, 1141, 1205, 1223,
    1269, 1271, 1303, 1461, 1555, 1591, 1613, 1653, 2087, 2101, 2255, 2421,
    2612, 2631, 2661, 2887, 2959, 3023, 3125, 3303, 3445, 3535, 3557, 3661,
    3821, 3836, 3893, 4047, 4207, 4311, 4405, 4495, 4668, 4887, 5053, 5357,
    5524, 6159, 6245, 6287, 6439, 6605, 6703, 6735, 7119, 7141, 7439, 7591,
    7853, 7951, 8021, 8191, 8231, 8399, 8583, 8709, 8933, 9191, 9365, 9829,
    9933, 10074, 10277, 10479, 11549, 11621, 12468, 12517, 13413, 13621, 14799, 15205,
    15527, 15959, 16101, 16549, 16679, 17919, 18047, 18381, 18453, 18789, 19237, 19655,
    20775, 21477, 22023, 22373, 24375, 27357, 27749, 28415, 31461, 33573, 33791, 35125,
    35498, 37199, 48413, 48693, 52157, 53591, 60341, 61599, 67367, 70421, 71573, 72031,
    79911, 85877, 87781, 90663, 94053, 105223, 118399, 125607, 154909, 169485, 174693, 183877,
    201319, 202805, 243879, 248359, 345311, 375565]

lemma bounds_of_mem {n : ℕ} (h : n ∈ exceptions) : 0 < n ∧ n ≤ 375565 := by
  have hc : exceptions.all (fun e => decide (0<e ∧ e≤375565)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) n h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cardinal_exceptions : exceptions.toFinset.card = 174 := by decide

lemma last_mem : 375565 ∈ exceptions := by decide

end CubeNorm

namespace CubeNorm
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem initial_certificate : missing (mask 73 434 613) 375566 = marks exceptions := by decide

theorem initial_iff {n : ℕ} (hn : n ≤ 375565) : ¬ Represented n ↔ n ∈ exceptions :=
  exception_iff 73 434 613 375566 n exceptions (by decide) (by decide) (by decide) (by omega) initial_certificate

theorem initial_card :
    Set.ncard {n : ℕ | 0<n ∧ n≤375565 ∧ ¬ Represented n} = 174 := by
  have h : {n : ℕ | 0<n ∧ n≤375565 ∧ ¬ Represented n} = (↑exceptions.toFinset : Set ℕ) := by
    ext n
    change (0<n ∧ n≤375565 ∧ ¬ Represented n) ↔ n ∈ exceptions.toFinset
    rw [List.mem_toFinset]
    constructor
    · rintro ⟨_,hu,hn⟩; exact (initial_iff hu).mp hn
    · intro hn
      obtain ⟨hl,hu⟩ := bounds_of_mem hn
      exact ⟨hl,hu,(initial_iff hu).mpr hn⟩
  rw [h,Set.ncard_coe_finset,cardinal_exceptions]

theorem last_exception : ¬ Represented 375565 := (initial_iff le_rfl).mpr last_mem

end CubeNorm

theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 :=
  ⟨CubeNorm.initial_card,CubeNorm.last_exception⟩
