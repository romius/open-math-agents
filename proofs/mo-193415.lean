import OMAStatements.S_mo_193415

open OMA.S_mo_193415
open Finset

namespace YoungAction

theorem box_ext {D : YoungDiagram} {p q : Box D} (hr : row p = row q) (hc : col p = col q) :
    p = q := Subtype.ext (Prod.ext hr hc)

/-- If no two boxes of a column land in one row, the permutation factors as
a column permutation followed by a row permutation. -/
theorem row_column_factor {D : YoungDiagram} (g : BoxPerm D)
    (hinj : ∀ p q, col p = col q → row (g p) = row (g q) → p = q) :
    ∃ (r : rowGroup D) (c : colGroup D), g = r.val * c.val := by
  classical
  let before (p : Box D) := univ.filter fun q => col q = col p ∧ row (g q) < row (g p)
  let fiber (p : Box D) : Finset (Box D) := univ.filter fun q => col q = col p
  let rank (p : Box D) := (before p).card
  have before_mem (p q : Box D) : q ∈ before p ↔ col q = col p ∧ row (g q) < row (g p) := by
    simp [before]
  have fiber_mem (p q : Box D) : q ∈ fiber p ↔ col q = col p := by simp [fiber]
  have hrsmall (p : Box D) : rank p < D.colLen (col p) := by
    have hs : before p ⊆ fiber p := fun q hq => (fiber_mem p q).2 ((before_mem p q).1 hq).1
    have hlt : before p ⊂ fiber p := (ssubset_iff_of_subset hs).2
      ⟨p,(fiber_mem _ _).2 rfl,fun hp => (lt_irrefl _) ((before_mem p p).1 hp).2⟩
    refine (card_lt_card hlt).trans_le ?_
    have hmap : Set.MapsTo (@row D) (fiber p) (range (D.colLen (col p))) := by
      intro q hq
      have h := (fiber_mem p q).1 hq
      exact mem_range.2 (h ▸ (YoungDiagram.mem_iff_lt_colLen.mp q.property))
    have hj : Set.InjOn (@row D) (fiber p) := fun x hx y hy h =>
      box_ext h (((fiber_mem p x).1 hx).trans ((fiber_mem p y).1 hy).symm)
    simpa using card_le_card_of_injOn row hmap hj
  have hrle (p : Box D) : rank p ≤ row (g p) := by
    have hmap : Set.MapsTo (fun q => row (g q)) (before p) (range (row (g p))) :=
      fun q hq => mem_range.2 ((before_mem p q).1 hq).2
    have hj : Set.InjOn (fun q => row (g q)) (before p) := fun x hx y hy h =>
      hinj x y (((before_mem p x).1 hx).1.trans ((before_mem p y).1 hy).1.symm) h
    simpa [rank] using card_le_card_of_injOn (fun q => row (g q)) hmap hj
  have hrlt {p q : Box D} (hc : col p = col q) (hr : row (g p) < row (g q)) :
      rank p < rank q := by
    have hs : before p ⊆ before q := by
      intro z hz
      obtain ⟨hz1,hz2⟩ := (before_mem p z).1 hz
      exact (before_mem q z).2 ⟨hz1.trans hc,hz2.trans hr⟩
    exact card_lt_card ((ssubset_iff_of_subset hs).2
      ⟨p,(before_mem q p).2 ⟨hc,hr⟩,fun h => (lt_irrefl _) ((before_mem p p).1 h).2⟩)
  let cfun (p : Box D) : Box D := ⟨(rank p,col p),YoungDiagram.mem_iff_lt_colLen.2 (hrsmall p)⟩
  have hcinj : Function.Injective cfun := by
    intro p q he
    have hc : col (cfun p) = col (cfun q) := congrArg (@col D) he
    change col p = col q at hc
    have hk : rank p = rank q := congrArg row he
    apply hinj p q hc
    exact le_antisymm (le_of_not_gt fun h => (hrlt hc.symm h).ne hk.symm)
      (le_of_not_gt fun h => (hrlt hc h).ne hk)
  let c : BoxPerm D := Equiv.ofBijective cfun ⟨hcinj,Finite.surjective_of_injective hcinj⟩
  have hc : c ∈ colGroup D := fun _ => rfl
  have heq (p : Box D) : row (c p) = row (g p) := by
    have hsum : ∑ q, row (c q) = ∑ q, row (g q) :=
      (Equiv.sum_comp c (@row D)).trans (Equiv.sum_comp g (@row D)).symm
    refine le_antisymm (hrle p) (le_of_not_gt fun h => ?_)
    exact (sum_lt_sum (fun q _ => hrle q) ⟨p,mem_univ _,h⟩).ne hsum
  have hrow : g * c⁻¹ ∈ rowGroup D := by
    intro p
    simpa using (heq (c⁻¹ p)).symm
  exact ⟨⟨g * c⁻¹,hrow⟩,⟨c,hc⟩,by simp⟩

end YoungAction

open OMA.S_mo_193415
open scoped Classical

namespace YoungAction

variable {D : YoungDiagram}

theorem shift_apply (g : BoxPerm D) (v : Vectors D) (t : TabloidLabel D) :
    shift g v t = v (t ∘ g) := rfl

theorem shift_mul (g h : BoxPerm D) (v : Vectors D) :
    shift (g*h) v = shift g (shift h v) := rfl

theorem average_apply (H : Subgroup (BoxPerm D)) (v : Vectors D) (t : TabloidLabel D) :
    average H v t = ∑ h : H, v (t ∘ h.val) := by
  classical
  simp [average, LinearMap.sum_apply, Finset.sum_apply, shift_apply]

theorem average_shift (H : Subgroup (BoxPerm D)) (d : H) (v : Vectors D) :
    average H (shift d.val v) = average H v := by
  classical
  funext t
  rw [average_apply,average_apply]
  exact Equiv.sum_comp (Equiv.mulRight d) (fun z : H => v (t ∘ z.val))

theorem average_at_stabilized (t : TabloidLabel D) (v : Vectors D) :
    average (stabilizer t) v t = (Fintype.card (stabilizer t) : ℂ) * v t := by
  classical
  rw [average_apply]
  have h (z : stabilizer t) : t ∘ z.val = t := funext z.property
  simp [h]

theorem polytabloid_at_row (D : YoungDiagram) : polytabloid D row = 1 := by
  classical
  have hh (c : colGroup D) : (@row D) = row ∘ c.val ↔ c = 1 := by
    constructor
    · intro he
      apply Subtype.ext
      apply Equiv.ext
      intro p
      apply Subtype.ext
      exact Prod.ext (congrFun he p).symm (c.property p)
    · rintro rfl
      rfl
  simp [polytabloid,hh]

theorem signed_shift (d : colGroup D) :
    shift d.val (polytabloid D) =
      (((Equiv.Perm.sign d.val : ℤˣ) : ℤ) : ℂ) • polytabloid D := by
  classical
  funext t
  rw [shift_apply, Pi.smul_apply, smul_eq_mul]
  let w (a : colGroup D) : ℂ := (((Equiv.Perm.sign a.val : ℤˣ) : ℤ) : ℂ)
  let F (a : colGroup D) : ℂ := if t ∘ d.val = row ∘ a.val then w a else 0
  change (∑ a, F a) = w d * ∑ a : colGroup D, if t = row ∘ a.val then w a else 0
  rw [← Equiv.sum_comp (Equiv.mulRight d) F,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have ht : t ∘ d.val = row ∘ (a*d).val ↔ t = row ∘ a.val := by
    constructor
    · intro he
      funext p
      simpa [Function.comp_def,Equiv.Perm.mul_apply] using congrFun he (d.val.symm p)
    · rintro rfl
      rfl
  have hw : w (a*d) = w d * w a := by
    simp [w,Equiv.Perm.sign_mul,mul_comm]
  change (if t ∘ d.val = row ∘ (a*d).val then w (a*d) else 0) = _
  by_cases hh : t = row ∘ a.val
  · rw [if_pos (ht.mpr hh),if_pos hh,hw]
  · rw [if_neg (mt ht.mp hh),if_neg hh,mul_zero]

theorem average_row_at_column (D : YoungDiagram) :
    average (rowGroup D) (polytabloid D) col = (signedFillings D : ℂ) := by
  classical
  simp only [average_apply,polytabloid,signedFillings,Int.cast_sum,Int.cast_ite,Int.cast_zero]

end YoungAction

open OMA.S_mo_193415
open scoped Classical

namespace YoungAction

variable {D : YoungDiagram}

theorem swap_stabilizes {t : TabloidLabel D} {p q : Box D} (h : t p = t q) :
    Equiv.swap p q ∈ stabilizer t := by
  intro z
  by_cases hp : z = p
  · subst z
    simpa using h.symm
  by_cases hq : z = q
  · subst z
    simpa using h
  simp [Equiv.swap_apply_def,hp,hq]

theorem row_average_generator (g : BoxPerm D) :
    ∃ a : ℂ, average (rowGroup D) (shift g (polytabloid D)) =
      a • average (rowGroup D) (polytabloid D) := by
  by_cases hj : ∀ p q, col p = col q → row (g p) = row (g q) → p = q
  · obtain ⟨r,c,h⟩ := row_column_factor g hj
    refine ⟨(((Equiv.Perm.sign c.val : ℤˣ) : ℤ) : ℂ),?_⟩
    rw [h,shift_mul,average_shift _ r,signed_shift,map_smul]
  push Not at hj
  obtain ⟨p,q,hc,hr,hne⟩ := hj
  let c : colGroup D := ⟨Equiv.swap p q,swap_stabilizes hc⟩
  let r : rowGroup D := ⟨Equiv.swap (g p) (g q),swap_stabilizes hr⟩
  have hcneg : shift c.val (polytabloid D) = -(polytabloid D) := by
    rw [signed_shift]
    simp [c,Equiv.Perm.sign_swap hne]
  have hcomm : g * c.val = r.val * g := Equiv.mul_swap_eq_swap_mul g p q
  let v := average (rowGroup D) (shift g (polytabloid D))
  have he : -v = v := calc
    -v = average (rowGroup D) (shift g (shift c.val (polytabloid D))) := by
      rw [hcneg,map_neg,map_neg]
    _ = average (rowGroup D) (shift r.val (shift g (polytabloid D))) := by
      rw [← shift_mul,hcomm,shift_mul]
    _ = v := average_shift _ r _
  refine ⟨0,?_⟩
  rw [zero_smul]
  change v = 0
  funext t
  have ht : -(v t) = v t := congrFun he t
  change v t = 0
  linear_combination -(1/2 : ℂ) * ht

theorem row_average_specht (v : Vectors D) (hv : v ∈ specht D) :
    ∃ a : ℂ, average (rowGroup D) v = a • average (rowGroup D) (polytabloid D) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact row_average_generator g
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,add_smul]⟩
  | smul b x _ hx =>
    obtain ⟨a,ha⟩ := hx
    exact ⟨b*a,by rw [map_smul,ha,mul_smul]⟩

theorem shift_mem_specht (g : BoxPerm D) (v : Vectors D) (hv : v ∈ specht D) :
    shift g v ∈ specht D := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h,rfl⟩ := hx
    rw [← shift_mul]
    exact Submodule.subset_span (Set.mem_range_self (g*h))
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (specht D).add_mem hx hy
  | smul b x _ hx => simpa only [map_smul] using (specht D).smul_mem b hx

theorem average_mem_specht (H : Subgroup (BoxPerm D)) (v : Vectors D) (hv : v ∈ specht D) :
    average H v ∈ specht D := by
  change (∑ h : H, shift h.val) v ∈ specht D
  rw [LinearMap.sum_apply]
  exact (specht D).sum_mem fun h _ => shift_mem_specht h.val v hv

end YoungAction

open OMA.S_mo_193415
open scoped Classical

namespace YoungAction

variable {D : YoungDiagram}

def transposeBox (hD : D.transpose = D) (p : Box D) : Box D :=
  ⟨p.val.swap,by
    change p.val.swap ∈ D
    have hm : p.val.swap ∈ D.transpose := YoungDiagram.mem_transpose.2 (by simp)
    exact Eq.mp (congrArg (fun E : YoungDiagram => p.val.swap ∈ E) hD) hm⟩

def transposePerm (hD : D.transpose = D) : BoxPerm D where
  toFun := transposeBox hD
  invFun := transposeBox hD
  left_inv _ := Subtype.ext (Prod.swap_swap _)
  right_inv _ := Subtype.ext (Prod.swap_swap _)

theorem flip_twice (hD : D.transpose = D) (p : Box D) :
    transposePerm hD (transposePerm hD p) = p := (transposePerm hD).left_inv p

theorem flip_shift_twice (hD : D.transpose = D) (v : Vectors D) :
    shift (transposePerm hD) (shift (transposePerm hD) v) = v := by
  funext t
  change v ((t ∘ transposePerm hD) ∘ transposePerm hD) = v t
  rfl

def transposeGroups (hD : D.transpose = D) : rowGroup D ≃ colGroup D where
  toFun r := ⟨transposePerm hD * r.val * transposePerm hD, fun p =>
    show row (r.val (transposePerm hD p)) = row (transposePerm hD p) from r.property _⟩
  invFun c := ⟨transposePerm hD * c.val * transposePerm hD, fun p =>
    show col (c.val (transposePerm hD p)) = col (transposePerm hD p) from c.property _⟩
  left_inv r := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply,flip_twice]
  right_inv c := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply,flip_twice]

theorem average_col_shift (hD : D.transpose = D) (v : Vectors D) :
    average (colGroup D) (shift (transposePerm hD) v) =
      shift (transposePerm hD) (average (rowGroup D) v) := by
  funext t
  rw [average_apply,shift_apply,average_apply]
  apply Fintype.sum_equiv (transposeGroups hD).symm
  intro c
  change v ((t ∘ c.val) ∘ transposePerm hD) =
    v ((t ∘ transposePerm hD) ∘ (transposePerm hD * c.val * transposePerm hD))
  rfl

theorem col_average_specht (hD : D.transpose = D) (v : Vectors D) (hv : v ∈ specht D) :
    ∃ a : ℂ, average (colGroup D) v =
      a • shift (transposePerm hD) (average (rowGroup D) (polytabloid D)) := by
  obtain ⟨a,ha⟩ := row_average_specht _ (shift_mem_specht (transposePerm hD) v hv)
  have he := average_col_shift hD (shift (transposePerm hD) v)
  rw [flip_shift_twice,ha,map_smul] at he
  exact ⟨a,he⟩

theorem row_average_zero_of_at_row_zero {v : Vectors D} (hv : v ∈ specht D) (hz : v row = 0) :
    average (rowGroup D) v = 0 := by
  obtain ⟨a,ha⟩ := row_average_specht v hv
  have he := congrFun ha row
  rw [average_at_stabilized,hz,mul_zero] at he
  change 0 = a * average (rowGroup D) (polytabloid D) row at he
  rw [average_at_stabilized,polytabloid_at_row,mul_one] at he
  have hcard : (Fintype.card (rowGroup D) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ha0 := (mul_eq_zero.mp he.symm).resolve_right hcard
  simpa [ha0] using ha

theorem nonzero_iff_fillings (D : YoungDiagram) (hD : D.transpose = D) :
    NonzeroOnSpecht D ↔ signedFillings D ≠ 0 := by
  have hval : shift (transposePerm hD) (average (rowGroup D) (polytabloid D)) row =
      (signedFillings D : ℂ) := average_row_at_column D
  constructor
  · rintro ⟨v,hv,hn⟩ hz
    obtain ⟨a,ha⟩ := col_average_specht hD v hv
    apply hn
    apply row_average_zero_of_at_row_zero (average_mem_specht _ v hv)
    rw [ha,Pi.smul_apply,hval,hz,Int.cast_zero,smul_zero]
  · intro hn
    refine ⟨shift (transposePerm hD) (polytabloid D),
      Submodule.subset_span (Set.mem_range_self (transposePerm hD)),?_⟩
    intro he
    have h := congrFun he row
    rw [average_col_shift,average_at_stabilized,hval] at h
    change (Fintype.card (rowGroup D) : ℂ) * (signedFillings D : ℂ) = 0 at h
    have hcard : (Fintype.card (rowGroup D) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_ne_zero hcard (Int.cast_ne_zero.mpr hn)) h

end YoungAction

theorem OMA.solution : type_of% @OMA.S_mo_193415.main := by
  exact YoungAction.nonzero_iff_fillings
