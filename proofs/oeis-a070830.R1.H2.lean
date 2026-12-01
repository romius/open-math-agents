import OMAReductions.R_oeis_a070830_R1

/-!
Componentwise addition of Latin partitions, Proposition 8 in Chow, Fan, Goemans and Vondrak.
Source: https://math.mit.edu/~goemans/PAPERS/wide.pdf
Credit: @romius
-/

open Finset
open scoped Classical

namespace WideTableau

variable {α : Type*}

def Conflict (row col : α → ℕ) (p q : α) : Prop := row p = row q ∨ col p = col q

def Better (row col rank : α → ℕ) (p q : α) : Prop :=
  (row p = row q ∧ rank p < rank q) ∨ (col p = col q ∧ rank q < rank p)

def Ranked (E : Finset α) (row col rank : α → ℕ) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p ≠ q → Conflict row col p q → rank p ≠ rank q

def Independent (K : Finset α) (row col : α → ℕ) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, Conflict row col p q → p = q

def Favorite (E : Finset α) (row rank : α → ℕ) (p : α) : Prop :=
  ∀ q ∈ E, row q = row p → rank q ≤ rank p

theorem favorite_exists (E : Finset α) (row rank : α → ℕ) {p : α} (hp : p ∈ E) :
    ∃ q ∈ E, row q = row p ∧ rank p ≤ rank q ∧ Favorite E row rank q := by
  let s := E.filter (fun x => row x = row p)
  have he : p ∈ s := mem_filter.2 ⟨hp,rfl⟩
  obtain ⟨q,hq,hmax⟩ := s.exists_max_image rank ⟨p,he⟩
  obtain ⟨hqE,hr⟩ := mem_filter.1 hq
  exact ⟨q,hqE,hr,hmax p he,fun z hz hrow => hmax z (mem_filter.2 ⟨hz,hrow.trans hr⟩)⟩

/-- A stable matching is a kernel of the orientation favoring higher entries
in rows and lower entries in columns. Remove a row's rejected proposal and
use the preferred proposal to certify stability when the edge is restored. -/
theorem stable_kernel (E : Finset α) (row col rank : α → ℕ) :
    Ranked E row col rank → ∃ K ⊆ E, Independent K row col ∧
      ∀ p ∈ E, p ∉ K → ∃ q ∈ K, Better row col rank p q := by
  induction E using Finset.strongInductionOn
  rename_i E ih
  intro hRank
  let best := E.filter (Favorite E row rank)
  have hbe : best ⊆ E := filter_subset _ _
  have hrinj {p q : α} (hp : p ∈ best) (hq : q ∈ best) (he : row p = row q) : p = q := by
    by_contra hn
    have hv := hRank p (hbe hp) q (hbe hq) hn (Or.inl he)
    exact hv (le_antisymm ((mem_filter.1 hq).2 p (hbe hp) he) ((mem_filter.1 hp).2 q (hbe hq) he.symm))
  by_cases hc : ∀ p ∈ best, ∀ q ∈ best, col p = col q → p = q
  · refine ⟨best,hbe,fun p hp q hq h => h.elim (hrinj hp hq) (hc p hp q hq),?_⟩
    intro p hp hnot
    obtain ⟨q,hq,hr,hle,hf⟩ := favorite_exists E row rank hp
    have hqb : q ∈ best := mem_filter.2 ⟨hq,hf⟩
    have hne : p ≠ q := by intro h; exact hnot (h ▸ hqb)
    exact ⟨q,hqb,Or.inl ⟨hr.symm,lt_of_le_of_ne hle (hRank p hp q hq hne (Or.inl hr.symm))⟩⟩
  push Not at hc
  obtain ⟨a,ha,b,hb,hab,hn⟩ := hc
  have hdiff := hRank a (hbe ha) b (hbe hb) hn (Or.inr hab)
  have bad : ∃ p ∈ best, ∃ q ∈ best, col p = col q ∧ rank p < rank q := by
    obtain hlt | hgt := lt_or_gt_of_ne hdiff
    · exact ⟨a,ha,b,hb,hab,hlt⟩
    · exact ⟨b,hb,a,ha,hab.symm,hgt⟩
  obtain ⟨p,hp,q,hq,hc',hv⟩ := bad
  let E' := E.erase q
  have hE : E' ⊆ E := erase_subset _ _
  have hp' : p ∈ E' := mem_erase.2 ⟨fun h => hv.ne (congrArg rank h),hbe hp⟩
  obtain ⟨K,hK,hi,hd⟩ := ih E' (erase_ssubset (hbe hq))
    (fun a ha b hb' hn' hh => hRank a (hE ha) b (hE hb') hn' hh)
  refine ⟨K,hK.trans hE,hi,?_⟩
  intro x hx hxn
  by_cases he : x = q
  · subst x
    by_cases hpk : p ∈ K
    · exact ⟨p,hpk,Or.inr ⟨hc'.symm,hv⟩⟩
    obtain ⟨y,hy,hbetter⟩ := hd p hp' hpk
    obtain ⟨hrow,hgreater⟩ | ⟨hcol,hless⟩ := hbetter
    · exact False.elim (hgreater.not_ge ((mem_filter.1 hp).2 y (hE (hK hy)) hrow.symm))
    · exact ⟨y,hy,Or.inr ⟨hc'.symm.trans hcol,hless.trans hv⟩⟩
  · exact hd x (mem_erase.2 ⟨he,hx⟩) hxn

end WideTableau

open Finset
open scoped Classical

namespace WideTableau

variable {α : Type*}

/-- Remove one independent kernel at a time. Every remaining cell losing the
current color also loses an out-neighbor, so its list stays large enough. -/
theorem kernel_list_color (E : Finset α) (row col rank : α → ℕ) :
    ∀ L : α → Finset ℕ, Ranked E row col rank →
    (∀ p ∈ E, (E.filter (Better row col rank p)).card < (L p).card) →
    ∃ f : α → ℕ, (∀ p ∈ E, f p ∈ L p) ∧
      ∀ p ∈ E, ∀ q ∈ E, p ≠ q → Conflict row col p q → f p ≠ f q := by
  induction E using Finset.strongInductionOn
  rename_i E ih
  intro L hRank hcap
  by_cases hempty : E = ∅
  · subst E
    exact ⟨fun _ => 0,by simp,by simp⟩
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hcap p hp))
  let S := E.filter (fun x => a ∈ L x)
  have hSE : S ⊆ E := filter_subset _ _
  have hpS : p ∈ S := mem_filter.2 ⟨hp,ha⟩
  obtain ⟨K,hKS,hind,hdom⟩ := stable_kernel S row col rank
    (fun p hp q hq hn hh => hRank p (hSE hp) q (hSE hq) hn hh)
  have hKne : K.Nonempty := by
    by_cases h : p ∈ K
    · exact ⟨p,h⟩
    obtain ⟨q,hq,_⟩ := hdom p hpS h
    exact ⟨q,hq⟩
  let D := E \ K
  have hDE : D ⊆ E := sdiff_subset
  have hDlt : D ⊂ E := sdiff_ssubset (hKS.trans hSE) hKne
  let L' := fun x => (L x).erase a
  have cap' (x : α) (hx : x ∈ D) :
      (D.filter (Better row col rank x)).card < (L' x).card := by
    have hc := hcap x (hDE hx)
    have hsub : D.filter (Better row col rank x) ⊆ E.filter (Better row col rank x) :=
      fun z hz => mem_filter.2 ⟨hDE (mem_filter.1 hz).1,(mem_filter.1 hz).2⟩
    by_cases hax : a ∈ L x
    · obtain ⟨z,hz,hb⟩ := hdom x (mem_filter.2 ⟨hDE hx,hax⟩) (mem_sdiff.1 hx).2
      have hstrict : D.filter (Better row col rank x) ⊂ E.filter (Better row col rank x) := by
        refine ⟨hsub,fun hback => ?_⟩
        have hzt := hback (mem_filter.2 ⟨hSE (hKS hz),hb⟩)
        exact (mem_sdiff.1 (mem_filter.1 hzt).1).2 hz
      have hlt := card_lt_card hstrict
      change _ < ((L x).erase a).card
      rw [card_erase_of_mem hax]
      omega
    · simpa [L',erase_eq_of_notMem hax] using lt_of_le_of_lt (card_le_card hsub) hc
  obtain ⟨g,hg,hproper⟩ := ih D hDlt L'
    (fun p hp q hq hn hh => hRank p (hDE hp) q (hDE hq) hn hh) cap'
  refine ⟨fun x => if x ∈ K then a else g x,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ K
    · simpa [h] using (mem_filter.1 (hKS h)).2
    · simpa [h] using (mem_erase.1 (hg x (mem_sdiff.2 ⟨hx,h⟩))).2
  · intro x hx y hy hn hconf
    by_cases hkx : x ∈ K <;> by_cases hky : y ∈ K
    · exact False.elim (hn (hind x hkx y hky hconf))
    · simpa [hkx,hky] using (mem_erase.1 (hg y (mem_sdiff.2 ⟨hy,hky⟩))).1.symm
    · simpa [hkx,hky] using (mem_erase.1 (hg x (mem_sdiff.2 ⟨hx,hkx⟩))).1
    · simpa [hkx,hky] using hproper x (mem_sdiff.2 ⟨hx,hkx⟩) y (mem_sdiff.2 ⟨hy,hky⟩) hn hconf

end WideTableau

open Finset
open scoped Classical

namespace WideTableau

def cells {r : ℕ} (l : Fin r → ℕ) : Finset (Fin r × ℕ) :=
  univ.biUnion fun i => (range (l i)).image (Prod.mk i)

@[simp] theorem mem_cells {r : ℕ} {l : Fin r → ℕ} {p : Fin r × ℕ} :
    p ∈ cells l ↔ p.2 < l p.1 := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.1 h
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hi
    exact mem_range.1 hj
  · intro h
    exact mem_biUnion.2 ⟨p.1,mem_univ _,mem_image.2 ⟨p.2,mem_range.2 h,rfl⟩⟩

/-- The out-neighbors' ranks inject into the row's possible entries with the
cell's own entry removed. Row neighbors rank above the cell and column
neighbors below it, so their two sets of ranks are disjoint. -/
theorem cell_capacity {r : ℕ} (l : Fin r → ℕ) (v : Fin r × ℕ → ℕ)
    (bounds : ∀ p ∈ cells l, v p ∈ Icc 1 (l p.1))
    (hr : Ranked (cells l) (fun p => p.1.val) Prod.snd v) (p : Fin r × ℕ)
    (hp : p ∈ cells l) :
    ((cells l).filter (Better (fun q => q.1.val) Prod.snd v p)).card < l p.1 := by
  let out := (cells l).filter (Better (fun q => q.1.val) Prod.snd v p)
  let available := (Icc 1 (l p.1)).erase (v p)
  have maps : Set.MapsTo v out available := by
    intro x hx
    obtain ⟨hxE,hbetter⟩ := mem_filter.1 hx
    obtain ⟨hrow,hlarge⟩ | ⟨_,hsmall⟩ := hbetter
    · have he : p.1 = x.1 := Fin.ext hrow
      exact mem_erase.2 ⟨hlarge.ne', he ▸ bounds x hxE⟩
    · exact mem_erase.2 ⟨hsmall.ne,mem_Icc.2 ⟨(mem_Icc.1 (bounds x hxE)).1,
        hsmall.le.trans (mem_Icc.1 (bounds p hp)).2⟩⟩
  have inv : Set.InjOn v out := by
    intro x hx y hy he
    obtain ⟨hxE,xb⟩ := mem_filter.1 hx
    obtain ⟨hyE,yb⟩ := mem_filter.1 hy
    by_contra hn
    apply hr x hxE y hyE hn _ he
    obtain ⟨xr,xl⟩ | ⟨xc,xs⟩ := xb <;> obtain ⟨yr,yl⟩ | ⟨yc,ys⟩ := yb
    · exact Or.inl (xr.symm.trans yr)
    · omega
    · omega
    · exact Or.inr (xc.symm.trans yc)
  have hcount := card_le_card_of_injOn v maps inv
  have havail : available.card = l p.1 - 1 := by
    unfold available
    rw [card_erase_of_mem (bounds p hp)]
    simp
  have hpos := (mem_Icc.1 (bounds p hp)).1.trans (mem_Icc.1 (bounds p hp)).2
  change out.card < _
  omega

/-- A Latin tableau admits any prescribed finite row lists of the right
sizes, with distinct entries in every column (Chow et al., Theorem 1). -/
theorem latin_list_tableau {r : ℕ} (l : Fin r → ℕ) (T : Fin r → ℕ → ℕ)
    (hrow : ∀ i, (range (l i)).image (T i) = Icc 1 (l i))
    (hcol : ∀ i i' j, i ≠ i' → j < l i → j < l i' → T i j ≠ T i' j)
    (L : Fin r → Finset ℕ) (hL : ∀ i, (L i).card = l i) :
    ∃ U : Fin r → ℕ → ℕ, (∀ i, (range (l i)).image (U i) = L i) ∧
      ∀ i i' j, i ≠ i' → j < l i → j < l i' → U i j ≠ U i' j := by
  let row := fun p : Fin r × ℕ => p.1.val
  let v := fun p : Fin r × ℕ => T p.1 p.2
  have bounds (p : Fin r × ℕ) (hp : p ∈ cells l) : v p ∈ Icc 1 (l p.1) :=
    hrow p.1 ▸ mem_image_of_mem (T p.1) (mem_range.2 (mem_cells.1 hp))
  have hr : Ranked (cells l) row Prod.snd v := by
    rintro ⟨i,j⟩ h ⟨i',j'⟩ h' hn hc hv
    obtain hr | hc := hc
    · have he : i = i' := Fin.ext hr
      subst i'
      have hi : Set.InjOn (T i) (range (l i)) :=
        injOn_of_card_image_eq (by rw [hrow i]; simp)
      have hd := hi (mem_range.2 (mem_cells.1 h)) (mem_range.2 (mem_cells.1 h')) hv
      exact hn (Prod.ext rfl hd)
    · change j = j' at hc
      subst j'
      exact hcol i i' j (fun he => hn (Prod.ext he rfl)) (mem_cells.1 h) (mem_cells.1 h') hv
  obtain ⟨f,hf,hgood⟩ := kernel_list_color (cells l) row Prod.snd v (fun p => L p.1) hr
    (fun p hp => hL p.1 ▸ cell_capacity l v bounds hr p hp)
  let U := fun i j => f (i,j)
  refine ⟨U,?_,?_⟩
  · intro i
    have hsub : (range (l i)).image (U i) ⊆ L i := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.1 hx
      exact hf (i,j) (mem_cells.2 (mem_range.1 hj))
    have hi : Set.InjOn (U i) (range (l i)) := by
      intro j hj k hk he
      by_contra hn
      exact hgood (i,j) (mem_cells.2 (mem_range.1 hj)) (i,k) (mem_cells.2 (mem_range.1 hk))
        (fun h => hn (congrArg Prod.snd h)) (Or.inl rfl) he
    exact eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hi,card_range,hL])
  · intro i i' j hn hj hj'
    exact hgood (i,j) (mem_cells.2 hj) (i',j) (mem_cells.2 hj')
      (fun h => hn (congrArg Prod.fst h)) (Or.inr rfl)

end WideTableau

open Finset
open scoped Classical

namespace WideTableau

variable {β : Type*} [Inhabited β] [DecidableEq β]

theorem enumerate_set (s : Finset β) :
    ∃ f : ℕ → β, (range s.card).image f = s := by
  let f := fun j : ℕ => s.toList[j]?.getD default
  refine ⟨f,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hx
    have hlen : j < s.toList.length := by simpa using mem_range.1 hj
    simpa [f,List.getElem?_eq_getElem hlen] using
      (Finset.mem_toList.1 (List.getElem_mem (l := s.toList) hlen))
  · intro hx
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
    exact mem_image.2 ⟨j,mem_range.2 (by simpa using hj),by simpa [f,List.getElem?_eq_getElem hj] using he⟩

/-- Extend an enumeration by adding the elements of the difference after
the previously enumerated set. -/
theorem extend_enumeration {B A : Finset β} (hs : B ⊆ A) (f : ℕ → β)
    (hf : (range B.card).image f = B) :
    ∃ g : ℕ → β, (∀ j < B.card, g j = f j) ∧ (range A.card).image g = A := by
  let D := A \ B
  obtain ⟨e,he⟩ := enumerate_set D
  have hc : D.card = A.card - B.card := card_sdiff_of_subset hs
  have hle := card_le_card hs
  let g := fun j => if j < B.card then f j else e (j - B.card)
  refine ⟨g,fun j hj => if_pos hj,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hx
    have hjA := mem_range.1 hj
    by_cases h : j < B.card
    · simpa [g,h] using hs (hf ▸ mem_image_of_mem f (mem_range.2 h))
    · have hD : e (j - B.card) ∈ D := he ▸ mem_image_of_mem e (mem_range.2 (by omega))
      simpa [g,h] using (mem_sdiff.1 hD).1
  · intro hx
    by_cases hb : x ∈ B
    · obtain ⟨j,hj,rfl⟩ := mem_image.1 (hf.symm ▸ hb)
      have h := mem_range.1 hj
      exact mem_image.2 ⟨j,mem_range.2 (h.trans_le hle),by simp [g,h]⟩
    · have hd : x ∈ D := mem_sdiff.2 ⟨hx,hb⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.1 (he.symm ▸ hd)
      have h := mem_range.1 hj
      exact mem_image.2 ⟨j + B.card,mem_range.2 (by omega),by simp [g]⟩

/-- A single enumeration realizes every set in a decreasing finite family
as an initial segment. This will give a common column order for all rows. -/
theorem nested_enumeration_succ (n : ℕ) :
    ∀ S : Fin (n+1) → Finset β, Antitone S →
      ∃ f : ℕ → β, ∀ i, (range (S i).card).image f = S i := by
  induction n with
  | zero =>
    intro S _
    obtain ⟨f,h⟩ := enumerate_set (S 0)
    exact ⟨f,fun i => (Fin.eq_zero i).symm ▸ h⟩
  | succ n ih =>
    intro S hS
    let tail := fun i : Fin (n+1) => S i.succ
    have ht : Antitone tail := fun _ _ h => hS (Fin.succ_le_succ_iff.2 h)
    obtain ⟨f,hf⟩ := ih tail ht
    obtain ⟨g,hg,hcover⟩ := extend_enumeration (hS (Fin.zero_le (0 : Fin (n+1)).succ)) f (hf 0)
    refine ⟨g,fun i => Fin.cases hcover (fun q => ?_) i⟩
    calc
      _ = (range (tail q).card).image f := by
        apply image_congr
        intro j hj
        exact hg j ((mem_range.1 hj).trans_le (card_le_card (ht (Fin.zero_le q))))
      _ = _ := hf q

theorem nested_enumeration {r : ℕ} (S : Fin r → Finset β) (hS : Antitone S) :
    ∃ f : ℕ → β, ∀ i, (range (S i).card).image f = S i := by
  cases r with
  | zero => exact ⟨fun _ => default,fun i => Fin.elim0 i⟩
  | succ n => exact nested_enumeration_succ n S hS

end WideTableau

open Finset
open scoped Classical

namespace WideTableau

theorem image_sum_columns {α β γ : Type*} [DecidableEq γ] (s : Finset α) (t : Finset β)
    (f : α → γ) (g : β → γ) :
    (s.disjSum t).image (Sum.elim f g) = s.image f ∪ t.image g := by
  ext x
  constructor
  · intro hx
    obtain ⟨(a|b),hz,rfl⟩ := mem_image.1 hx
    · exact mem_union_left _ (mem_image_of_mem f (inl_mem_disjSum.1 hz))
    · exact mem_union_right _ (mem_image_of_mem g (inr_mem_disjSum.1 hz))
  · intro hx
    obtain hs | ht := mem_union.1 hx
    · obtain ⟨a,ha,rfl⟩ := mem_image.1 hs
      exact mem_image.2 ⟨Sum.inl a,inl_mem_disjSum.2 ha,rfl⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.1 ht
      exact mem_image.2 ⟨Sum.inr b,inr_mem_disjSum.2 hb,rfl⟩

/-- Addition of Latin shapes. First prescribe disjoint row lists for the
two tableaux. Enumerating nested sets of tagged columns then aligns every
row in a single column order. -/
theorem add_tableaux {r : ℕ} (a b : Fin r → ℕ) (ha : Antitone a) (hb : Antitone b)
    (A B : Fin r → ℕ → ℕ)
    (hA : ∀ i, (range (a i)).image (A i) = Icc 1 (a i))
    (hAc : ∀ i i' j, i ≠ i' → j < a i → j < a i' → A i j ≠ A i' j)
    (hB : ∀ i, (range (b i)).image (B i) = Icc 1 (b i))
    (hBc : ∀ i i' j, i ≠ i' → j < b i → j < b i' → B i j ≠ B i' j) :
    ∃ T : Fin r → ℕ → ℕ, (∀ i, (range (a i + b i)).image (T i) = Icc 1 (a i + b i)) ∧
      ∀ i i' j, i ≠ i' → j < a i + b i → j < a i' + b i' → T i j ≠ T i' j := by
  let L := fun i => Icc (a i + 1) (a i + b i)
  have size (i) : (L i).card = b i := by simp [L,Nat.card_Icc]
  obtain ⟨V,hV,hVc⟩ := latin_list_tableau b B hB hBc L size
  let S := fun i => (range (a i)).disjSum (range (b i))
  have nested : Antitone S := fun _ _ h => disjSum_mono (range_mono (ha h)) (range_mono (hb h))
  have hsize (i) : (S i).card = a i + b i := by simp [S]
  obtain ⟨order,horder⟩ := nested_enumeration S nested
  let T := fun i j => Sum.elim (A i) (V i) (order j)
  have active (i j) (hj : j < a i + b i) : order j ∈ S i := by
    rw [← horder i]
    exact mem_image_of_mem _ (mem_range.2 ((hsize i).symm ▸ hj))
  refine ⟨T,?_,?_⟩
  · intro i
    calc
      _ = ((range (a i + b i)).image order).image (Sum.elim (A i) (V i)) := by simp only [image_image,Function.comp_def,T]
      _ = (S i).image (Sum.elim (A i) (V i)) := by rw [← hsize i,horder i]
      _ = _ := by
        change ((range (a i)).disjSum (range (b i))).image _ = _
        rw [image_sum_columns,hA i,hV i]
        ext x
        simp only [L,mem_union,mem_Icc]
        omega
  · intro i i' j hn hj hj'
    have h := active i j hj
    have h' := active i' j hj'
    cases he : order j with
    | inl k =>
      rw [he] at h h'
      simpa [T,he] using hAc i i' k hn (mem_range.1 (inl_mem_disjSum.1 h))
        (mem_range.1 (inl_mem_disjSum.1 h'))
    | inr k =>
      rw [he] at h h'
      simpa [T,he] using hVc i i' k hn (mem_range.1 (inr_mem_disjSum.1 h))
        (mem_range.1 (inr_mem_disjSum.1 h'))

end WideTableau

open Finset
open OMA.S_oeis_a070830
open scoped Classical

namespace WideTableau

def part (m : Multiset ℕ) (i : ℕ) : ℕ := ((m.sort (· ≥ ·))[i]?).getD 0

theorem antitone_part (m : Multiset ℕ) : Antitone (part m) := by
  intro i j hij
  let xs := m.sort (· ≥ ·)
  by_cases hj : j < xs.length
  · have hi := lt_of_le_of_lt hij hj
    obtain rfl | hlt := eq_or_lt_of_le hij
    · exact le_rfl
    have hs : xs.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    have h := List.pairwise_iff_getElem.1 hs i j hi hj hlt
    simpa only [part,← show xs = m.sort (· ≥ ·) from rfl,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using h
  · have he := List.getElem?_eq_none (Nat.le_of_not_gt hj)
    change xs[j]?.getD 0 ≤ xs[i]?.getD 0
    simp [he]

theorem sorted_witness {r : ℕ} (l : Fin r → ℕ) (hl : Antitone l) :
    (univ.val.map l).sort (· ≥ ·) = List.ofFn l := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · exact Multiset.pairwise_sort _ _
  · exact hl.sortedGE_ofFn.pairwise
  · apply Multiset.coe_eq_coe.1
    rw [Multiset.sort_eq,Fin.univ_val_map]

theorem ordered_shape (m : Multiset ℕ) :
    ∃ (r : ℕ) (l : Fin r → ℕ), Antitone l ∧ univ.val.map l = m ∧
      ∀ i, l i = part m i.val := by
  let xs := m.sort (· ≥ ·)
  let l := fun i : Fin xs.length => xs[i.val]
  have hpart (i : Fin xs.length) : l i = part m i.val := by
    change xs[i.val] = xs[i.val]?.getD 0
    rw [List.getElem?_eq_getElem i.isLt]
    rfl
  refine ⟨xs.length,l,fun i j h => ?_,?_,hpart⟩
  · rw [hpart i,hpart j]
    exact antitone_part m h
  · rw [Fin.univ_val_map,show List.ofFn l = xs from List.ofFn_getElem]
    exact Multiset.sort_eq _ _

/-- Sorting a Latin witness recovers its antitone row lengths. Missing rows
can therefore be padded with empty ones, or trailing rows can be dropped. -/
theorem latin_padded {m : Multiset ℕ} (hm : IsLatin m) (r : ℕ) :
    ∃ U : Fin r → ℕ → ℕ,
      (∀ i, (range (part m i.val)).image (U i) = Icc 1 (part m i.val)) ∧
      ∀ i i' j, i ≠ i' → j < part m i.val → j < part m i'.val → U i j ≠ U i' j := by
  obtain ⟨n,l,T,ha,hmap,hr,hc⟩ := hm
  have he : m.sort (· ≥ ·) = List.ofFn l := hmap ▸ sorted_witness l ha
  have hv (i : ℕ) (hi : i < n) : part m i = l ⟨i,hi⟩ := by
    have hlen : i < (List.ofFn l).length := by simpa using hi
    simp [part,he,List.getElem?_eq_getElem hlen]
  have hz (i : ℕ) (hi : ¬ i < n) : part m i = 0 := by
    have hlen : (List.ofFn l).length ≤ i := by simpa using Nat.le_of_not_gt hi
    simp [part,he,List.getElem?_eq_none hlen]
  let U := fun (i : Fin r) j => if h : i.val < n then T ⟨i.val,h⟩ j else 0
  refine ⟨U,?_,?_⟩
  · intro i
    by_cases hi : i.val < n
    · simpa [U,hi,hv _ hi] using hr ⟨i.val,hi⟩
    · simp [U,hi,hz _ hi]
  · intro i i' j hn hj hj'
    have hi : i.val < n := by by_contra h; rw [hz _ h] at hj; omega
    have hi' : i'.val < n := by by_contra h; rw [hz _ h] at hj'; omega
    rw [hv _ hi] at hj
    rw [hv _ hi'] at hj'
    simpa [U,hi,hi'] using hc ⟨i.val,hi⟩ ⟨i'.val,hi'⟩ j
      (fun he => hn (Fin.ext (congrArg (fun z : Fin n => z.val) he))) hj hj'

end WideTableau

open OMA.S_oeis_a070830
open OMA.R_oeis_a070830_R1
open Finset
open scoped Classical

namespace WideTableau

/-- Componentwise sums of Latin partitions are Latin, including summands
with different numbers of rows. This is Proposition 8 of Chow et al. -/
theorem latin_row_sum : H2 := by
  intro k d n a b p he hA hB
  change ∀ i, part p.parts i = part a.parts i + part b.parts i at he
  obtain ⟨r,l,hl,hp,hcanon⟩ := ordered_shape p.parts
  let al := fun i : Fin r => part a.parts i.val
  let bl := fun i : Fin r => part b.parts i.val
  obtain ⟨A,hAr,hAc⟩ := latin_padded hA r
  obtain ⟨B,hBr,hBc⟩ := latin_padded hB r
  obtain ⟨T,hr,hc⟩ := add_tableaux al bl
    (fun _ _ h => antitone_part _ h) (fun _ _ h => antitone_part _ h)
    A B hAr hAc hBr hBc
  have hlen (i : Fin r) : l i = al i + bl i := (hcanon i).trans (he i.val)
  refine ⟨r,l,T,hl,hp,fun i => ?_,fun i i' j hn hj hj' => ?_⟩
  · rw [hlen]
    exact hr i
  · exact hc i i' j hn (hlen i ▸ hj) (hlen i' ▸ hj')

end WideTableau

theorem OMA.solution : OMA.R_oeis_a070830_R1.H2 := WideTableau.latin_row_sum
