import OMAReductions.R_RiemannZetaValues_irrational_odd_R2_H2_R1
import Mathlib

/-! Euler enclosures for the series of every positive odd zeta argument above one. Credit: @romius -/

section

/- Complete monotonicity of the reciprocal powers used in the Euler transform. -/
namespace OddZetaGrid

def diff (a : ℕ → ℝ) (k : ℕ) : ℝ := a k - a (k+1)

def delta (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => a
  | j+1 => diff (delta a j)

def PositiveDifferences (a : ℕ → ℝ) : Prop := ∀ j k, 0 ≤ delta a j k

theorem delta_diff (a : ℕ → ℝ) (j : ℕ) : delta (diff a) j = delta a (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg diff ih

theorem delta_shift (a : ℕ → ℝ) (j k : ℕ) :
    delta (fun i => a (i+1)) j k = delta a j (k+1) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih => simp only [delta,diff,ih]

theorem delta_add (a b : ℕ → ℝ) (j k : ℕ) :
    delta (fun i => a i + b i) j k = delta a j k + delta b j k := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih => simp only [delta,diff,ih]; ring

theorem PositiveDifferences.diff_closed {a : ℕ → ℝ} (ha : PositiveDifferences a) :
    PositiveDifferences (diff a) := by
  intro j k
  rw [delta_diff]
  exact ha _ _

theorem PositiveDifferences.shift {a : ℕ → ℝ} (ha : PositiveDifferences a) :
    PositiveDifferences (fun k => a (k+1)) := by
  intro j k
  rw [delta_shift]
  exact ha _ _

theorem PositiveDifferences.mul {a b : ℕ → ℝ} (ha : PositiveDifferences a)
    (hb : PositiveDifferences b) : PositiveDifferences (fun k => a k * b k) := by
  intro j k
  induction j generalizing a b k with
  | zero => exact mul_nonneg (ha 0 k) (hb 0 k)
  | succ j ih =>
    rw [← delta_diff]
    have rule : diff (fun k => a k * b k) =
        fun k => diff a k * b k + a (k+1) * diff b k := by
      funext i
      simp only [diff]
      ring
    rw [rule]
    have both := delta_add (fun k => diff a k * b k) (fun k => a (k+1) * diff b k) j k
    rw [both]
    exact add_nonneg (ih ha.diff_closed hb k) (ih ha.shift hb.diff_closed k)

theorem reciprocal_differences (j k : ℕ) :
    delta (fun i => 1 / ((i:ℝ)+1)) j k =
      (j.factorial:ℝ) * (k.factorial:ℝ) / ((k+j+1).factorial:ℝ) := by
  induction j generalizing k with
  | zero =>
    simp [delta,Nat.factorial_succ]
    field_simp
  | succ j ih =>
    change delta _ j k - delta _ j (k+1) = _
    rw [ih,ih]
    rw [show k+1+j+1 = (k+j+1)+1 by omega, show k+(j+1)+1 = (k+j+1)+1 by omega]
    rw [Nat.factorial_succ (k+j+1),Nat.factorial_succ k,Nat.factorial_succ j]
    push_cast
    field_simp
    ring

noncomputable def term (s k : ℕ) : ℝ := 1 / ((k:ℝ)+1)^s

theorem term_positive_differences (s : ℕ) : PositiveDifferences (term s) := by
  have inv : PositiveDifferences (fun k : ℕ => 1 / ((k:ℝ)+1)) := by
    intro j k
    rw [reciprocal_differences]
    positivity
  induction s with
  | zero =>
    intro j k
    cases j with
    | zero => simp [term,delta]
    | succ j =>
      have hz : diff (term 0) = fun _ => 0 := by funext i; simp [diff,term]
      have hzero (n i : ℕ) : delta (fun _ => 0) n i = 0 := by
        induction n generalizing i <;> simp_all [delta,diff]
      rw [← delta_diff,hz,hzero]
  | succ s ih =>
    have h := ih.mul inv
    change PositiveDifferences (fun k : ℕ => 1 / ((k:ℝ)+1)^(s+1))
    simpa only [term,pow_succ,one_div,mul_inv_rev,mul_comm] using h

end OddZetaGrid

end

section

/- Geometrically convergent rational enclosures from Euler's alternating-series transformation. -/
namespace OddZetaGrid

def adj (prev : ℤ) : List ℤ → List ℤ
  | [] => [-prev]
  | w :: ws => (w-prev) :: adj w ws

def weights : ℕ → List ℤ
  | 0 => []
  | N+1 => adj (-(2^N)) (weights N)

noncomputable def dot : List ℤ → (ℕ → ℝ) → ℕ → ℝ
  | [], _, _ => 0
  | w :: ws, a, k => w * a k + dot ws a (k+1)

theorem dot_adj (ws : List ℤ) (prev : ℤ) (a : ℕ → ℝ) (k : ℕ) :
    dot (adj prev ws) a k = dot ws (diff a) k - prev * a k := by
  induction ws generalizing prev k with
  | nil => simp [adj,dot]
  | cons w ws ih => simp only [adj,dot,ih,Int.cast_sub,diff]; ring

noncomputable def eta (a : ℕ → ℝ) : ℝ := ∑' k : ℕ, (-1:ℝ)^k * a k

theorem eta_diff (a : ℕ → ℝ) (hs : Summable a) : eta (diff a) = 2*eta a - a 0 := by
  have shift := (summable_nat_add_iff (f:=a) 1).mpr hs
  have h := hs.alternating.tsum_eq_zero_add
  simp only [pow_zero,one_mul,pow_succ,mul_neg_one,neg_mul,tsum_neg] at h
  have sub : (fun k : ℕ => (-1:ℝ)^k * diff a k) =
      fun k => (-1:ℝ)^k*a k - (-1:ℝ)^k*a (k+1) := by
    funext k
    simp [diff,mul_sub]
  rw [eta,sub,hs.alternating.tsum_sub shift.alternating]
  unfold eta
  linarith

theorem euler_enclosure (N : ℕ) {a : ℕ → ℝ} (ha : PositiveDifferences a) (hs : Summable a) :
    dot (weights N) a 0 ≤ 2^N * eta a ∧ 2^N * eta a ≤ dot (weights N) a 0 + a 0 := by
  induction N generalizing a with
  | zero =>
    have hmono : Antitone a := antitone_nat_of_succ_le fun i => by
      have h := ha 1 i
      change 0 ≤ a i - a (i+1) at h
      linarith
    have hl := hmono.alternating_series_le_tendsto hs.tendsto_alternating_series_tsum 0
    have hu := hmono.tendsto_le_alternating_series hs.tendsto_alternating_series_tsum 0
    simpa [weights,dot,eta] using And.intro hl hu
  | succ N ih =>
    have sd := hs.sub ((summable_nat_add_iff (f:=a) 1).mpr hs)
    obtain ⟨hl,hu⟩ := ih ha.diff_closed (show Summable (diff a) from sd)
    rw [eta_diff a hs] at hl hu
    simp only [weights,dot_adj,Int.cast_neg,Int.cast_pow,Int.cast_ofNat,pow_succ,diff] at *
    have h1 := ha 0 1
    change 0 ≤ a 1 at h1
    constructor <;> nlinarith only [hl,hu,h1]

theorem term_summable {s : ℕ} (hs : 2 ≤ s) : Summable (term s) := by
  change Summable (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)^s)
  simpa using (summable_nat_add_iff (f:=fun k : ℕ => (1:ℝ)/(k:ℝ)^s) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by omega))

noncomputable def zsum (s : ℕ) : ℝ := ∑' k : ℕ, term s k

theorem eta_to_zeta {s : ℕ} (hs : 2 ≤ s) :
    (2:ℝ)^s * eta (term s) = (2^s - 2) * zsum s := by
  have ht := term_summable hs
  have ie : Function.Injective (fun k : ℕ => 2*k) := by intro x y he; dsimp at he; omega
  have io : Function.Injective (fun k : ℕ => 2*k+1) := by intro x y he; dsimp at he; omega
  have he := tsum_even_add_odd (f:=term s) (ht.comp_injective ie) (ht.comp_injective io)
  have he' := tsum_even_add_odd (f:=fun k : ℕ => (-1:ℝ)^k * term s k)
    (ht.alternating.comp_injective ie) (ht.alternating.comp_injective io)
  simp only [pow_add,pow_mul,neg_one_sq,one_pow,pow_one,one_mul,mul_neg_one,neg_one_mul,tsum_neg] at he'
  have odd (k : ℕ) : term s (2*k+1) = ((2:ℝ)^s)⁻¹ * term s k := by
    simp only [term,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [show (2:ℝ)*k+1+1=2*((k:ℝ)+1) by ring,mul_pow]
    simp [one_div,mul_comm]
  have hsodd : (∑' k : ℕ, term s (2*k+1)) = ((2:ℝ)^s)⁻¹ * zsum s := by
    simp_rw [odd]
    exact tsum_mul_left
  change _ = zsum s at he
  change _ = eta (term s) at he'
  let O := ∑' k : ℕ, term s (2*k+1)
  have ho : (2:ℝ)^s * O = zsum s := by
    dsimp [O]
    rw [hsodd,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have ee : eta (term s) = zsum s - 2*O := by dsimp [O]; linarith only [he,he']
  rw [ee]
  nlinarith only [ho]

end OddZetaGrid

end

section

/- A rational Euler numerator using iterated differences of the original power terms. -/
open Finset
namespace OddZetaGrid

def qdiff (f : ℕ → ℚ) (k : ℕ) : ℚ := f k - f (k+1)

def numerator (s N : ℕ) : ℚ :=
  ∑ j ∈ range N, (2:ℚ)^(N-(j+1)) * ((qdiff^[j]) (fun k : ℕ => 1/((k:ℚ)+1)^s)) 0

def factor (s N : ℕ) : ℚ := (2:ℚ)^N * (1 - 2/(2:ℚ)^s)

theorem iter_cast (f : ℕ → ℚ) (j k : ℕ) :
    ((((qdiff^[j]) f) k : ℚ):ℝ) = delta (fun i => (f i:ℝ)) j k := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [qdiff,Rat.cast_sub,ih,delta,diff]

theorem dot_sum (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    dot (weights N) a k = ∑ j ∈ range N, (2:ℝ)^(N-(j+1)) * delta a j k := by
  induction N generalizing a with
  | zero => simp [weights,dot]
  | succ N ih =>
    rw [weights,dot_adj,ih,Finset.sum_range_succ']
    have sums : (∑ j ∈ range N, (2:ℝ)^(N-(j+1))*delta (diff a) j k) =
        ∑ j ∈ range N, (2:ℝ)^(N+1-(j+1+1))*delta a (j+1) k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [delta_diff,show N+1-(i+1+1)=N-(i+1) by omega]
    rw [sums]
    simp [delta]

theorem numerator_cast (s N : ℕ) : (numerator s N:ℝ) = dot (weights N) (term s) 0 := by
  rw [dot_sum]
  simp only [numerator,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,iter_cast]
  congr 1
  funext j
  change (2:ℝ)^(N-(j+1)) * delta (fun i : ℕ => (((1 / ((i:ℚ)+1)^s):ℚ):ℝ)) j 0 = _
  have funEq : (fun i : ℕ => (((1 / ((i:ℚ)+1)^s):ℚ):ℝ)) = term s := by
    funext i
    simp [term]
  rw [funEq]

theorem factor_pos {s : ℕ} (hs : 2 ≤ s) (N : ℕ) : 0 < factor s N := by
  have high : (2:ℚ)^2 ≤ 2^s := pow_le_pow_right₀ (by norm_num) hs
  have h : (2:ℚ) / 2^s < 1 := (div_lt_one (by positivity)).mpr (by norm_num at high; linarith)
  exact mul_pos (by positivity) (sub_pos.mpr h)

theorem euler_rational_enclosure {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    (numerator s N:ℝ) ≤ (factor s N:ℝ)*zsum s ∧
    (factor s N:ℝ)*zsum s ≤ (numerator s N:ℝ) + 1 := by
  obtain ⟨hl,hu⟩ := euler_enclosure N (term_positive_differences s) (term_summable hs)
  rw [show term s 0=1 by simp [term]] at hu
  rw [numerator_cast]
  have relation : eta (term s) = (1-2/(2:ℝ)^s)*zsum s := by
    have e := eta_to_zeta hs
    field_simp
    linarith only [e]
  simp only [factor,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_one,Rat.cast_div]
  rw [relation] at hl hu
  constructor <;> linarith only [hl,hu]

end OddZetaGrid

end

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R2_H2_R1.H1 := by
  intro n hn N
  exact OddZetaGrid.euler_rational_enclosure (s:=2*n+1) (by omega) N
