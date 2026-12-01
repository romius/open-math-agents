import OMAReductions.R_mo_337565_R1
import Mathlib

/-! The denominator-one slice of the squarefree weighted Jacobi sum. Credit: @romius -/


section

open OMA.S_mo_337565

namespace WeightedJacobi

theorem euler_polynomial (t : ℝ) :
    (1 + 2 * t) * (1 - t) ^ 2 = 1 - 3 * t ^ 2 + 2 * t ^ 3 := by ring

theorem eulerFactor_pos (p : Nat.Primes) : 0 < eulerFactor p := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have h : 0 < 1 - 1 / (p.val : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)
  unfold eulerFactor
  positivity

theorem eulerFactor_difference (p : Nat.Primes) :
    eulerFactor p - 1 = -(3 - 2 / (p.val : ℝ)) * (1 / (p.val : ℝ)) ^ 2 := by
  unfold eulerFactor
  ring

theorem eulerFactor_bound (p : Nat.Primes) :
    ‖eulerFactor p - 1‖ ≤ 3 * (1 / (p.val : ℝ) ^ 2) := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have ha : 0 ≤ 2 / (p.val : ℝ) := by positivity
  have hb : 2 / (p.val : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [eulerFactor_difference, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (by linarith : 0 ≤ 3 - 2 / (p.val : ℝ)), abs_of_nonneg (sq_nonneg _),
    one_div_pow]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem summable_eulerFactor_difference :
    Summable (fun p : Nat.Primes => eulerFactor p - 1) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  exact ((h.comp_injective (Subtype.val_injective : Function.Injective
    (Subtype.val : Nat.Primes → ℕ))).mul_left 3).of_norm_bounded eulerFactor_bound

theorem summable_log_eulerFactor : Summable (fun p : Nat.Primes => Real.log (eulerFactor p)) := by
  simpa only [add_sub_cancel] using
    Real.summable_log_one_add_of_summable summable_eulerFactor_difference

theorem eulerFactor_multipliable : Multipliable eulerFactor :=
  Real.multipliable_of_summable_log eulerFactor_pos summable_log_eulerFactor

theorem leadingConstant_pos : 0 < leadingConstant := by
  rw [leadingConstant, ← Real.rexp_tsum_eq_tprod eulerFactor_pos summable_log_eulerFactor]
  exact Real.exp_pos _

end WeightedJacobi

end

section

open OMA.S_mo_337565 Finset

namespace WeightedJacobi

noncomputable def axisWeight (m : ℕ) : ℝ :=
  if Squarefree m then (2 : ℝ) ^ m.primeFactors.card else 0

theorem term_one (m : ℕ) : term m 1 = axisWeight m := by
  simp [term, axisWeight]

noncomputable def region (X : ℝ) (P : ℕ → ℕ → Prop) : ℝ := by
  classical
  exact ∑ m ∈ Icc 1 ⌊X⌋₊, ∑ n ∈ Icc 1 (⌊X⌋₊ / m), if P m n then term m n else 0

theorem split_regions (X : ℝ) (Z : ℕ) (hZ : 1 ≤ Z) :
    weightedSum X =
      region X (fun _ n => n = 1) +
      region X (fun _ n => n ≤ Z ∧ n ≠ 1) +
      region X (fun m n => m ≤ Z ∧ Z < n) +
      region X (fun m n => Z < m ∧ Z < n) := by
  classical
  unfold weightedSum region
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases hn1 : n = 1
  · subst n
    have hz0 : Z ≠ 0 := by omega
    simp [hz0]
  · by_cases hnZ : n ≤ Z
    · simp [hn1, hnZ, not_lt.mpr hnZ]
    · have hZn : Z < n := by omega
      by_cases hmZ : m ≤ Z <;> simp [hn1, hnZ, hZn, hmZ, lt_of_not_ge]

theorem axis_eq (X : ℝ) :
    region X (fun _ n => n = 1) = ∑ m ∈ Icc 1 ⌊X⌋₊, axisWeight m := by
  classical
  unfold region
  apply sum_congr rfl
  intro m hm
  obtain ⟨hm1,hmX⟩ := mem_Icc.mp hm
  have hCut : 1 ≤ ⌊X⌋₊ / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hmX)
  rw [Finset.sum_eq_single 1]
  · simp [term_one]
  · intro b _ hb
    simp [hb]
  · intro h
    exact (h (mem_Icc.mpr ⟨le_rfl, hCut⟩)).elim

theorem truncation_cost (K w : ℝ) (hK : 0 < K) (hw : K < w) : w ≤ w ^ 2 / K := by
  rw [le_div_iff₀ hK, pow_two]
  exact mul_le_mul_of_nonneg_left hw.le (by linarith)

end WeightedJacobi

end

section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace WeightedJacobi

/-- The nonnegative integer coefficients of the denominator-one slice. -/
noncomputable def axisCoefficient : ArithmeticFunction ℤ :=
  (moebius.pmul moebius).pmul (σ 0 : ArithmeticFunction ℕ)

noncomputable def residual : ArithmeticFunction ℤ := (axisCoefficient * μ) * μ

theorem axisCoefficient_mult : axisCoefficient.IsMultiplicative :=
  (isMultiplicative_moebius.pmul isMultiplicative_moebius).pmul isMultiplicative_sigma.natCast

theorem residual_mult : residual.IsMultiplicative :=
  (axisCoefficient_mult.mul isMultiplicative_moebius).mul isMultiplicative_moebius

theorem divisor_count_squarefree {m : ℕ} (hm : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  rw [Nat.card_divisors hm.ne_zero]
  calc ∏ p ∈ m.primeFactors, (m.factorization p + 1) =
        ∏ _p ∈ m.primeFactors, (2 : ℕ) := by
          refine prod_congr rfl fun p hp => ?_
          rw [Nat.factorization_eq_one_of_squarefree hm (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp)]
      _ = _ := by simp

theorem axisCoefficient_value (m : ℕ) :
    axisCoefficient m = if Squarefree m then (2 : ℤ) ^ m.primeFactors.card else 0 := by
  simp only [axisCoefficient, pmul_apply, ← pow_two, natCoe_apply, sigma_zero_apply,
    moebius_sq]
  split_ifs with h
  · simp [divisor_count_squarefree h]
  · simp

theorem axisCoefficient_factorization :
    residual * (ζ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ) = axisCoefficient := by
  simp [residual, mul_assoc]

theorem sum_residual_divisors (m : ℕ) :
    (∑ d ∈ m.divisors, ∑ e ∈ d.divisors, residual e) = axisCoefficient m := by
  simpa only [coe_mul_zeta_apply] using congrArg (fun f : ArithmeticFunction ℤ => f m)
    axisCoefficient_factorization

theorem moebius_prime_difference (f : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * μ) (p ^ (k + 1)) = f (p ^ (k + 1)) - f (p ^ k) := by
  have H (j : ℕ) : ∑ i ∈ range (j + 1), (f * μ) (p ^ i) = f (p ^ j) := by
    have hg : (f * μ) * (ζ : ArithmeticFunction ℤ) = f := by simp [mul_assoc]
    simpa only [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp] using
      congrArg (fun g : ArithmeticFunction ℤ => g (p ^ j)) hg
  have hn := H (k + 1)
  rw [sum_range_succ, H k] at hn
  linarith

theorem residual_second_difference {p : ℕ} (hp : p.Prime) (k : ℕ) :
    residual (p ^ (k+2)) =
      axisCoefficient (p ^ (k+2)) - 2 * axisCoefficient (p ^ (k+1)) + axisCoefficient (p ^ k) := by
  unfold residual
  rw [moebius_prime_difference _ hp (k+1), moebius_prime_difference _ hp (k+1),
    moebius_prime_difference _ hp k]
  ring

theorem axisCoefficient_prime (p : ℕ) (hp : p.Prime) : axisCoefficient p = 2 := by
  simp [axisCoefficient_value, hp.squarefree, hp.primeFactors]

theorem axisCoefficient_prime_pow_large (p : ℕ) (hp : p.Prime) (k : ℕ) :
    axisCoefficient (p ^ (k+2)) = 0 := by
  simp [axisCoefficient_value, Nat.squarefree_pow_iff hp.ne_one (by omega : k+2 ≠ 0)]

theorem residual_prime (p : ℕ) (hp : p.Prime) : residual p = 0 := by
  have hs := moebius_prime_difference (axisCoefficient * μ) hp 0
  have ht := moebius_prime_difference axisCoefficient hp 0
  simp only [Nat.zero_add, pow_one, pow_zero, axisCoefficient_prime p hp,
    axisCoefficient_mult.map_one, (axisCoefficient_mult.mul isMultiplicative_moebius).map_one] at hs ht
  unfold residual
  linarith

theorem residual_square (p : ℕ) (hp : p.Prime) : residual (p^2) = -3 := by
  simpa [axisCoefficient_prime p hp, axisCoefficient_prime_pow_large p hp 0,
    axisCoefficient_mult.map_one] using residual_second_difference hp 0

theorem residual_cube (p : ℕ) (hp : p.Prime) : residual (p^3) = 2 := by
  simpa [axisCoefficient_prime p hp, axisCoefficient_prime_pow_large p hp 0,
    axisCoefficient_prime_pow_large p hp 1] using residual_second_difference hp 1

theorem residual_higher (p : ℕ) (hp : p.Prime) (k : ℕ) : residual (p^(k+4)) = 0 := by
  rw [show k+4 = (k+2)+2 by omega, residual_second_difference hp]
  simp [axisCoefficient_prime_pow_large, hp, Nat.add_assoc]

end WeightedJacobi

end

section

open Finset

namespace WeightedJacobi

def prefixSum (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ b ∈ Icc 1 N, f b

def kernel (f : ℕ → ℝ) (T a b : ℕ) : ℝ := if a*b ≤ T then f a * f b else 0

def hyperbola (f : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 T, ∑ b ∈ Icc 1 T, kernel f T a b

private theorem restrict_sum (g : ℕ → ℝ) {u T : ℕ} (hu : u ≤ T) :
    (∑ a ∈ Icc 1 T, if a ≤ u then g a else 0) = ∑ a ∈ Icc 1 u, g a := by
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_Icc]
  omega

theorem hyperbola_row (f : ℕ → ℝ) (T a : ℕ) (ha : 0 < a) :
    (∑ b ∈ Icc 1 T, kernel f T a b) = f a * prefixSum f (T/a) := by
  simp only [kernel, prefixSum, mul_sum, Nat.mul_comm a,
    ← Nat.le_div_iff_mul_le ha]
  exact restrict_sum _ (Nat.div_le_self _ _)

private def halfKernel (f : ℕ → ℝ) (T a b : ℕ) : ℝ :=
  if a ≤ T.sqrt then kernel f T a b else 0

private def boxKernel (f : ℕ → ℝ) (T a b : ℕ) : ℝ :=
  if a ≤ T.sqrt then if b ≤ T.sqrt then f a * f b else 0 else 0

private theorem kernel_split (f : ℕ → ℝ) (T a b : ℕ) :
    kernel f T a b = halfKernel f T a b + halfKernel f T b a - boxKernel f T a b := by
  have symmetry : kernel f T b a = kernel f T a b := by
    simp [kernel, Nat.mul_comm b a, mul_comm (f b)]
  by_cases ha : a ≤ T.sqrt <;> by_cases hb : b ≤ T.sqrt
  · have hab : a*b ≤ T := (Nat.mul_le_mul ha hb).trans (Nat.sqrt_le T)
    simp [halfKernel, boxKernel, ha, hb, kernel, hab, Nat.mul_comm b a, mul_comm (f b)]
  · simp [halfKernel, boxKernel, ha, hb]
  · simp [halfKernel, boxKernel, symmetry, ha, hb]
  · have hab : T < a*b := (Nat.lt_succ_sqrt T).trans_le
      (Nat.mul_le_mul (by omega : T.sqrt.succ ≤ a) (by omega : T.sqrt.succ ≤ b))
    simp [halfKernel, boxKernel, ha, hb, kernel, not_le.mpr hab]

private theorem half_sum (f : ℕ → ℝ) (T : ℕ) :
    (∑ a ∈ Icc 1 T, ∑ b ∈ Icc 1 T, halfKernel f T a b) =
      ∑ a ∈ Icc 1 T.sqrt, f a * prefixSum f (T/a) := by
  trans ∑ a ∈ Icc 1 T, if a ≤ T.sqrt then f a * prefixSum f (T/a) else 0
  · apply sum_congr rfl
    intro a ha
    by_cases h : a ≤ T.sqrt
    · simpa only [halfKernel, if_pos h] using hyperbola_row f T a (mem_Icc.mp ha).1
    · simp [halfKernel,h]
  · exact restrict_sum _ (Nat.sqrt_le_self T)

private theorem square_sum (f : ℕ → ℝ) (T : ℕ) :
    (∑ a ∈ Icc 1 T, ∑ b ∈ Icc 1 T, boxKernel f T a b) = (prefixSum f T.sqrt)^2 := by
  trans ∑ a ∈ Icc 1 T, if a ≤ T.sqrt then f a * prefixSum f T.sqrt else 0
  · apply sum_congr rfl
    intro a _
    by_cases h : a ≤ T.sqrt
    · simp only [boxKernel, if_pos h, prefixSum, mul_sum]
      exact restrict_sum _ (Nat.sqrt_le_self T)
    · simp [boxKernel,h]
  · rw [restrict_sum _ (Nat.sqrt_le_self T), ← sum_mul]
    simp [prefixSum, pow_two]

theorem hyperbola_identity (f : ℕ → ℝ) (T : ℕ) :
    hyperbola f T =
      2 * (∑ a ∈ Icc 1 T.sqrt, f a * prefixSum f (T/a)) - (prefixSum f T.sqrt)^2 := by
  unfold hyperbola
  simp only [kernel_split, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (s := Icc 1 T) (t := Icc 1 T) (f := fun a b => halfKernel f T b a)]
  rw [half_sum, square_sum]
  ring

theorem prefix_abs_trivial (f : ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) (N : ℕ) :
    |prefixSum f N| ≤ N := by
  unfold prefixSum
  calc |∑ a ∈ Icc 1 N, f a| ≤ ∑ a ∈ Icc 1 N, |f a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun a _ => hf a
    _ = _ := by simp

theorem twisted_divisor_bound (f : ℕ → ℝ) (q : ℝ) (hsize : ∀ a, |f a| ≤ 1)
    (hpartial : ∀ N, |prefixSum f N| ≤ q) (T : ℕ) :
    |hyperbola f T| ≤ 3*q*T.sqrt := by
  have hq : 0 ≤ q := (abs_nonneg _).trans (hpartial 0)
  have h1 : |∑ a ∈ Icc 1 T.sqrt, f a * prefixSum f (T/a)| ≤ (T.sqrt : ℝ) * q := by
    calc _ ≤ ∑ a ∈ Icc 1 T.sqrt, |f a * prefixSum f (T/a)| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ _a ∈ Icc 1 T.sqrt, q := by
           refine sum_le_sum fun a _ => ?_
           rw [abs_mul]
           simpa using mul_le_mul (hsize a) (hpartial (T/a)) (abs_nonneg _) zero_le_one
         _ = _ := by simp
  have h2 : |(prefixSum f T.sqrt)^2| ≤ q * (T.sqrt : ℝ) := by
    rw [abs_pow, pow_two]
    exact mul_le_mul (hpartial _) (prefix_abs_trivial f hsize _) (abs_nonneg _) hq
  rw [hyperbola_identity]
  calc _ ≤ |2 * (∑ a ∈ Icc 1 T.sqrt, f a * prefixSum f (T/a))| + |(prefixSum f T.sqrt)^2| :=
          abs_sub _ _
       _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; nlinarith

end WeightedJacobi

end

section

open Finset Nat
open scoped BigOperators

namespace WeightedJacobi

theorem jacobi_congr {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym (a : ℤ) n = jacobiSym (b : ℤ) n := by
  apply jacobiSym.mod_left'
  exact_mod_cast (show a % n = b % n from h)

theorem exists_negative_jacobi {n : ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) :
    ∃ b : ℕ, b.Coprime n ∧ jacobiSym (b : ℤ) n = -1 := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdiv : p ∣ n := Nat.minFac_dvd n
  let q := n / p
  have hpq : p*q = n := Nat.mul_div_cancel' hpdiv
  have hcop : p.Coprime q := Nat.coprime_of_squarefree_mul (hpq ▸ hs)
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hpq; omega
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpdiv
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpdiv)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by simpa only [ZMod.ringChar_zmod_n] using hp2)
  have hj : jacobiSym (x.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hx
  obtain ⟨b,hbp,hbq⟩ := Nat.chineseRemainder hcop x.val 1
  have hb : jacobiSym (b : ℤ) n = -1 := by
    rw [← hpq, jacobiSym.mul_right' _ hp.ne_zero hq0, jacobi_congr hbp,
      jacobi_congr hbq, hj]
    simp
  refine ⟨b, ?_, hb⟩
  by_contra hbc
  have heq : jacobiSym (b : ℤ) n = 0 := jacobiSym.eq_zero_iff.mpr ⟨by omega, by
    simpa [Nat.Coprime] using hbc⟩
  omega

def residueJacobi (n : ℕ) (x : ZMod n) : ℤ := jacobiSym (x.val : ℤ) n

theorem residueJacobi_nat (n a : ℕ) : residueJacobi n (a : ZMod n) = jacobiSym (a : ℤ) n := by
  simp only [residueJacobi,ZMod.val_natCast]
  exact jacobi_congr (Nat.mod_modEq a n)

theorem residueJacobi_mul (n : ℕ) (a b : ZMod n) :
    residueJacobi n (a*b) = residueJacobi n a * residueJacobi n b := by
  rw [residueJacobi, ZMod.val_mul, jacobi_congr (Nat.mod_modEq (a.val*b.val) n),
    Nat.cast_mul, jacobiSym.mul_left]
  rfl

theorem residueJacobi_sum {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) :
    ∑ x : ZMod n, residueJacobi n x = 0 := by
  obtain ⟨b,hcop,hb⟩ := exists_negative_jacobi hn ho hs
  let u := ZMod.unitOfCoprime b hcop
  have hz : residueJacobi n (u : ZMod n) = -1 := by
    simpa only [u,ZMod.coe_unitOfCoprime,residueJacobi_nat] using hb
  have he := u.mulLeft_bijective.sum_comp (residueJacobi n)
  change (∑ x : ZMod n, residueJacobi n ((u : ZMod n) * x)) = _ at he
  simp only [residueJacobi_mul, ← mul_sum, hz] at he
  linarith

end WeightedJacobi

end

section

open Finset Nat

namespace WeightedJacobi

theorem range_cast_zmod_sum {n : ℕ} [NeZero n] (F : ZMod n → ℝ) :
    (∑ i ∈ range n, F (i : ZMod n)) = ∑ x : ZMod n, F x := by
  apply sum_bij (s := range n) (t := (univ : Finset (ZMod n)))
    (fun (i : ℕ) _ => (i : ZMod n))
  · simp
  · intro a ha b hb he
    have H := congrArg ZMod.val he
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] using H
  · intro x _
    exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val _⟩
  · intros; rfl

theorem periodic_sum_mod (g : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (hper : ∀ k, g (q+k) = g k) (h0 : ∑ k ∈ range q, g k = 0) (N : ℕ) :
    (∑ k ∈ range N, g k) = ∑ k ∈ range (N%q), g k := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < q
    · simp [Nat.mod_eq_of_lt hN]
    · have hdec : q+(N-q) = N := by omega
      have hlt : N-q < N := by omega
      calc (∑ k ∈ range N, g k) = ∑ k ∈ range (q+(N-q)), g k := by rw [hdec]
           _ = ∑ k ∈ range (N-q), g k := by simp [sum_range_add,h0,hper]
           _ = ∑ k ∈ range ((N-q)%q), g k := ih _ hlt
           _ = ∑ k ∈ range (N%q), g k := by
             have hh := Nat.add_mod_left q (N-q)
             rw [hdec] at hh
             rw [hh]

theorem prefixSum_range (f : ℕ → ℝ) (N : ℕ) :
    prefixSum f N = ∑ i ∈ range N, f (1+i) := by
  rw [prefixSum, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp

def jacobiReal (n a : ℕ) : ℝ := (jacobiSym (a : ℤ) n : ℝ)

theorem jacobiReal_abs (n a : ℕ) : |jacobiReal n a| ≤ 1 := by
  rcases jacobiSym.trichotomy (a : ℤ) n with h|h|h <;> norm_num [jacobiReal, h]

theorem jacobiReal_period (n a : ℕ) : jacobiReal n (n+a) = jacobiReal n a := by
  unfold jacobiReal
  rw [jacobi_congr (show n+a ≡ a [MOD n] from Nat.add_mod_left n a)]

theorem jacobi_block_sum {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) :
    ∑ i ∈ range n, jacobiReal n (1+i) = 0 := by
  let F : ZMod n → ℝ := fun x => (residueJacobi n x : ℝ)
  have hc : ∑ x : ZMod n, F x = 0 := by
    dsimp only [F]
    exact_mod_cast residueJacobi_sum hn ho hs
  calc _ = ∑ i ∈ range n, F ((i : ZMod n)+1) := by
          apply sum_congr rfl
          intro i _
          dsimp only [F, jacobiReal]
          rw [← residueJacobi_nat, Nat.cast_add, Nat.cast_one, add_comm]
       _ = ∑ x : ZMod n, F (x+1) := range_cast_zmod_sum (fun x => F (x+1))
       _ = ∑ x : ZMod n, F x := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) F
       _ = 0 := hc

theorem jacobi_partial_bound {n : ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (N : ℕ) :
    |prefixSum (jacobiReal n) N| ≤ n := by
  let : NeZero n := ⟨by omega⟩
  have hp (k : ℕ) : jacobiReal n (1+(n+k)) = jacobiReal n (1+k) := by
    rw [show 1+(n+k)=n+(1+k) by omega, jacobiReal_period]
  rw [prefixSum_range, periodic_sum_mod (fun k => jacobiReal n (1+k)) (by omega : 0<n)
    hp (jacobi_block_sum hn ho hs)]
  calc |∑ k ∈ range (N%n), jacobiReal n (1+k)| ≤ ∑ k ∈ range (N%n), |jacobiReal n (1+k)| :=
          abs_sum_le_sum_abs _ _
       _ ≤ ∑ _k ∈ range (N%n), (1:ℝ) := sum_le_sum fun k _ => jacobiReal_abs _ _
       _ ≤ _ := by simp; exact_mod_cast (Nat.mod_lt N (by omega : 0<n)).le

theorem jacobi_divisor_hyperbola {n : ℕ} (hn : 1 < n) (ho : Odd n) (hs : Squarefree n) (T : ℕ) :
    |hyperbola (jacobiReal n) T| ≤ 3*(n:ℝ)*T.sqrt :=
  twisted_divisor_bound _ _ (jacobiReal_abs n) (jacobi_partial_bound hn ho hs) T

end WeightedJacobi

end

section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace WeightedJacobi

theorem jacobiReal_mul (n a b : ℕ) :
    jacobiReal n (a*b) = jacobiReal n a * jacobiReal n b := by
  simp only [jacobiReal, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]

noncomputable def twist (n : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℝ :=
  ⟨fun k => (f k : ℝ) * jacobiReal n k, by simp⟩

theorem twist_mul (n : ℕ) (f g : ArithmeticFunction ℤ) :
    twist n (f*g) = twist n f * twist n g := by
  ext k
  change (((f*g) k : ℤ) : ℝ) * jacobiReal n k = _
  rw [mul_apply, Int.cast_sum, sum_mul, mul_apply]
  refine sum_congr rfl fun u hu => ?_
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hu).1
  rw [← hprod, jacobiReal_mul, Int.cast_mul]
  change ((f u.1 : ℝ)*(g u.2 : ℝ)) * _ =
    ((f u.1 : ℝ)*jacobiReal n u.1) * ((g u.2 : ℝ)*jacobiReal n u.2)
  ring

theorem positive_interval (T : ℕ) : Ioc 0 T = Icc 1 T := by
  ext i
  simp only [mem_Ioc, mem_Icc]
  omega

theorem twist_zeta_value (n k : ℕ) (hk : k ≠ 0) :
    twist n (ζ : ArithmeticFunction ℤ) k = jacobiReal n k := by
  simp [twist, hk]

theorem twisted_zeta_square (n T : ℕ) :
    (∑ k ∈ Ioc 0 T, twist n ((ζ : ArithmeticFunction ℤ)*ζ) k) =
      hyperbola (jacobiReal n) T := by
  rw [twist_mul,sum_Ioc_mul_eq_sum_prod_filter, sum_filter, sum_product, positive_interval]
  unfold hyperbola
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have ha0 : a ≠ 0 := by have := (mem_Icc.mp ha).1; omega
  have hb0 : b ≠ 0 := by have := (mem_Icc.mp hb).1; omega
  simp [kernel, twist_zeta_value _ _ ha0, twist_zeta_value _ _ hb0]

theorem axis_twist_identity (n T : ℕ) :
    (∑ k ∈ Ioc 0 T, (axisCoefficient k : ℝ)*jacobiReal n k) =
      ∑ d ∈ Ioc 0 T, (residual d : ℝ)*jacobiReal n d*hyperbola (jacobiReal n) (T/d) := by
  change (∑ k ∈ Ioc 0 T, twist n axisCoefficient k) = _
  rw [← axisCoefficient_factorization, mul_assoc, twist_mul, sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [twisted_zeta_square]
  rfl

theorem small_denominator_bound {n : ℕ} (hn : 1<n) (ho : Odd n) (hs : Squarefree n) (T : ℕ) :
    |∑ k ∈ Ioc 0 T, (axisCoefficient k : ℝ)*jacobiReal n k| ≤
      3*(n:ℝ) * ∑ d ∈ Ioc 0 T, |(residual d : ℝ)| * (T/d).sqrt := by
  rw [axis_twist_identity, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 : |(residual d : ℝ)| * |jacobiReal n d| ≤ |(residual d : ℝ)| := by
    simpa using mul_le_mul_of_nonneg_left (jacobiReal_abs n d) (abs_nonneg (residual d : ℝ))
  have h2 := mul_le_mul h1 (jacobi_divisor_hyperbola hn ho hs (T/d))
    (abs_nonneg _) (abs_nonneg (residual d : ℝ))
  exact h2.trans_eq (by ring)

end WeightedJacobi

end

section

open Finset Nat
open OMA.S_mo_337565

namespace WeightedJacobi

noncomputable def residualDirichlet (s : ℝ) (n : ℕ) : ℝ := (residual n : ℝ) / (n : ℝ)^s

noncomputable def localMass (s : ℝ) (p : ℕ) : ℝ :=
  3 / (p:ℝ)^(2*s) + 2 / (p:ℝ)^(3*s)

theorem localMass_nonneg (s : ℝ) (p : ℕ) : 0 ≤ localMass s p := by
  unfold localMass
  positivity

theorem residualDirichlet_one (s : ℝ) : residualDirichlet s 1 = 1 := by
  simp [residualDirichlet,residual_mult.map_one]

theorem residualDirichlet_mul (s : ℝ) {m n : ℕ} (h : m.Coprime n) :
    residualDirichlet s (m*n) = residualDirichlet s m * residualDirichlet s n := by
  simp only [residualDirichlet, residual_mult.map_mul_of_coprime h, Int.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

theorem residualDirichlet_high (s : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) (he : e ∉ range 4) :
    residualDirichlet s (p^e) = 0 := by
  have hh : e=(e-4)+4 := by simp at he; omega
  rw [hh]
  simp [residualDirichlet,residual_higher p hp]

theorem local_abs_sum (s : ℝ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, |residualDirichlet s (p^e)|) = 1 + localMass s p := by
  rw [tsum_eq_sum (s := range 4) (fun e he => by rw [residualDirichlet_high s hp e he, abs_zero])]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, residualDirichlet_one,
    abs_one]
  simp only [residualDirichlet, localMass, residual_prime p hp, residual_square p hp,
    residual_cube p hp, Nat.cast_pow, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, zero_div,
    abs_zero, add_zero, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (3:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)),
    abs_of_nonneg (Real.rpow_nonneg (sq_nonneg (p:ℝ)) s),
    abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (p:ℝ)^3) s)]
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p) 2 s,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p) 3 s]
  norm_num
  ring

theorem summable_localMass {s : ℝ} (hs : 1/2 < s) : Summable (localMass s) := by
  have h2 := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1<2*s)).mul_left 3
  have h3 := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1<3*s)).mul_left 2
  exact (h2.add h3).congr (fun n => by simp [localMass,div_eq_mul_inv])

theorem summable_abs_residual {s : ℝ} (hs : 1/2 < s) :
    Summable (fun n => |residualDirichlet s n|) := by
  let f : ℕ → ℝ := fun n => |residualDirichlet s n|
  have hpos (n : ℕ) : 0 ≤ f n := abs_nonneg _
  have hzero : f 0 = 0 := by simp [f,residualDirichlet]
  have hOne : f 1 = 1 := by simp [f,residualDirichlet_one]
  have hMul {m n : ℕ} (h : m.Coprime n) : f (m*n) = f m*f n := by
    simp [f,residualDirichlet_mul s h,abs_mul]
  have hFinite {p : ℕ} (hp : p.Prime) : Summable (fun e : ℕ => ‖f (p^e)‖) := by
    apply summable_of_ne_finset_zero (s := range 4)
    intro e he
    simp [f,residualDirichlet_high s hp e he]
  change Summable f
  apply summable_of_sum_le (c := Real.exp (∑' n, localMass s n)) hpos
  intro t
  let N := t.sup id + 1
  let A := N.smoothNumbers
  have H := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hOne (fun {_ _} h => hMul h) (fun {_} hp => hFinite hp) N
  have hind : Summable (A.indicator f) := summable_subtype_iff_indicator.mp H.2.summable
  calc (∑ i ∈ t, f i) = ∑ i ∈ t, A.indicator f i := by
          refine sum_congr rfl fun i hi => ?_
          rcases eq_or_ne i 0 with rfl | hi0
          · simp [Set.indicator,hzero]
          · apply (Set.indicator_of_mem _ f).symm
            apply Nat.mem_smoothNumbers_of_lt (by omega)
            exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
       _ ≤ ∑' i : ℕ, A.indicator f i := hind.sum_le_tsum _ (fun i _ =>
          Set.indicator_nonneg (fun a _ => hpos a) _)
       _ = ∑' i : A, f i := (tsum_subtype A f).symm
       _ = ∏ p ∈ N.primesBelow, ∑' e : ℕ, f (p^e) := H.2.tsum_eq
       _ = ∏ p ∈ N.primesBelow, (1+localMass s p) := by
          refine prod_congr rfl fun p hp => ?_
          exact local_abs_sum s (Nat.prime_of_mem_primesBelow hp)
       _ ≤ Real.exp (∑ p ∈ N.primesBelow, localMass s p) :=
          Real.prod_one_add_le_exp_sum _ (localMass_nonneg s)
       _ ≤ _ := Real.exp_le_exp.mpr ((summable_localMass hs).sum_le_tsum _ (fun p _ => localMass_nonneg s p))

theorem signed_local_at_one (p : Nat.Primes) :
    (∑' e : ℕ, residualDirichlet 1 (p.val^e)) = eulerFactor p := by
  rw [tsum_eq_sum (s := range 4) (residualDirichlet_high 1 p.property)]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, residualDirichlet_one]
  simp [residualDirichlet,eulerFactor,residual_prime p.val p.property,
    residual_square p.val p.property,residual_cube p.val p.property]
  ring

theorem leadingConstant_eq_series : leadingConstant = ∑' n : ℕ, (residual n : ℝ)/(n:ℝ) := by
  have hsum : Summable (fun n => ‖residualDirichlet 1 n‖) := by
    simpa only [Real.norm_eq_abs] using summable_abs_residual (s:=1) (by norm_num)
  have he := EulerProduct.eulerProduct_tprod (f:=residualDirichlet 1) (residualDirichlet_one 1)
    (fun {_ _} h => residualDirichlet_mul 1 h) hsum (by simp [residualDirichlet])
  calc leadingConstant = ∏' p : Nat.Primes, ∑' e : ℕ, residualDirichlet 1 (p.val^e) :=
         tprod_congr fun p => (signed_local_at_one p).symm
       _ = ∑' n : ℕ, residualDirichlet 1 n := he
       _ = _ := by simp [residualDirichlet]

end WeightedJacobi

end

section

open Finset Nat
open OMA.S_mo_337565

namespace WeightedJacobi

noncomputable def divisorMass (y : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 ⌊y⌋₊, (⌊y/(j:ℝ)⌋₊ : ℝ)

theorem divisorMass_nonneg (y : ℝ) : 0 ≤ divisorMass y :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem divisorMass_eq_zero {y : ℝ} (hy : y < 1) : divisorMass y = 0 := by
  simp [divisorMass, Nat.floor_eq_zero.mpr hy]

theorem harmonic_floor (y : ℝ) :
    y * (harmonic ⌊y⌋₊ : ℝ) = ∑ j ∈ Icc 1 ⌊y⌋₊, y/(j:ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum,
    div_eq_mul_inv]

theorem divisorMass_error {y : ℝ} (hy : 1 ≤ y) :
    |divisorMass y - y * Real.log y| ≤ y := by
  have hy0 : 0 ≤ y := by linarith
  have hu : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le hy0
  have hu1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff _).mpr hy
  have hHlo : Real.log y ≤ (harmonic ⌊y⌋₊ : ℝ) := by
    refine le_trans (Real.log_le_log (by linarith) ?_) (log_add_one_le_harmonic _)
    push_cast
    exact (Nat.lt_floor_add_one y).le
  have hHhi : (harmonic ⌊y⌋₊ : ℝ) ≤ 1 + Real.log y := by
    refine le_trans (harmonic_le_one_add_log _) (add_le_add_right ?_ _)
    exact Real.log_le_log (by exact_mod_cast (show 0<⌊y⌋₊ by omega)) hu
  have hU : divisorMass y ≤ y * (harmonic ⌊y⌋₊ : ℝ) := by
    rw [harmonic_floor]
    exact sum_le_sum fun j _ => Nat.floor_le (by positivity)
  have hL : y * (harmonic ⌊y⌋₊ : ℝ) ≤ divisorMass y + ⌊y⌋₊ := by
    rw [harmonic_floor]
    calc _ ≤ ∑ j ∈ Icc 1 ⌊y⌋₊, ((⌊y/(j:ℝ)⌋₊:ℝ)+1) :=
              sum_le_sum fun j _ => (Nat.lt_floor_add_one _).le
         _ = _ := by simp [divisorMass, sum_add_distrib]
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hHlo hy0]
  · nlinarith [mul_le_mul_of_nonneg_left hHhi hy0]

theorem jacobi_one (m : ℕ) : jacobiReal 1 m = 1 := by simp [jacobiReal]

theorem divisorMass_hyperbola (y : ℝ) :
    hyperbola (jacobiReal 1) ⌊y⌋₊ = divisorMass y := by
  unfold hyperbola divisorMass
  refine sum_congr rfl fun a ha => ?_
  rw [hyperbola_row _ _ _ (mem_Icc.mp ha).1, Nat.floor_div_natCast]
  simp [jacobi_one, prefixSum]

theorem axis_residual_sum (X : ℝ) :
    region X (fun _ n => n=1) =
      ∑ d ∈ Icc 1 ⌊X⌋₊, (residual d:ℝ) * divisorMass (X/(d:ℝ)) := by
  have h := axis_twist_identity 1 ⌊X⌋₊
  simp only [jacobi_one,mul_one,positive_interval] at h
  rw [axis_eq]
  calc _ = ∑ m ∈ Icc 1 ⌊X⌋₊, (axisCoefficient m:ℝ) := by
          refine sum_congr rfl fun m _ => ?_
          by_cases hm : Squarefree m <;> simp [axisWeight,axisCoefficient_value,hm]
       _ = _ := h.trans (sum_congr rfl fun d _ => by
         rw [← Nat.floor_div_natCast X d, divisorMass_hyperbola])

theorem divisorMass_scaled_error {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 1 ≤ d) :
    |divisorMass (X/(d:ℝ)) - X/(d:ℝ) * Real.log X| ≤ X/(d:ℝ) * (1+Real.log d) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hX0 : 0 < X := by linarith
  have hy : 0 ≤ X/(d:ℝ) := by positivity
  have hLd := Real.log_nonneg hd1
  by_cases h : 1 ≤ X/(d:ℝ)
  · have e := divisorMass_error h
    rw [Real.log_div hX0.ne' hd0.ne'] at e
    rw [abs_le] at e ⊢
    constructor <;> nlinarith [mul_nonneg hy hLd]
  · rw [divisorMass_eq_zero (lt_of_not_ge h),zero_sub,abs_neg,abs_of_nonneg
      (mul_nonneg hy (Real.log_nonneg hX))]
    apply mul_le_mul_of_nonneg_left _ hy
    have hXd : X < d := (div_lt_one hd0).mp (lt_of_not_ge h)
    linarith [Real.log_le_log hX0 hXd.le]

end WeightedJacobi

end

section

open Finset Nat Filter
open OMA.S_mo_337565

namespace WeightedJacobi

noncomputable def axisErrorWeight (d : ℕ) : ℝ :=
  |(residual d:ℝ)| / d * (1+Real.log d)

theorem axisErrorWeight_nonneg (d : ℕ) : 0 ≤ axisErrorWeight d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [axisErrorWeight]
  · have h : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact mul_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg d))
      (by linarith [Real.log_nonneg h])

theorem summable_axisErrorWeight : Summable axisErrorWeight := by
  have H := (summable_abs_residual (s:=3/4) (by norm_num)).mul_left 4
  apply H.of_nonneg_of_le axisErrorWeight_nonneg
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [axisErrorWeight,residualDirichlet]
  have hd0 : (0:ℝ)<d := by exact_mod_cast hd
  have hr := Real.rpow_pos_of_pos hd0 (1/4:ℝ)
  have ht := Real.rpow_pos_of_pos hd0 (3/4:ℝ)
  have he : (d:ℝ)^(1/4:ℝ) * (d:ℝ)^(3/4:ℝ) = d := by
    rw [← Real.rpow_add hd0]; norm_num
  have hl : 1+Real.log (d:ℝ) ≤ 4*(d:ℝ)^(1/4:ℝ) := by
    have hh := Real.log_le_sub_one_of_pos hr
    rw [Real.log_rpow hd0] at hh
    linarith
  calc axisErrorWeight d ≤ |(residual d:ℝ)|/d*(4*(d:ℝ)^(1/4:ℝ)) :=
         mul_le_mul_of_nonneg_left hl (by positivity)
       _ = 4*|residualDirichlet (3/4) d| := by
         rw [residualDirichlet,abs_div,abs_of_pos ht]
         field_simp [hd0.ne',ht.ne']
         linear_combination |(residual d:ℝ)| * he

noncomputable def axisErrorConstant : ℝ := ∑' d, axisErrorWeight d

private theorem compare_series (f g b : ℕ → ℝ) (hf : Summable f) (hg : Summable g)
    (hb : Summable b) (h : ∀ i, |f i-g i| ≤ b i) :
    |(∑' i, f i) - (∑' i, g i)| ≤ ∑' i, b i := by
  have ha : Summable (fun i => |f i-g i|) := hb.of_nonneg_of_le (fun _ => abs_nonneg _) h
  have H := norm_tsum_le_tsum_norm (f := fun i => f i-g i) (by simpa only [Real.norm_eq_abs] using ha)
  rw [← hf.tsum_sub hg]
  simp only [Real.norm_eq_abs] at H
  exact H.trans (ha.tsum_mono hb h)

theorem axis_error_bound {X : ℝ} (hX : 1 ≤ X) :
    |region X (fun _ n => n=1) - leadingConstant * (X * Real.log X)| ≤
      X * axisErrorConstant := by
  let F : ℕ → ℝ := fun d => (residual d:ℝ)*divisorMass (X/d)
  let G : ℕ → ℝ := fun d => ((residual d:ℝ)/d)*(X*Real.log X)
  have hX0 : 0 ≤ X := by linarith
  have hF0 : ∀ d ∉ Icc 1 ⌊X⌋₊, F d = 0 := by
    intro d hd
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp [F]
    · have hfloor : ⌊X⌋₊ < d := by simp only [mem_Icc,not_and] at hd; exact lt_of_not_ge (hd hd0)
      have hd' : (0:ℝ)<d := by exact_mod_cast hd0
      have hy : X/(d:ℝ)<1 := (div_lt_one hd').mpr ((Nat.floor_lt hX0).mp hfloor)
      simp [F,divisorMass_eq_zero hy]
  have hF : Summable F := summable_of_ne_finset_zero hF0
  have hs : Summable (fun d : ℕ => (residual d:ℝ)/d) := by
    exact (summable_abs_residual (s:=1) (by norm_num)).of_abs.congr (fun d => by simp [residualDirichlet])
  have hG : Summable G := hs.mul_right _
  have bound (d : ℕ) : |F d-G d| ≤ X*axisErrorWeight d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [F,G,axisErrorWeight]
    calc |F d-G d| = |(residual d:ℝ)| * |divisorMass (X/d)-X/d*Real.log X| := by
           rw [← abs_mul]
           congr 1
           dsimp [F,G]
           ring
         _ ≤ |(residual d:ℝ)| * (X/d*(1+Real.log d)) :=
           mul_le_mul_of_nonneg_left (divisorMass_scaled_error hX hd) (abs_nonneg _)
         _ = _ := by unfold axisErrorWeight; ring
  have hMajor : Summable (fun d => X*axisErrorWeight d) := summable_axisErrorWeight.mul_left X
  have hFirst : region X (fun _ n => n=1) = ∑' d, F d := (axis_residual_sum X).trans
    (tsum_eq_sum hF0).symm
  have hSecond : (∑' d, G d) = leadingConstant*(X*Real.log X) := by
    dsimp [G]
    rw [tsum_mul_right,leadingConstant_eq_series]
  rw [hFirst, ← hSecond]
  exact (compare_series F G (fun d => X*axisErrorWeight d) hF hG hMajor bound).trans_eq
    (tsum_mul_left (f := axisErrorWeight) (a := X))

theorem axis_limit :
    Tendsto (fun X : ℝ => region X (fun _ n => n=1) / (X*Real.log X))
      atTop (nhds leadingConstant) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun X : ℝ => axisErrorConstant / Real.log X) _ (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  have hx : 0<X := by linarith
  have hl := Real.log_pos hX
  have hden := mul_pos hx hl
  have eqn : region X (fun _ n => n=1)/(X*Real.log X) - leadingConstant =
      (region X (fun _ n => n=1) - leadingConstant*(X*Real.log X))/(X*Real.log X) := by
    field_simp
  rw [Real.norm_eq_abs, eqn, abs_div, abs_of_pos hden, div_le_div_iff₀ hden hl]
  nlinarith [mul_le_mul_of_nonneg_right (axis_error_bound hX.le) hl.le]

end WeightedJacobi

end

theorem OMA.solution : OMA.R_mo_337565_R1.H2 := by
  refine ⟨WeightedJacobi.leadingConstant_pos,WeightedJacobi.axis_limit.congr ?_⟩
  intro X
  unfold WeightedJacobi.region
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n = 1 <;> simp [hn]
