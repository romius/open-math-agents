import OMAReductions.R_oeis_a275169_R1

/-! Reduction of the tail in OEIS A275169. Credit: @romius.
A sixth-power divisor can be removed by strong induction. The exceptional small
predecessors and the initial interval have separate, finite certificates. For the
remaining starts the binary norm test leaves a single variable to choose. -/

namespace OMA.R_oeis_a275169_R1_H2_R1

/-- The factorization test for the norm z² + 2y². -/
def H1 : Prop :=
  ∀ m : ℕ, (∀ q : ℕ, q.Prime → (q%8=5 ∨ q%8=7) → Even (m.factorization q)) →
    ∃ y z : ℕ, m=2*y^2+z^2

/-- Two finite checks. The second covers the 174 possible positive predecessors
and every prime at most 997. -/
def H2 : Prop :=
  (∀ n : ℕ, 375565 < n → n < 16777216 → ∃ x y z : ℕ, n=x^3+2*y^2+z^2) ∧
  (∀ e p : ℕ, 0 < e → e ≤ 375565 → (¬ ∃ x y z : ℕ, e=x^3+2*y^2+z^2) →
    p.Prime → p ≤ 997 → 375565 < p^6*e → ∃ x y z : ℕ, p^6*e=x^3+2*y^2+z^2)

/-- Seek a cube below each large sixth-power-free input whose remainder passes
the prime factor test. -/
def H3 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → (∀ p : ℕ, p.Prime → ¬ p^6 ∣ n) →
    ∃ x : ℕ, x^3 ≤ n ∧ ∀ q : ℕ, q.Prime → (q%8=5 ∨ q%8=7) → Even ((n-x^3).factorization q)

/-- Test the prime sixth-power multiples of the small exceptional predecessors.
Only primes greater than 997 remain. -/
def H4 : Prop :=
  ∀ e p : ℕ, 0 < e → e ≤ 375565 → (¬ ∃ x y z : ℕ, e=x^3+2*y^2+z^2) →
    p.Prime → 997 < p → 16777216 ≤ p^6*e →
    ∃ x : ℕ, x^3 ≤ p^6*e ∧ ∀ q : ℕ, q.Prime → (q%8=5 ∨ q%8=7) →
      Even ((p^6*e-x^3).factorization q)

lemma from_remainder (h : H1) (n : ℕ)
    (hx : ∃ x : ℕ, x^3≤n ∧ ∀ q : ℕ, q.Prime → (q%8=5 ∨ q%8=7) → Even ((n-x^3).factorization q)) :
    ∃ x y z : ℕ, n=x^3+2*y^2+z^2 := by
  obtain ⟨x,hl,hr⟩ := hx
  obtain ⟨y,z,he⟩ := h _ hr
  exact ⟨x,y,z,by omega⟩

lemma scale (p m : ℕ) (h : ∃ x y z : ℕ, m=x^3+2*y^2+z^2) :
    ∃ x y z : ℕ, p^6*m=x^3+2*y^2+z^2 := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact ⟨p^2*x,p^3*y,p^3*z,by ring⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a275169_R1.H2 := by
  intro hnorm hfinite hfree hmultiple n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hlow
    by_cases hw : n<16777216
    · exact hfinite.1 n hlow hw
    have hn : 16777216≤n := by omega
    by_cases hf : ∀ p : ℕ, p.Prime → ¬ p^6 ∣ n
    · exact from_remainder hnorm n (hfree n hn hf)
    push Not at hf
    obtain ⟨p,hp,e,he⟩ := hf
    have hepos : 0 < e := by
      by_contra! h
      have hh : e=0 := by omega
      simp only [hh,mul_zero] at he
      omega
    have helo : e < n := by
      rw [he]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
        (one_lt_pow₀ hp.one_lt (by decide : (6:ℕ)≠0)) hepos
    rw [he] at hn hlow ⊢
    by_cases hlarge : 375565 < e
    · exact scale p e (ih e helo hlarge)
    by_cases hr : ∃ x y z : ℕ, e=x^3+2*y^2+z^2
    · exact scale p e hr
    by_cases hsmall : p≤997
    · exact hfinite.2 e p hepos (by omega) hr hp hsmall hlow
    exact from_remainder hnorm _ (hmultiple e p hepos (by omega) hr hp (by omega) hn)

end OMA.R_oeis_a275169_R1_H2_R1

