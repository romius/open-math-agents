import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1

/-!
For primes above three, the residue of the central trinomial coefficient
at every positive prime power stabilizes modulo the fourth power of the
prime. The only possible obstruction is already visible at the square of
the prime. The three-power tower has a separate constant residue modulo nine.

See Pan and Sun, Supercongruences for central trinomial coefficients,
Theorem 1.1, for a stronger congruence at primes above three.
-/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → OeisA2426.a (3^k) ≡ 7 [MOD 9]

def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p → ∀ k : ℕ, 1 ≤ k →
    OeisA2426.a (p^k) ≡ OeisA2426.a p [MOD p^4]

def H3 : Prop := ∀ p : ℕ, p.Prime → 3 < p → ¬ OeisA2426.a p ≡ 1 [MOD p^4]

theorem main : H1 → H2 → H3 → OMA.R_OeisA2426_conjecture_R1_H2_R1.H1 := by
  intro three stable residue p k hp hp2 hk hbad
  by_cases hp3 : p = 3
  · subst p
    have d : 9 ∣ (3^k)^2 := by
      rw [← pow_mul]
      exact pow_dvd_pow 3 (show 2 ≤ k*2 by omega)
    have impossible := (three k (by omega)).symm.trans (hbad.of_dvd d)
    norm_num [Nat.ModEq] at impossible
  · have hlarge : 3 < p := by have := hp.two_le; omega
    have d : p^4 ∣ (p^k)^2 := by
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
    exact residue p hp hlarge ((stable p hp hlarge k (by omega)).symm.trans (hbad.of_dvd d))

end OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1

