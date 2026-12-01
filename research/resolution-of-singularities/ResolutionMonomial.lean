import ResolutionCusp
import Mathlib.NumberTheory.FrobeniusNumber

/-! Affine-line resolutions for numerical semigroup curves. -/

open Polynomial CategoryTheory AlgebraicGeometry
universe u

namespace ResolutionChecks

noncomputable def monomialRing (k : Type u) [Field k] (s : Set ℕ) : Subalgebra k k[X] :=
  Algebra.adjoin k ((fun i : ℕ => (X : k[X])^i) '' s)

lemma monomial_mem {k : Type u} [Field k] {s : Set ℕ} {n : ℕ}
    (hn : n ∈ AddSubmonoid.closure s) : (X : k[X])^n ∈ monomialRing k s := by
  induction hn using AddSubmonoid.closure_induction with
  | mem n hn => exact Algebra.subset_adjoin ⟨n,hn,rfl⟩
  | zero => simp
  | add a b _ _ ha hb => simpa [pow_add] using (monomialRing k s).mul_mem ha hb

lemma monomial_conductor {k : Type u} [Field k] {s : Set ℕ} (c : ℕ)
    (hc : ∀ n ≥ c, n ∈ AddSubmonoid.closure s) (b : k[X]) :
    X^c*b ∈ monomialRing k s := by
  induction b using Polynomial.induction_on' with
  | add f g hf hg => simpa [mul_add] using (monomialRing k s).add_mem hf hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,show (X^c*(C a*X^n) : k[X])=C a*X^(c+n) by rw [pow_add]; ring]
    exact (monomialRing k s).mul_mem ((monomialRing k s).algebraMap_mem a) (monomial_mem (hc _ (by omega)))

theorem monomial_hasResolution (k : Type u) [Field k] (s : Set ℕ) (hg : Nat.setGcd s=1) :
    Scheme.HasResolution (affineMap (algebraMap k (monomialRing k s))) := by
  obtain ⟨m,hm⟩ := Nat.exists_mem_closure_of_ge s
  apply line_resolves _ (m+1) (by omega)
  apply monomial_conductor
  intro n hn
  exact hm n (by omega) (by simp [hg])

theorem coprime_pair_hasResolution (k : Type u) [Field k] {a b : ℕ}
    (hab : a.Coprime b) (ha : 1<a) (hb : 1<b) :
    Scheme.HasResolution (affineMap (algebraMap k (monomialRing k {a,b}))) := by
  let c := a*b-a-b+1
  apply line_resolves _ c (by dsimp [c]; omega)
  apply monomial_conductor
  intro n hn
  apply (frobeniusNumber_iff.mp (frobeniusNumber_pair hab ha hb)).2
  dsimp [c] at hn
  omega

end ResolutionChecks
#print axioms ResolutionChecks.monomial_conductor
#print axioms ResolutionChecks.monomial_hasResolution
#print axioms ResolutionChecks.coprime_pair_hasResolution

