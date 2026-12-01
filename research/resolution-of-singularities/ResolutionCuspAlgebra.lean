import Mathlib

/-! Conductors of polynomial subalgebras, including the cuspidal subalgebra. -/

open Polynomial
universe u

namespace ResolutionChecks

theorem finite_polynomial_extension {k : Type u} [Field k]
    (A : Subalgebra k k[X]) (m : ℕ) (hm : 0 < m) (hx : (X : k[X])^m ∈ A) :
    Module.Finite A k[X] := by
  have ht : IsIntegral A (X : k[X]) := by
    apply IsIntegral.of_pow hm
    exact isIntegral_algebraMap (x := (⟨_,hx⟩ : A))
  have hs : Algebra.IsIntegral A k[X] := by
    constructor
    intro b
    induction b using Polynomial.induction_on' with
    | add f g hf hg => exact hf.add hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      exact (show IsIntegral A (C a : k[X]) from isIntegral_algebraMap (x := algebraMap k A a)).mul (ht.pow n)
  let : Algebra.FiniteType A k[X] := Algebra.FiniteType.of_restrictScalars_finiteType k A k[X]
  exact Algebra.IsIntegral.finite

/-- The subalgebra of polynomials with zero linear coefficient. -/
def cuspRing (k : Type u) [Field k] : Subalgebra k k[X] where
  carrier := {t | t.coeff 1 = 0}
  add_mem' := by
    intro a b ha hb
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    change (a+b).coeff 1 = 0
    simp [ha,hb]
  mul_mem' := by
    intro a b ha hb
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    change (a*b).coeff 1 = 0
    simp [mul_coeff_one,ha,hb]
  algebraMap_mem' := by intro a; change (C a : k[X]).coeff 1 = 0; simp

theorem cusp_conductor {k : Type u} [Field k] (b : k[X]) : X^2*b ∈ cuspRing k := by
  change (X^2*b).coeff 1=0
  simp [coeff_X_pow_mul']

theorem parameter_not_mem_cusp {k : Type u} [Field k] : (X : k[X]) ∉ cuspRing k := by
  change ¬ (X : k[X]).coeff 1=0
  simp

end ResolutionChecks
#print axioms ResolutionChecks.finite_polynomial_extension
#print axioms ResolutionChecks.cusp_conductor
#print axioms ResolutionChecks.parameter_not_mem_cusp

