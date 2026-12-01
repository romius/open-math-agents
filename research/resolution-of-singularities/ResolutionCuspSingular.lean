import ResolutionCusp

/-! A square-zero lifting obstruction at the cusp, valid in every characteristic. -/

open Polynomial CategoryTheory AlgebraicGeometry
universe u

namespace ResolutionChecks

lemma cusp_coeff_three {k : Type u} [Field k] (p q : cuspRing k) :
    ((p:k[X])*q).coeff 3 = p.val.coeff 0*q.val.coeff 3+p.val.coeff 3*q.val.coeff 0 := by
  have hp : p.val.coeff 1=0 := p.property
  have hq : q.val.coeff 1=0 := q.property
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change p.val.coeff 0*q.val.coeff 3+p.val.coeff 1*q.val.coeff 2+
    p.val.coeff 2*q.val.coeff 1+p.val.coeff 3*q.val.coeff 0=_
  simp [hp,hq]

/-- At the origin, the cubic coefficient gives a tangent direction. -/
noncomputable def cuspTangent {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (e : R) (he : e^2=0) : cuspRing k →ₐ[k] R where
  toFun p := algebraMap k R (p.val.coeff 0) + e*algebraMap k R (p.val.coeff 3)
  map_one' := by change algebraMap k R ((1:k[X]).coeff 0)+e*algebraMap k R ((1:k[X]).coeff 3)=1; simp [coeff_one]
  map_zero' := by change algebraMap k R ((0:k[X]).coeff 0)+e*algebraMap k R ((0:k[X]).coeff 3)=0; simp
  map_add' p q := by
    change algebraMap k R ((p.val+q.val).coeff 0)+e*algebraMap k R ((p.val+q.val).coeff 3)=_
    simp only [coeff_add,map_add]
    ring
  map_mul' p q := by
    change algebraMap k R ((p.val*q.val).coeff 0)+e*algebraMap k R ((p.val*q.val).coeff 3)=_
    rw [mul_coeff_zero,cusp_coeff_three p q]
    simp only [map_add,map_mul]
    linear_combination -(algebraMap k R (p.val.coeff 3)*algebraMap k R (q.val.coeff 3))*he
  commutes' a := by
    change algebraMap k R ((C a : k[X]).coeff 0)+e*algebraMap k R ((C a : k[X]).coeff 3)=_
    simp

theorem cusp_not_formallySmooth (k : Type u) [Field k] : ¬ Algebra.FormallySmooth k (cuspRing k) := by
  intro hs
  let T := AdjoinRoot ((X:k[X])^3)
  let z : T := AdjoinRoot.root ((X:k[X])^3)
  have hz3 : z^3=0 := by
    change (AdjoinRoot.mk ((X:k[X])^3) X)^3=0
    rw [← map_pow,AdjoinRoot.mk_eq_zero]
  have hz2 : z^2≠0 := by
    change (AdjoinRoot.mk ((X:k[X])^3) X)^2≠0
    rw [← map_pow]
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X.pow _) (pow_ne_zero _ X_ne_zero) (by simp)
  let I : Ideal T := Ideal.span {z^2}
  have hI : I^2=⊥ := by
    rw [show I=Ideal.span {z^2} by rfl,Ideal.span_singleton_pow,Ideal.span_singleton_eq_bot]
    calc (z^2)^2 = z^3*z := by ring
         _ = 0 := by simp [hz3]
  let q := Ideal.Quotient.mk I
  have hq : (q z)^2=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let φ := cuspTangent (k:=k) (q z) hq
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.comp_surjective k (cuspRing k) I hI φ
  let U : cuspRing k := ⟨X^2,by simpa using cusp_conductor (1:k[X])⟩
  let V : cuspRing k := ⟨X^3,by change ((X:k[X])^3).coeff 1=0; simp [coeff_X_pow]⟩
  have hu : q (g U)=0 := by
    have hu := AlgHom.congr_fun hg U
    change q (g U)=φ U at hu
    rw [hu]
    change algebraMap k _ (((X:k[X])^2).coeff 0)+q z*algebraMap k _ (((X:k[X])^2).coeff 3)=0
    simp [coeff_X_pow]
  have hv : q (g V)=q z := by
    have hv := AlgHom.congr_fun hg V
    change q (g V)=φ V at hv
    rw [hv]
    change algebraMap k _ (((X:k[X])^3).coeff 0)+q z*algebraMap k _ (((X:k[X])^3).coeff 3)=q z
    simp [coeff_X_pow]
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu)
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hv)
  have hu3 : (g U)^3=0 := by
    rw [hb]
    calc (z^2*b)^3=(z^3)^2*b^3 := by ring
         _=0 := by simp [hz3]
  have hv2 : (g V)^2=z^2 := by
    rw [show g V=z+z^2*c by linear_combination hc]
    calc (z+z^2*c)^2=z^2+z^3*(2*c+z*c^2) := by ring
         _=z^2 := by simp [hz3]
  have he : V^2=U^3 := Subtype.ext (show ((X:k[X])^3)^2=(X^2)^3 by ring)
  apply hz2
  simpa only [map_pow,hv2,hu3] using congrArg g he

theorem cusp_not_smooth (k : Type u) [Field k] :
    ¬ Smooth (affineMap (algebraMap k (cuspRing k))) := by
  intro hs
  have ha := RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P:=@Smooth)).mp hs)
  exact cusp_not_formallySmooth k (Algebra.smooth_iff _ _ |>.mp ha).1

end ResolutionChecks
#print axioms ResolutionChecks.cusp_not_formallySmooth
#print axioms ResolutionChecks.cusp_not_smooth

