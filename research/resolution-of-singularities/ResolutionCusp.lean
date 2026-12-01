import ResolutionConductor
import ResolutionCuspAlgebra

/-! Explicit affine-line resolutions of curves with a power of the parameter in the conductor. -/

open CategoryTheory AlgebraicGeometry Polynomial
universe u

namespace ResolutionChecks

noncomputable abbrev affineMap {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B) :=
  Spec.map (CommRingCat.ofHom g)

theorem line_resolves {k : Type u} [Field k] (A : Subalgebra k k[X])
    (m : ℕ) (hm : 0 < m) (hc : ∀ b : k[X], X^m*b ∈ A) :
    Scheme.HasResolution (affineMap (algebraMap k A)) := by
  let a : A := ⟨X^m,by simpa using hc 1⟩
  let g := algebraMap A k[X]
  let f := affineMap g
  let : AlgebraicGeometry.IsFinite f := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (finite_polynomial_extension A m hm a.property))
  have hl : Algebra.Smooth k k[X] := (Algebra.smooth_iff _ _).mpr ⟨inferInstance,inferInstance⟩
  have hs : Smooth (affineMap (algebraMap k k[X])) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hl)
  have he : (f ≫ affineMap (algebraMap k A)) = affineMap (algebraMap k k[X]) := by
    dsimp only [f,g,affineMap]
    rw [← Spec.map_comp]
    rfl
  refine ⟨Spec (.of k[X]),f,(affine_isIntegral_iff _).mpr inferInstance,inferInstance,he ▸ hs,?_⟩
  exact birational_conductor g (fun _ _ h => Subtype.ext h) a (pow_ne_zero _ X_ne_zero)
    (fun b => ⟨⟨_,hc b⟩,rfl⟩)

theorem cusp_hasResolution (k : Type u) [Field k] :
    Scheme.HasResolution (affineMap (algebraMap k (cuspRing k))) :=
  line_resolves (cuspRing k) 2 (by decide) cusp_conductor

theorem cusp_parameter_map_not_iso (k : Type u) [Field k] :
    ¬ IsIso (affineMap (algebraMap (cuspRing k) k[X])) := by
  intro hi
  let g := CommRingCat.ofHom (algebraMap (cuspRing k) k[X])
  let : IsIso (Scheme.Spec.map g.op) := hi
  let : IsIso g.op := isIso_of_reflects_iso g.op Scheme.Spec
  have h := (ConcreteCategory.isIso_iff_bijective g).mp (isIso_of_op g)
  obtain ⟨a,ha⟩ := h.2 X
  change (a : k[X])=X at ha
  exact parameter_not_mem_cusp (ha ▸ a.property)

end ResolutionChecks
#print axioms ResolutionChecks.line_resolves
#print axioms ResolutionChecks.cusp_hasResolution
#print axioms ResolutionChecks.cusp_parameter_map_not_iso

