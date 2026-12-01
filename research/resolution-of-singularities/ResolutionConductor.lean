import ResolutionZero

/-! A common dense localization gives a birational morphism from an affine normalization. -/

open CategoryTheory AlgebraicGeometry
universe u

namespace ResolutionChecks

lemma dominant_open {X W : Scheme.{u}} [PreirreducibleSpace X] [Nonempty W]
    (j : W ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩

lemma birational_common {X Y W : Scheme.{u}} (f : Y ⟶ X) (jY : W ⟶ Y) (jX : W ⟶ X)
    [IsOpenImmersion jY] [IsOpenImmersion jX] [IsDominant jY] [IsDominant jX]
    (h : (jY ≫ f) = jX) : Scheme.BirationalOver f (𝟙 X) :=
  (jY.birationalOver f jX h).symm.trans (jX.birationalOver (𝟙 X) jX (Category.comp_id _))

theorem birational_conductor {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    (g : A →+* B) (hg : Function.Injective g) (a : A) (ha : g a ≠ 0)
    (h : ∀ b : B, ∃ t : A, g t = g a * b) :
    Scheme.BirationalOver (Spec.map (CommRingCat.ofHom g)) (𝟙 _) := by
  let C := Localization.Away a
  let D := Localization.Away (g a)
  let u := Localization.awayMap g a
  have hb : Function.Bijective u := by
    constructor
    · apply Localization.awayMap_injective_iff.mpr
      intro b hb
      exact ⟨0,by simp [hg (hb.trans (map_zero g).symm)]⟩
    · apply Localization.awayMap_surjective_iff.mpr
      intro b
      obtain ⟨t,ht⟩ := h b
      exact ⟨t,1,by simpa using ht⟩
  let : IsIso (CommRingCat.ofHom u) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
  let f := Spec.map (CommRingCat.ofHom g)
  let jB := Spec.map (CommRingCat.ofHom (algebraMap B D))
  let jA := Spec.map (CommRingCat.ofHom (algebraMap A C))
  let e := Spec.map (CommRingCat.ofHom u)
  let : IsDomain D := Localization.Away.isDomain ha
  let : IsIntegral (Spec (.of D)) := (affine_isIntegral_iff _).mpr inferInstance
  let : IsIntegral (Spec (.of B)) := (affine_isIntegral_iff _).mpr inferInstance
  let : IsIntegral (Spec (.of A)) := (affine_isIntegral_iff _).mpr inferInstance
  let : IsDominant jB := dominant_open jB
  let : IsDominant (e ≫ jA) := dominant_open (e ≫ jA)
  apply birational_common f jB (e ≫ jA)
  dsimp only [jB,f,e,jA]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  change algebraMap B D (g x) = Localization.awayMap g a (algebraMap A C x)
  exact (IsLocalization.map_eq ..).symm

end ResolutionChecks
#print axioms ResolutionChecks.birational_conductor

