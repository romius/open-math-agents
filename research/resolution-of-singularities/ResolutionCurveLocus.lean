import ResolutionLocus

/-! Dimension and finiteness of the singular points on an integral curve. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u

namespace ResolutionChecks

noncomputable def nonsmoothIdeal {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨(f.smoothLocus : Set X)ᶜ,f.smoothLocus.isOpen.isClosed_compl⟩

theorem finite_curve_singularities {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType f] [QuasiCompact f]
    (hd : topologicalKrullDim X ≤ 1) : ((f.smoothLocus : Set X)ᶜ).Finite := by
  let I := nonsmoothIdeal f
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  have hc : topologicalKrullDim I.subscheme ≤ 0 := by
    exact dim_nonsmooth_locus f 0 hd
  let : IsLocallyArtinian I.subscheme := IsLocallyArtinian.of_topologicalKrullDim_le_zero hc
  let : IsArtinianScheme I.subscheme := {}
  exact Set.finite_coe_iff.mp (inferInstanceAs (Finite I.subscheme))

end ResolutionChecks
#print axioms ResolutionChecks.finite_curve_singularities

