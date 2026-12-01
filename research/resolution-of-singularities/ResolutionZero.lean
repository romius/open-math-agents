import FormalConjectures.Wikipedia.ResolutionOfSingularities
import Mathlib.AlgebraicGeometry.Artinian

/-! Smoothness and resolution in dimension zero over a perfect field. -/

open CategoryTheory AlgebraicGeometry
universe u

namespace ResolutionChecks

/-- All reduced zero-dimensional schemes locally of finite type over a perfect field are smooth. -/
theorem smooth_dim_zero {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsReduced X] [LocallyOfFiniteType f]
    (hd : topologicalKrullDim X ≤ 0) : Smooth f := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hd
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  apply SetLike.ext'
  exact (isClosed_discrete (f.smoothLocus : Set X)).closure_eq.symm.trans
    f.dense_smoothLocus_of_perfectField.closure_eq

theorem hasResolution_dim_zero {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType f]
    (hd : topologicalKrullDim X ≤ 0) : Scheme.HasResolution f := by
  let : Smooth f := smooth_dim_zero f hd
  exact Scheme.hasResolution_of_smooth f

end ResolutionChecks
#print axioms ResolutionChecks.smooth_dim_zero
#print axioms ResolutionChecks.hasResolution_dim_zero
#print axioms AlgebraicGeometry.Scheme.surjective_of_birationalOver_id

