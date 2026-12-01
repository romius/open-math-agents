import ResolutionZero

/-! Chain bounds for the singular locus of a finite-dimensional variety. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u

namespace ResolutionChecks

/-- A proper closed subspace of a finite-dimensional irreducible space lies one dimension lower. -/
theorem dim_closed_proper {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    {C : Set T} (hC : IsClosed C) (hproper : C ≠ Set.univ) (n : ℕ)
    (hT : topologicalKrullDim T ≤ ((n+1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim C ≤ (n : WithBot ℕ∞) := by
  let whole : IrreducibleCloseds T := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ T,isClosed_univ⟩
  let f := IrreducibleCloseds.map (Subtype.val : C → T) continuous_subtype_val
  have hf : StrictMono f := IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal
  have hlt : ∀ A, f A < whole := by
    intro A
    have hsub : (f A : Set T) ⊆ C := by
      exact closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact x.property) hC
    refine lt_of_le_of_ne (by intro x _; exact Set.mem_univ x) ?_
    intro he
    rw [he] at hsub
    exact hproper (Set.eq_univ_of_univ_subset hsub)
  change (⨆ s : LTSeries (IrreducibleCloseds C), (s.length : WithBot ℕ∞)) ≤ _
  apply iSup_le
  intro s
  let l := s.map f hf
  let q := l.snoc whole (hlt s.last)
  have hc := (Order.LTSeries.length_le_krullDim q).trans hT
  change ((s.length+1 : ℕ) : WithBot ℕ∞) ≤ ((n+1 : ℕ) : WithBot ℕ∞) at hc
  have hl : s.length+1 ≤ n+1 := by exact_mod_cast hc
  exact_mod_cast Nat.le_of_succ_le_succ hl

theorem dim_nonsmooth_locus {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType f] (n : ℕ)
    (hX : topologicalKrullDim X ≤ ((n+1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim ((f.smoothLocus : Set X)ᶜ : Set X) ≤ (n : WithBot ℕ∞) := by
  apply dim_closed_proper f.smoothLocus.isOpen.isClosed_compl _ n hX
  intro hc
  have hm : genericPoint X ∈ (f.smoothLocus : Set X)ᶜ := hc ▸ Set.mem_univ _
  exact hm f.genericPoint_mem_smoothLocus_of_perfectField

end ResolutionChecks
#print axioms ResolutionChecks.dim_closed_proper
#print axioms ResolutionChecks.dim_nonsmooth_locus

