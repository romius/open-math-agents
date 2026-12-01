import OMAStatements.S_mo_337565
import Mathlib

/-!
Split the weighted Jacobi sum into denominators greater than one and the
denominator-one contribution. The former calls for bilinear cancellation.
The latter is an ordinary nonnegative multiplicative sum with an explicit
Euler product. Credit: @romius
-/

open Filter Finset OMA.S_mo_337565

namespace OMA.R_mo_337565_R1

/-- Cancellation over positive denominators strictly larger than one. -/
def H1 : Prop :=
  Tendsto (fun X : ℝ =>
    (∑ m ∈ Icc 1 ⌊X⌋₊, ∑ n ∈ Icc 1 (⌊X⌋₊ / m), if n = 1 then 0 else term m n) /
      (X * Real.log X)) atTop (nhds 0)

/-- Leading coefficient and positivity for the denominator-one slice. -/
def H2 : Prop :=
  0 < leadingConstant ∧ Tendsto (fun X : ℝ =>
    (∑ m ∈ Icc 1 ⌊X⌋₊, ∑ n ∈ Icc 1 (⌊X⌋₊ / m), if n = 1 then term m n else 0) /
      (X * Real.log X)) atTop (nhds leadingConstant)

theorem main : H1 → H2 → type_of% @OMA.S_mo_337565.main := by
  intro offAxis axis
  obtain ⟨hpos,haxis⟩ := axis
  refine ⟨hpos,?_⟩
  have h := haxis.add offAxis
  rw [add_zero] at h
  apply h.congr
  intro X
  rw [← add_div]
  unfold weightedSum
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n=1 <;> simp [hn]

end OMA.R_mo_337565_R1
