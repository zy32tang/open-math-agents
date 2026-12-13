import OMAReductions.R_mo_337937_R1

-- Credit: @zy32tang
/- Extract independent tuples before numbering them. This keeps every
component of each tuple tied to the same original index. -/

theorem OMA.solution : OMA.R_mo_337937_R1.H1 := by
  intro n d ι A
  obtain ⟨κ, a, _, span, independent⟩ := exists_linearIndependent' ℝ A
  let _ : Finite κ := independent.finite
  let _ : Fintype κ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, a ∘ e, independent.fintype_card_le_finrank, ?_⟩
  rw [← Function.comp_assoc, e.surjective.range_comp, span]
