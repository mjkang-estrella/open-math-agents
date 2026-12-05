import OMAStatements.S_mo_352463

theorem OMA.solution : type_of% @OMA.S_mo_352463.main := by
  intro Z _ X Y _ _ _
  have e1 : Y.map (QuotientGroup.mk' X) = (X ⊔ Y).map (QuotientGroup.mk' X) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
  have e2 : X.map (QuotientGroup.mk' Y) = (X ⊔ Y).map (QuotientGroup.mk' Y) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]
  refine ⟨((QuotientGroup.quotientMulEquivOfEq e1).trans
    (QuotientGroup.quotientQuotientEquivQuotient X (X ⊔ Y) le_sup_left)).trans
    (((QuotientGroup.quotientMulEquivOfEq e2).trans
    (QuotientGroup.quotientQuotientEquivQuotient Y (X ⊔ Y) le_sup_right)).symm)⟩
