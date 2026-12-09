import OMAStatements.S_mo_261579

namespace OMA.S_mo_261579

open CategoryTheory Opposite Simplicial

private def evaluation {r : SimplexCategory} (x : DiagonalSimplex r)
    (v : Fin (r.len + 1)) : ⦋1⦌ ⟶ ⦋1⦌ :=
  x.value (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (SimplexCategory.const ⦋0⦌ r v)

private theorem evaluation_eq {r : SimplexCategory} (x : DiagonalSimplex r)
    (v w : Fin (r.len + 1)) : evaluation x v = evaluation x w := by
  have heval (u : Fin (r.len + 1)) : evaluation x u =
      x.value (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) (SimplexCategory.const r ⦋1⦌ 0) (𝟙 r) := by
    simpa only [evaluation, SimplexCategory.const_comp, SimplexCategory.const_apply,
      Category.comp_id] using
      x.vertical (SimplexCategory.const ⦋0⦌ r u) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
        (SimplexCategory.const r ⦋1⦌ 0) (𝟙 r)
  exact (heval v).trans (heval w).symm

private def label (x : diagonalRow _⦋0⦌) : ⦋1⦌ ⟶ ⦋1⦌ := evaluation x 0

private theorem label_face (x : diagonalRow _⦋1⦌) (i : Fin 2) :
    label (diagonalRow.δ i x) = evaluation x ((SimplexCategory.δ i).toOrderHom 0) := by
  change evaluation (DiagonalSimplex.pull (SimplexCategory.δ i) x) 0 = _
  simp only [evaluation, DiagonalSimplex.pull, SimplexCategory.const_comp]

private def componentLabel : diagonalRow.π₀ → (⦋1⦌ ⟶ ⦋1⦌) :=
  SSet.π₀.lift label (by
    intro x y e
    calc
      label x = label (diagonalRow.δ 1 e.edge) := congrArg label e.src_eq.symm
      _ = evaluation e.edge ((SimplexCategory.δ 1).toOrderHom 0) := label_face _ _
      _ = evaluation e.edge ((SimplexCategory.δ 0).toOrderHom 0) := evaluation_eq _ _ _
      _ = label (diagonalRow.δ 0 e.edge) := (label_face _ _).symm
      _ = label y := congrArg label e.tgt_eq)

private def vertex (h : ⦋1⦌ ⟶ ⦋1⦌) : diagonalRow _⦋0⦌ :=
  { value := fun i x _ _ => x ≫ i ≫ h
    horizontal := by intros; simp only [Category.assoc]
    vertical := by intros; rfl
    cosimplicial := by intros; simp only [Category.assoc] }

private theorem label_component (h : ⦋1⦌ ⟶ ⦋1⦌) :
    componentLabel (SSet.π₀.mk (vertex h)) = h := by
  unfold componentLabel
  rw [SSet.π₀.lift_mk]
  simp [label, evaluation, vertex]

private def code (i : Fin 3) : ⦋1⦌ ⟶ ⦋1⦌ :=
  if i.val = 0 then SimplexCategory.const ⦋1⦌ ⦋1⦌ 0
  else if i.val = 1 then 𝟙 ⦋1⦌
  else SimplexCategory.const ⦋1⦌ ⦋1⦌ 1

private theorem code_injective : Function.Injective code := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private def refLabel : pointwiseRow.π₀ → Fin 2 :=
  SSet.π₀.lift (fun x => x.toOrderHom 0) (by
    intro x y e
    have hx : e.edge = x := e.src_eq
    have hy : e.edge = y := e.tgt_eq
    exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) (hx.symm.trans hy))

private theorem refLabel_injective : Function.Injective refLabel := by
  intro x y h
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  apply congrArg SSet.π₀.mk
  apply SimplexCategory.Hom.ext_zero_left
  exact h

end OMA.S_mo_261579

open OMA.S_mo_261579

theorem OMA.solution : type_of% @OMA.S_mo_261579.main := by
  rintro ⟨e⟩
  let f (i : Fin 3) : Fin 2 := refLabel (e (SSet.π₀.mk (vertex (code i))))
  have hf : Function.Injective f := by
    intro i j h
    have he := e.injective (refLabel_injective h)
    apply code_injective
    simpa only [label_component] using congrArg componentLabel he
  have h := Fintype.card_le_of_injective f hf
  simp at h
