import OMAStatements.S_arxiv_1906_09006

namespace OMA.X_arxiv_1906_09006
open OMA.S_arxiv_1906_09006
def unary : Operad where
  ops n := PLift (n = 1)
  unit := ⟨rfl⟩
  comp := fun {k} {j} c d => ⟨by
    obtain rfl := c.down
    simp [fun i => (d i).down]⟩
  relabel := fun e h => ⟨(Fintype.card_fin _ ▸ Fintype.card_fin _ ▸ Fintype.card_congr e).symm.trans h.down⟩
  relabel_refl := by intros; apply Subsingleton.elim
  relabel_trans := by intros; apply Subsingleton.elim
  comp_relabel := by intros; apply Subsingleton.elim
  unit_comp := by intros; apply Subsingleton.elim
  comp_unit := by intros; apply Subsingleton.elim
  assoc := by intros; apply Subsingleton.elim
end OMA.X_arxiv_1906_09006

open OMA.S_arxiv_1906_09006 OMA.X_arxiv_1906_09006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro H
  let first : EndOp unary 2 := ⟨fun _ x => x 0,fun _ _ _ _ => rfl⟩
  obtain ⟨c,_⟩ := (H unary 2).surjective first
  exact (by decide : (2:ℕ) ≠ 1) c.down
