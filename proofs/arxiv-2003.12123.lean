import OMAStatements.S_arxiv_2003_12123

namespace OMA.X_arxiv_2003_12123

open OMA.S_arxiv_2003_12123

private theorem inc_symm {n} {lt : Fin n → Fin n → Prop} {a b} (h : Inc lt a b) :
    Inc lt b a := ⟨h.1.symm, h.2.2, h.2.1⟩

end OMA.X_arxiv_2003_12123

open OMA.S_arxiv_2003_12123 OMA.X_arxiv_2003_12123

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  rintro n lt ⟨hord, _, hinc⟩
  constructor
  · rintro ⟨a, b, c, d, hba, hcb, had, hdc⟩
    have hdb : Inc lt d b := by
      refine ⟨?_, fun h ↦ had.2.2 (hord.trans _ _ _ h hba),
        fun h ↦ hdc.2.2 (hord.trans _ _ _ hcb h)⟩
      rintro rfl
      exact had.2.2 hba
    exact (hinc d c b hcb hdc hdb).2.not_ge (hinc d b a hba hdb (inc_symm had)).1.le
  · rintro ⟨a, b, c, d, hba, hdc, hcb, had⟩
    have hbd : Inc lt b d := by
      refine ⟨?_, fun h ↦ hcb.2.2 (hord.trans _ _ _ h hdc),
        fun h ↦ had.2.2 (hord.trans _ _ _ h hba)⟩
      rintro rfl
      exact hcb.2.2 hdc
    exact (hinc d b a hba (inc_symm hbd) (inc_symm had)).1.not_ge
      (hinc b d c hdc hbd (inc_symm hcb)).1.le
