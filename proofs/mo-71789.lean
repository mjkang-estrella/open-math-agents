import OMAStatements.S_mo_71789

open CategoryTheory Limits Filter

namespace OMA.X_mo_71789

private noncomputable def diagram : ℕ ⥤ AddCommGrpCat where
  obj _ := AddCommGrpCat.of ℤ
  map {n m} _ := if n=m then 𝟙 _ else 0
  map_id n := if_pos rfl
  map_comp {n m k} f g := by
    have hf : n ≤ m := leOfHom f
    have hg : m ≤ k := leOfHom g
    by_cases he : n=k
    · subst k
      have hm : n=m := le_antisymm hf hg
      subst m
      simp
    · by_cases hy : n=m <;> by_cases hz : m=k <;> simp [he,hy,hz] at *

private noncomputable def cocone : Cocone diagram where
  pt := AddCommGrpCat.of PUnit
  ι :=
    { app := fun _ => 0
      naturality := by intros; simp }

private noncomputable def isColimit : IsColimit cocone where
  desc _ := 0
  fac s n := by
    have he := s.w (homOfLE (Nat.le_succ n))
    change (if n=n+1 then (𝟙 (AddCommGrpCat.of ℤ)) else 0) ≫ s.ι.app (n+1) = s.ι.app n at he
    change (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of PUnit) ≫
      (0 : AddCommGrpCat.of PUnit ⟶ s.pt) = s.ι.app n
    rw [zero_comp]
    rw [if_neg (Nat.ne_of_lt (Nat.lt_succ_self n))] at he
    let g : AddCommGrpCat.of ℤ ⟶ s.pt := s.ι.app (n+1)
    change (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) ≫ g = s.ι.app n at he
    exact (show (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) ≫ g = 0 from zero_comp).symm.trans he
  uniq s f _ := by
    change f = (0 : AddCommGrpCat.of PUnit ⟶ s.pt)
    exact (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)).eq_of_src _ _

end OMA.X_mo_71789

open OMA.X_mo_71789 in
theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T _ h
  have ht := h diagram cocone isColimit
  change Tendsto (fun _ : ℕ => AddCommGrpCat.of ℤ) atTop (nhds (AddCommGrpCat.of PUnit)) at ht
  have he := tendsto_const_nhds_iff.mp ht
  have hn : Nontrivial (AddCommGrpCat.of ℤ) := inferInstanceAs (Nontrivial ℤ)
  have hb : Nontrivial (AddCommGrpCat.of PUnit) := he ▸ hn
  exact (not_nontrivial_iff_subsingleton.mpr (inferInstanceAs (Subsingleton PUnit))) hb
