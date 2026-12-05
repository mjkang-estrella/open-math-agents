import OMAStatements.S_mo_202601
import Mathlib

open OMA.S_mo_202601 SimpleGraph

namespace OMA.X_mo_202601

private lemma reachable_of_commute {G : Type} [Group G] (x y : {g : G // g ≠ 1})
    (h : (x : G) * y = y * x) : (commGraph G).Reachable x y := by
  by_cases he : x = y
  · subst y
    exact SimpleGraph.Reachable.refl x
  · exact Adj.reachable ⟨he, Or.inl h⟩

end OMA.X_mo_202601

open OMA.X_mo_202601

theorem OMA.solution : type_of% @OMA.S_mo_202601.main := by
  constructor
  · intro G _ z hz hc
    let a : {x : G // x ≠ 1} := ⟨z, hz⟩
    have hr (w : {x : G // x ≠ 1}) : (commGraph G).Reachable a w :=
      reachable_of_commute _ _ ((Subgroup.mem_center_iff.mp hc w).symm)
    let : Nonempty {g : G // g ≠ 1} := ⟨a⟩
    exact ⟨fun u w => (hr u).symm.trans (hr w)⟩
  · intro H K _ _ _ _
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    obtain ⟨k, hk⟩ := exists_ne (1 : K)
    let a : {g : H × K // g ≠ 1} := ⟨(h, 1), fun he => hh (congrArg Prod.fst he)⟩
    let b : {g : H × K // g ≠ 1} := ⟨(1, k), fun he => hk (congrArg Prod.snd he)⟩
    have hr (w : {g : H × K // g ≠ 1}) : (commGraph (H × K)).Reachable a w := by
      have hab : (commGraph (H × K)).Reachable a b := reachable_of_commute _ _ (by simp [a, b])
      by_cases hw : w.val.1 = 1
      · exact reachable_of_commute _ _ (by ext <;> simp [a, hw])
      · let c : {g : H × K // g ≠ 1} :=
          ⟨(w.val.1, 1), fun he => hw (congrArg Prod.fst he)⟩
        have hbc : (commGraph (H × K)).Reachable b c := reachable_of_commute _ _ (by simp [b, c])
        have hcw : (commGraph (H × K)).Reachable c w := reachable_of_commute _ _ (by ext <;> simp [c])
        exact hab.trans (hbc.trans hcw)
    let : Nonempty {g : H × K // g ≠ 1} := ⟨a⟩
    exact ⟨fun u w => (hr u).symm.trans (hr w)⟩
