import OMAStatements.S_mo_313721

namespace OMA.X_mo_313721
open OMA.S_mo_313721

lemma total {V : Type*} (ps : List (List V)) (h : ∀ p ∈ ps, p ≠ []) :
    edgeCount ps + ps.length = ps.flatten.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have H := ih (fun q hq => h q (by simp [hq]))
    have hl : 0 < p.length := List.length_pos_iff.mpr hp
    simp only [edgeCount, List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
      List.length_append] at H ⊢
    omega

lemma size {V : Type*} [Fintype V] (p : List V) (hn : p.Nodup) (hall : ∀ v, v ∈ p) :
    p.length = Fintype.card V := by
  classical
  have hu : p.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hall)
  rw [← List.toFinset_card_of_nodup hn, hu, Finset.card_univ]

end OMA.X_mo_313721

open OMA.S_mo_313721 OMA.X_mo_313721

theorem OMA.solution : type_of% @OMA.S_mo_313721.main := by
  intro V _ _ G
  have hc := Fintype.card_pos (α := V)
  have eqn (ps : List (List V)) (h : IsSpanningPathCollection G ps) :
      edgeCount ps + ps.length = Fintype.card V :=
    (total ps fun p hp => (h.1 p hp).1).trans (size _ h.2.1 h.2.2)
  constructor
  · intro ps h
    have he := eqn ps h
    cases ps with
    | nil => simp [edgeCount] at he; omega
    | cons p ps => simp only [List.length_cons] at he; omega
  · constructor
    · rintro ⟨ps,h,he⟩
      have hv := eqn ps h
      have hl : ps.length = 1 := by omega
      obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp hl
      exact ⟨p,(h.1 p (by simp)).2,by simpa using h.2.1,by simpa using h.2.2⟩
    · rintro ⟨p,hp,hn,ha⟩
      have hl := size p hn ha
      have hne : p ≠ [] := by intro he; simp [he] at hl; omega
      refine ⟨[p], ?_, ?_⟩
      · exact ⟨by simpa using And.intro hne hp, by simpa using hn, by simpa using ha⟩
      · simp [edgeCount, hl]
