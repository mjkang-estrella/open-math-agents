import OMAStatements.S_mo_415111

open Finset OMA.S_mo_415111

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415111.main) := by
  classical
  intro h
  let d : {S : Finset (Fin 3) // S.card = 2} → ℝ := fun _ => -1
  have hm : Majorizes d d := ⟨fun _ => le_rfl, rfl⟩
  obtain ⟨A, hA, _, he⟩ := (h 3 2 (by decide) (by decide) d d).2 hm
  let w := hA.eigenvalues
  have hprod (S : {S : Finset (Fin 3) // S.card = 2}) : ∏ i ∈ S.val, w i = -1 := by
    have hp : (∏ i ∈ S.val, w i) ∈ eigProdMultiset hA 2 :=
      Multiset.mem_map.mpr ⟨S, by simp, rfl⟩
    rw [he] at hp
    obtain ⟨_, _, hh⟩ := Multiset.mem_map.mp hp
    exact hh.symm
  have h01 : w 0 * w 1 = -1 := by
    simpa using hprod ⟨{0, 1}, by decide⟩
  have h02 : w 0 * w 2 = -1 := by
    simpa using hprod ⟨{0, 2}, by decide⟩
  have h12 : w 1 * w 2 = -1 := by
    simpa using hprod ⟨{1, 2}, by decide⟩
  have hh : (w 0 * w 1 * w 2) ^ 2 = -1 := by
    calc
      _ = (w 0 * w 1) * (w 0 * w 2) * (w 1 * w 2) := by ring
      _ = -1 := by rw [h01, h02, h12]; norm_num
  nlinarith only [hh, sq_nonneg (w 0 * w 1 * w 2)]
