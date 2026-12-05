import OMAStatements.S_mo_34949

open OMA.S_mo_34949

theorem OMA.solution : type_of% @OMA.S_mo_34949.main := by
  rintro ⟨n,f,⟨i,hi,hei⟩,⟨j,hj,hej⟩,⟨k,hk,hek⟩⟩
  have hij : i ≠ j := by
    rintro rfl
    rw [hei,Function.update_self] at hj
    contradiction
  have heii : f 2 i = true := by
    rw [hej,Function.update_of_ne hij,hei,Function.update_self]
  have hejj : f 2 j = true := by rw [hej,Function.update_self]
  have hfj : f 0 j = false := by
    rwa [hei,Function.update_of_ne hij.symm] at hj
  have hik : i=k := by
    by_contra hne
    rw [hek,Function.update_of_ne hne,hi] at heii
    contradiction
  have hjk : j=k := by
    by_contra hne
    rw [hek,Function.update_of_ne hne,hfj] at hejj
    contradiction
  exact hij (hik.trans hjk.symm)
