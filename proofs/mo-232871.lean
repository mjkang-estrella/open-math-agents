import OMAStatements.S_mo_232871

open OMA.S_mo_232871
theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    ext <;> simp [shear] <;> abel
  · intro x
    simp [shear]
  · intro f h
    have h1 := congrArg Prod.snd (congrFun h (u,0))
    have h2 := congrArg Prod.snd (congrFun h (0,0))
    change u = f 0 at h1
    change 0 = f 0 at h2
    simpa [h1.trans h2.symm] using hu
  · intro f h
    have h1 := congrArg Prod.fst (congrFun h (u,0))
    have h2 := congrArg Prod.fst (congrFun h (0,0))
    simp [shear] at h1 h2
    exact hu (h1.trans h2.symm)
