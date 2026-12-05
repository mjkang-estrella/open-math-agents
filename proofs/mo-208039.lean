import OMAStatements.S_mo_208039

open OMA.S_mo_208039

theorem OMA.solution : type_of% @OMA.S_mo_208039.main := by
  intro dx dy dt hx hy ht
  have h : step dx dy dt (step dx dy dt origin) (-1) 1 = -(dy*dt/(2*dx)) := by
    norm_num [step,origin] <;> ring
  refine ⟨h,?_⟩
  rintro ⟨p,hp,hstep,hn⟩
  have e : p 2 = step dx dy dt (step dx dy dt origin) := by rw [hstep 1,hstep 0,hp]
  have hh := hn 2 (-1) 1
  rw [e,h] at hh
  have ht' : 0 < dy*dt/(2*dx) := by positivity
  linarith
