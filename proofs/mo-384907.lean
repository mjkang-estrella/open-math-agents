import OMAStatements.S_mo_384907

theorem OMA.solution : type_of% @OMA.S_mo_384907.main := by
  intro k _ _ G _ α hc _ a g ha x hx
  let b := g * a * g⁻¹
  let y := g⁻¹ * x * g
  change x * b = b * x at hx
  change α x b = α b x
  have hxy : x * g = g * y := by dsimp [y]; group
  have hbg : b * g = g * a := by dsimp [b]; group
  have hya : y * a = a * y := calc
    _ = g⁻¹ * (x * b) * g := by dsimp [b, y]; group
    _ = g⁻¹ * (b * x) * g := by rw [hx]
    _ = _ := by dsimp [b, y]; group
  have hr := ha y hya
  have e₃ : α x g * α (g * y) a = α x (b * g) * α g a := by
    simpa only [hxy, hbg] using hc x g a
  have e₄ : α b g * α (g * a) y = α b (x * g) * α g y := by
    simpa only [hxy, hbg] using hc b g y
  apply mul_right_cancel (b := α (x * b) g * (α g a * α g y))
  calc
    _ = (α x b * α (x * b) g) * (α g a * α g y) := by ac_rfl
    _ = (α x (b * g) * α b g) * (α g a * α g y) := by rw [hc]
    _ = (α x (b * g) * α g a) * (α b g * α g y) := by ac_rfl
    _ = (α x g * α (g * y) a) * (α b g * α g y) := by rw [← e₃]
    _ = (α x g * α b g) * (α g y * α (g * y) a) := by ac_rfl
    _ = (α x g * α b g) * (α g (y * a) * α y a) := by rw [hc]
    _ = (α x g * α b g) * (α g (a * y) * α a y) := by rw [hya, hr]
    _ = (α x g * α b g) * (α g a * α (g * a) y) := by rw [hc]
    _ = (α x g * α g a) * (α b g * α (g * a) y) := by ac_rfl
    _ = (α x g * α g a) * (α b (x * g) * α g y) := by rw [e₄]
    _ = (α b (x * g) * α x g) * (α g a * α g y) := by ac_rfl
    _ = (α b x * α (b * x) g) * (α g a * α g y) := by rw [hc b x g]
    _ = _ := by rw [hx]; ac_rfl
