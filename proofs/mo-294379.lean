import OMAStatements.S_mo_294379

open OMA.S_mo_294379 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294379.main) := by
  intro H
  let e : Space Unit ≃ₜ unitInterval := {
    toFun := fun f => f.1 ()
    invFun := fun t => ⟨fun _ => t, upperSemicontinuous_const⟩
    left_inv := fun f => Subtype.ext (funext fun i => by cases i; rfl)
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_apply ()).comp continuous_subtype_val
    continuous_invFun := (continuous_pi fun _ => continuous_id).subtype_mk _ }
  let m : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨h,hh⟩ := H Unit (e.symm 0) (e.symm m)
  let g := e.symm.trans (h.trans e)
  have eq : g 0 = m := by simp [g,hh]
  rcases g.continuous.strictMono_of_inj_boundedOrder' g.injective with hm | hm
  · obtain ⟨a,ha⟩ := g.surjective 0
    have hle : g 0 ≤ g a := hm.monotone a.2.1
    rw [eq,ha] at hle
    change (1/2:ℝ) ≤ 0 at hle
    norm_num at hle
  · obtain ⟨a,ha⟩ := g.surjective 1
    have hle : g a ≤ g 0 := hm.antitone a.2.1
    rw [eq,ha] at hle
    change (1:ℝ) ≤ 1/2 at hle
    norm_num at hle
