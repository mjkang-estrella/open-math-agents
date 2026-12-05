import OMAStatements.S_mo_408019

theorem OMA.solution : type_of% @OMA.S_mo_408019.main := by
  classical
  intro W H X Y _ _ _ _ α β f b hcomm
  constructor
  · rintro ⟨lift, hleft, hright⟩
    have hα (w : W) : lift (α w) = f w := DFunLike.congr_fun hleft w
    have hβ (h : H) : β (lift h) = b h := DFunLike.congr_fun hright h
    refine ⟨fun h => ⟨lift h, hβ h⟩, ?_, ?_⟩
    · intro w hw
      rw [← hα, hw, map_one]
    · intro t ht htf
      let d (h : H) : β.ker :=
        ⟨lift h * (t h)⁻¹, by simp [MonoidHom.mem_ker, hβ, ht]⟩
      refine ⟨d, fun w => ?_, fun u v => ?_⟩
      · apply Subtype.ext
        change lift (α w) * (t (α w))⁻¹ = 1
        rw [hα, htf, mul_inv_cancel]
      · change (lift u * (t u)⁻¹) * (t u * (lift v * (t v)⁻¹) * (t u)⁻¹) *
          (t u * t v * (t (u * v))⁻¹) = lift (u * v) * (t (u * v))⁻¹
        rw [map_mul]
        group
  · rintro ⟨himage, hkernel, hcorrect⟩
    have hconst {u v : W} (he : α u = α v) : f u = f v := by
      have hz := hkernel (u⁻¹ * v) (by simp [he])
      have hf : (f u)⁻¹ * f v = 1 := by simpa using hz
      simpa [mul_assoc] using (congrArg (fun z => f u * z) hf).symm
    have hcomm' (w : W) : β (f w) = b (α w) := DFunLike.congr_fun hcomm w
    let t (h : H) : X :=
      if hh : ∃ w : W, α w = h then f hh.choose else (himage h).choose
    have ht (h : H) : β (t h) = b h := by
      unfold t
      split
      · rename_i hh
        rw [hcomm', hh.choose_spec]
      · exact (himage h).choose_spec
    have htf (w : W) : t (α w) = f w := by
      unfold t
      have hn : ∃ v : W, α v = α w := ⟨w, rfl⟩
      rw [dif_pos hn]
      exact hconst hn.choose_spec
    obtain ⟨d, hdα, hd⟩ := hcorrect t ht htf
    let F (h : H) : X := (d h : X) * t h
    have hmul (u v : H) : F (u * v) = F u * F v := by
      symm
      calc
        F u * F v =
            ((d u : X) * (t u * d v * (t u)⁻¹) *
              (t u * t v * (t (u * v))⁻¹)) * t (u * v) := by dsimp [F]; group
        _ = F (u * v) := by rw [hd]
    refine ⟨MonoidHom.mk' F hmul, MonoidHom.ext fun w => ?_, MonoidHom.ext fun h => ?_⟩
    · change (d (α w) : X) * t (α w) = f w
      rw [hdα w, Subgroup.coe_one, one_mul, htf]
    · change β ((d h : X) * t h) = b h
      simp [show β (d h : X) = 1 from (d h).prop, ht]
