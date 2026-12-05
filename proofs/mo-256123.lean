import OMAStatements.S_mo_256123

theorem OMA.solution : type_of% @OMA.S_mo_256123.main := by
  intro R _
  constructor
  · intro sep I a
    let S : Submodule R R := I
    let Q := S.mkQ
    have ker (r : R) : Q r = 0 ↔ r ∈ I := by
      change r ∈ LinearMap.ker Q ↔ r ∈ S
      rw [Submodule.ker_mkQ]
    constructor
    · intro ha b hb
      exact hb a ha
    · intro ha
      by_contra hn
      let f : R →ₗ[R] R ⧸ S :=
        { toFun := fun r => r • Q a
          map_add' := fun r s => add_smul r s _
          map_smul' := fun r s => mul_smul r s _ }
      have hf : f ≠ 0 := by
        intro he
        apply hn
        apply (ker a).mp
        have h := DFunLike.congr_fun he 1
        change (1 : R) • Q a = 0 at h
        simpa only [one_smul] using h
      obtain ⟨h, hh⟩ := sep I R f 0 hf
      let b := h (Q 1)
      have he (r : R) : h (Q r) = r * b := by
        have h₁ : Q r = r • Q 1 := by rw [← map_smul, smul_eq_mul, mul_one]
        rw [h₁, map_smul]
        rfl
      have hz : h (Q a) = 0 := by
        rw [he]
        apply ha b
        intro x hx
        rw [← he, (ker x).mpr hx, map_zero]
      apply hh
      apply LinearMap.ext
      intro r
      change h (r • Q a) = h 0
      rw [map_smul, hz, smul_zero, map_zero]
  · intro ann I M _ _ f g hne
    let S : Submodule R R := I
    let Q := S.mkQ
    obtain ⟨m, hm⟩ : ∃ m, f m ≠ g m := by
      by_contra! h
      exact hne (LinearMap.ext h)
    obtain ⟨a, ha⟩ := S.mkQ_surjective (f m - g m)
    have ha' : a ∉ I := by
      intro hi
      have h : a ∈ LinearMap.ker Q := by rw [Submodule.ker_mkQ]; exact hi
      exact hm (sub_eq_zero.mp (ha.symm.trans (LinearMap.mem_ker.mp h)))
    have hex : ¬ ∀ b : R, (∀ x ∈ I, x * b = 0) → a * b = 0 :=
      fun h => ha' ((ann I a).2 h)
    push_neg at hex
    obtain ⟨b, hb, hab⟩ := hex
    let u : R →ₗ[R] R :=
      { toFun := fun r => r * b
        map_add' := fun r s => add_mul r s b
        map_smul' := fun r s => mul_assoc r s b }
    have hu : S ≤ u.ker := fun r hr => LinearMap.mem_ker.mpr (hb r hr)
    let h := S.liftQ u hu
    refine ⟨h, fun he => ?_⟩
    have hm' : h (f m) = h (g m) := DFunLike.congr_fun he m
    apply hab
    change u a = 0
    have hh : h (Q a) = u a := DFunLike.congr_fun (Submodule.liftQ_mkQ S u hu) a
    rw [← hh, ha, map_sub, hm', sub_self]
