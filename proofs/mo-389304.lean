import OMAStatements.S_mo_389304

open OMA.S_mo_389304
theorem OMA.solution : type_of% @OMA.S_mo_389304.main := by
  intro X _ _ _ T M h₀ hsem _ hM
  have hup (t) (x : X) : ‖T t x‖ ≤ M*‖x‖ :=
    ((T t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg x))
  have hb (x : X) : BddAbove (Set.range fun t => ‖T t x‖) :=
    ⟨M*‖x‖, fun _ ⟨t,ht⟩ => ht ▸ hup t x⟩
  have hle (t) (x : X) : ‖T t x‖ ≤ orbitNorm T x := le_ciSup (hb x) t
  refine ⟨fun x => ⟨?_, ciSup_le fun t => hup t x⟩, ?_, ?_, ?_, ?_⟩
  · simpa [h₀] using hle 0 x
  · intro x y
    apply ciSup_le
    intro t
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hle t x) (hle t y))
  · intro a x
    simp only [orbitNorm, map_smul, norm_smul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg a) _).symm
  · intro t x
    apply ciSup_le
    intro s
    simpa [hsem] using hle (s+t) x
  · intro p hdom hcontr x
    exact ciSup_le fun t => (hdom _).trans (hcontr t x)
