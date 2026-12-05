import OMAStatements.S_mo_292173

open LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_292173.main := by
  intro F G X _ _ _ _ _ V _ _ _ g stalk T act
  let P (x : X) := (LinearMap.proj x : (∀ i,V i) →ₗ[F] V x).comp T
  let J (x : X) := LinearMap.single F V x
  have decomp : T = ∑ x,(J x).comp (P x) := by
    apply LinearMap.ext
    intro s
    simpa [J,P,LinearMap.sum_apply,LinearMap.single_apply] using (LinearMap.sum_single_apply V (T s)).symm
  have trans (x y : X) (h : y=x) (v : V x) : Pi.single x v y =
      (cast (congrArg (fun z => V x →ₗ[F] V z) h.symm) (LinearMap.id : V x →ₗ[F] V x)) v := by
    subst y
    simp
  calc
    _ = ∑ x,LinearMap.trace F (∀ i,V i) ((J x).comp (P x)) := by
      conv_lhs => rw [decomp,map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [LinearMap.trace_comp_comm' (P x) (J x)]
      split_ifs with hx
      · apply congrArg
        apply LinearMap.ext
        intro v
        change T (Pi.single x v) x = _
        rw [act,trans x _ hx]
        rfl
      · have hz : (P x).comp (J x)=0 := by
          apply LinearMap.ext
          intro v
          change T (Pi.single x v) x = 0
          rw [act,Pi.single_eq_of_ne hx,map_zero]
        rw [hz,map_zero]
