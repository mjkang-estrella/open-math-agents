import OMAStatements.S_mo_331096

namespace OMA.X_mo_331096
open OMA.S_mo_331096 Finset
lemma stage_iff {d} (j : Fin d) (s : Controls j) (x y : Word d) :
    stage j s x = y ↔ ∀ p : Switch j,
      (fun v => readPair x p (sourceSide (s p) v)) = readPair y p := by
  classical
  constructor
  · intro e p
    funext v
    have h := congrFun e (Function.update p.val j v)
    have hp : switchAt j (Function.update p.val j v) = p := by
      apply Subtype.ext; simp [switchAt,Function.update_idem,Function.update_eq_self_iff,p.property]
    simpa only [stage,hp,Function.update_self,readPair] using h
  · intro e
    funext v
    have hp : Function.update (switchAt j v).val j (v j) = v := by simp [switchAt]
    exact (congrFun (e (switchAt j v)) (v j)).trans (congrArg y hp)
lemma stage_count {d} (j : Fin d) (x y : Word d) :
    (∑ s : Controls j, if stage j s x = y then 1 else 0) = transfer j x y := by
  classical
  let ok (p : Switch j) (b : Bool) := (fun v => readPair x p (sourceSide b v)) = readPair y p
  have cnt (p) : pairCount (readPair x p) (readPair y p) = ∑ b : Bool, if ok p b then 1 else 0 := by
    simp [Fintype.sum_bool,ok,pairCount,sourceSide,add_comm]
  unfold transfer
  simp_rw [cnt]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  by_cases h : ∀ p, ok p (s p)
  · simp [(stage_iff j s x y).mpr h,h]
  · have nh := h
    push_neg at nh
    obtain ⟨p,hp⟩ := nh
    rw [if_neg (fun e => h ((stage_iff j s x y).mp e)),Finset.prod_eq_zero (mem_univ p) (by simp [hp])]
lemma compute {d} (js : List (Fin d)) (x y : Word d) : multiplicity js x y = recurrence js x y := by
  classical
  induction js generalizing y with
  | nil =>
    change (∑ _ : Unit, if x=y then 1 else 0) = _
    simp [recurrence]
  | cons j js ih =>
    change (∑ a : Controls j × Settings js, if stage j a.1 (run js a.2 x) = y then 1 else 0) =
      ∑ z : Word d, recurrence js x z * transfer j z y
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [stage_count,← ih]
    unfold OMA.S_mo_331096.multiplicity count
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    simp [ite_mul]
end OMA.X_mo_331096
open OMA.X_mo_331096 in
theorem OMA.solution : type_of% @OMA.S_mo_331096.main := by
  intro d w y _
  exact compute _ _ _
