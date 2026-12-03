import OMAStatements.S_mo_433010

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _
  have hset : Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2)) =
      {f : A → ZMod 2 | f 0 = 0} ∩
        ((⋂ a : A, ⋂ b : A, {f : A → ZMod 2 | f (a + b) = f a + f b}) ∩
          (⋂ a : A, ⋂ b : A, {f : A → ZMod 2 | f (a * b) = f a * f b})) := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨map_zero φ, fun a b => map_add φ a b, fun a b => map_mul φ a b⟩
    · rintro ⟨h0, hadd, hmul⟩
      exact ⟨{ toFun := f, map_mul' := hmul, map_zero' := h0, map_add' := hadd }, rfl⟩
  have hclosed : IsClosed (Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2))) := by
    rw [hset]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (continuous_apply 0) continuous_const
    · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hc : Continuous (fun f : A → ZMod 2 => (f a, f b)) :=
        (continuous_apply a).prodMk (continuous_apply b)
      have h2 : Continuous (fun f : A → ZMod 2 => f a + f b) :=
        (continuous_of_discreteTopology (f := fun p : ZMod 2 × ZMod 2 => p.1 + p.2)).comp hc
      exact isClosed_eq (continuous_apply _) h2
    · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hc : Continuous (fun f : A → ZMod 2 => (f a, f b)) :=
        (continuous_apply a).prodMk (continuous_apply b)
      have h2 : Continuous (fun f : A → ZMod 2 => f a * f b) :=
        (continuous_of_discreteTopology (f := fun p : ZMod 2 × ZMod 2 => p.1 * p.2)).comp hc
      exact isClosed_eq (continuous_apply _) h2
  refine ⟨hclosed, hclosed.isCompact, ?_⟩
  intro φ ψ h
  have key : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
  ext a
  apply key
  have := congrArg (fun s : Set A => a ∈ s) h
  simpa using this
