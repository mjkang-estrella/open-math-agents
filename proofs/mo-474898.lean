import OMAStatements.S_mo_474898

open OMA.S_mo_474898

namespace OMA.X_mo_474898

private def xvar {M : Type*} : Term (Option M) := .var none
private def literal {M : Type*} (x : M) : Term (Option M) := .var (some x)

private theorem decomp {M : Type*} (A : PRAModel M) (x : M) :
    x=A.zero ∨ A.succ (A.pred x)=x := by
  let p : Formula (Option M) := .disj (.equal xvar .zero)
    (.equal (.succ (.pred xvar)) xvar)
  have h : ∀ y : M, p.holds A.toOperations (fun v => v.getD y) :=
    A.induction_qf p (Or.inl rfl) (by
      intro y _
      exact Or.inr (congrArg A.succ (A.pred_succ y)))
  exact h x

private theorem add_succ_left {M : Type*} (A : PRAModel M) (x y : M) :
    A.add (A.succ x) y = A.succ (A.add x y) := by
  let p : Formula (Option M) := .equal
    (.add (.succ (literal x)) xvar) (.succ (.add (literal x) xvar))
  have h : ∀ z : M, p.holds A.toOperations (fun v => v.getD z) := A.induction_qf p
    (by change A.add (A.succ x) A.zero = A.succ (A.add x A.zero); rw [A.add_zero,A.add_zero])
    (by
      intro z hz
      change A.add (A.succ x) z = A.succ (A.add x z) at hz
      change A.add (A.succ x) (A.succ z) = A.succ (A.add x (A.succ z))
      rw [A.add_succ,A.add_succ,hz])
  exact h y

private theorem zero_add {M : Type*} (A : PRAModel M) (y : M) : A.add A.zero y = y := by
  let p : Formula (Option M) := .equal (.add .zero xvar) xvar
  have h : ∀ z : M, p.holds A.toOperations (fun v => v.getD z) := A.induction_qf p
    (A.add_zero A.zero) (by
      intro z hz
      change A.add A.zero z = z at hz
      change A.add A.zero (A.succ z) = A.succ z
      rw [A.add_succ,hz])
  exact h y

private theorem subtraction_add {M : Type*} (A : PRAModel M) (x y : M) :
    A.sub x y ≠ A.zero → A.add (A.sub x y) y = x := by
  let t : Term (Option M) := .sub (literal x) xvar
  let p : Formula (Option M) := .implies (.implies (.equal t .zero) .falsum)
    (.equal (.add t xvar) (literal x))
  have h : ∀ z : M, p.holds A.toOperations (fun v => v.getD z) := A.induction_qf p
    (by
      intro _
      change A.add (A.sub x A.zero) A.zero = x
      rw [A.add_zero,A.sub_zero])
    (by
      intro z hz hnon
      change A.sub x z ≠ A.zero → A.add (A.sub x z) z = x at hz
      change A.sub x (A.succ z) ≠ A.zero at hnon
      change A.add (A.sub x (A.succ z)) (A.succ z) = x
      rw [A.sub_succ] at hnon ⊢
      have hn : A.sub x z ≠ A.zero := by
        intro he
        exact hnon (he ▸ A.pred_zero)
      have he := (decomp A (A.sub x z)).resolve_left hn
      rw [A.add_succ, ← add_succ_left, he, hz hn])
  exact h y

end OMA.X_mo_474898

open OMA.X_mo_474898 in
theorem OMA.solution : type_of% @OMA.S_mo_474898.main := by
  intro M A
  have hpred (a : M) (h : A.pred a = A.succ A.zero) :
      a = A.succ (A.succ A.zero) := by
    have ha : a ≠ A.zero := by
      intro he
      rw [he,A.pred_zero] at h
      exact A.succ_ne_zero _ h.symm
    exact ((decomp A a).resolve_left ha).symm.trans (congrArg A.succ h)
  have hsub (x y : M) (h : A.sub (A.succ x) y = A.succ A.zero) : x=y := by
    have he := subtraction_add A (A.succ x) y (h ▸ A.succ_ne_zero A.zero)
    rw [h,add_succ_left,zero_add] at he
    exact (A.succ_inj he).symm
  refine ⟨?_,hsub,hpred⟩
  intro x y h
  unfold PRAModel.lessTerm at h
  rw [A.sub_succ] at h
  have hsign (a : M) (ha : A.sign a = A.zero) : a=A.zero := by
    by_contra hh
    have he := (decomp A a).resolve_left hh
    rw [← he,A.sign_succ] at ha
    exact A.succ_ne_zero _ ha
  have hzero := hsign _ h
  rcases decomp A (A.sub (A.succ x) y) with he | he
  · left
    unfold PRAModel.lessTerm
    rw [he,A.sign_zero]
  · right
    exact hsub x y (he.symm.trans (congrArg A.succ hzero))
