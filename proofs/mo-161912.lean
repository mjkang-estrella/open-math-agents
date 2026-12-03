import OMAStatements.S_mo_161912

namespace OMA.X_mo_161912

open OMA.S_mo_161912

universe u v w z

theorem eval_map {C : Type u} {S : Signature C} {X : C → Type v}
    {A : C → Type w} {B : C → Type z} {a : Ops S A} {b : Ops S B}
    {f : ∀ c, A c → B c} (hf : IsHom a b f) (env : ∀ c, X c → A c)
    {c} (t : Tree S X c) :
    f c (eval a env t) = eval b (fun d y => f d (env d y)) t := by
  induction t with
  | leaf => rfl
  | node s t ih =>
    simp only [eval, hf s]
    exact congrArg (b s) (funext ih)

theorem eval_slots {C : Type u} {S : Signature C} {A : C → Type v} {B : C → Type w}
    {a : Ops S A} {b : Ops S B} {f : ∀ c, A c → B c} (hf : IsHom a b f)
    {n : ℕ} {cc : Fin n → C} (x : ∀ i, A (cc i)) {c} (t : Tree S (Slot cc) c) :
    f c (eval a (args x) t) = eval b (args (fun i => f _ (x i))) t := by
  rw [eval_map hf]
  congr 1
  funext d p
  obtain ⟨i, rfl⟩ := p
  rfl

variable {C D : Type u} {M : Multi C} {N : Multi D} {F : MultiMap M N} {P : Alg M}

def mkTree (d : D) (t : Raw F P d) : Carrier F P d := Quotient.mk _ t

noncomputable def quotientAct (F : MultiMap M N) (P : Alg M) : Ops N.sig (Carrier F P) :=
  fun s x => mkTree _ (.node s (fun i => (x i).out))

theorem mk_hom : IsHom OMA.S_mo_161912.Tree.node (quotientAct F P) (mkTree (F := F) (P := P)) := by
  intro s x
  apply Quotient.sound
  apply Rel.node
  intro i
  exact Quotient.exact (Quotient.out_eq (mkTree _ (x i))).symm

theorem quotient_law : Laws N (quotientAct F P) := by
  intro e he x
  let y : ∀ i, Raw F P (e.a i) := fun i => (x i).out
  have h : mkTree _ (eval OMA.S_mo_161912.Tree.node (args y) e.lhs) =
      mkTree _ (eval OMA.S_mo_161912.Tree.node (args y) e.rhs) := Quotient.sound (Rel.equation e he y)
  rw [eval_slots mk_hom, eval_slots mk_hom] at h
  simpa only [y, mkTree, Quotient.out_eq] using h

theorem unit_hom : IsHom P.act (pull F.onGen (quotientAct F P)) (unitMap F P) := by
  intro s x
  have h : mkTree _ (generator F P (P.act s x)) =
      mkTree _ (pull F.onGen OMA.S_mo_161912.Tree.node s (fun i => generator F P (x i))) :=
    Quotient.sound (Rel.action s x)
  rw [pull, eval_slots mk_hom] at h
  exact h

variable (R : Alg N) (f : ∀ c, P.obj c → R.obj (F.onGen.obj c))

def interpretLabel (d : D) : Label F P d → R.obj d
  | .of x => f _ x

def interpret (d : D) : Raw F P d → R.obj d := eval R.act (interpretLabel R f)

theorem interpret_hom : IsHom OMA.S_mo_161912.Tree.node R.act (interpret R f) := fun _ _ => rfl

theorem interpret_respects (hf : IsHom P.act (pull F.onGen R.act) f)
    {d} {x y : Raw F P d} (h : Rel F P x y) : interpret R f d x = interpret R f d y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij
  | node s h ih => exact congrArg (R.act s) (funext ih)
  | equation e he x =>
    rw [eval_slots (interpret_hom R f), eval_slots (interpret_hom R f)]
    apply R.law e he
  | action s x =>
    unfold pull
    rw [eval_slots (interpret_hom R f)]
    exact hf s x

def descend (hf : IsHom P.act (pull F.onGen R.act) f) (d : D) : Carrier F P d → R.obj d :=
  Quotient.lift (interpret R f d) (fun _ _ h => interpret_respects R f hf h)

theorem descend_hom (hf : IsHom P.act (pull F.onGen R.act) f) :
    IsHom (quotientAct F P) R.act (descend R f hf) := by
  intro s x
  change R.act s (fun i => interpret R f _ (x i).out) = _
  apply congrArg (R.act s)
  funext i
  change descend R f hf _ (mkTree _ (x i).out) = descend R f hf _ (x i)
  exact congrArg _ (Quotient.out_eq (x i))

end OMA.X_mo_161912

open OMA.S_mo_161912 OMA.X_mo_161912 in
theorem OMA.solution : type_of% @OMA.S_mo_161912.main := by
  intro C D M N F P
  refine ⟨quotientAct F P, quotient_law, unit_hom, ?_⟩
  intro R f hf
  refine ⟨descend R f hf, ⟨descend_hom R f hf, fun _ _ => rfl⟩, ?_⟩
  rintro g ⟨hg, hunit⟩
  funext d q
  induction q using Quotient.inductionOn with
  | _ t =>
    change g _ (mkTree _ t) = interpret R f _ t
    induction t with
    | leaf x => cases x with | of x => exact hunit _ x
    | node s t ih =>
      rw [mk_hom s, hg s]
      exact congrArg (R.act s) (funext ih)

