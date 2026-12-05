import OMAStatements.S_mo_348763

open CategoryTheory Opposite OMA.S_mo_348763

namespace OMA.X_mo_348763

private def gate (p : (Bool × Bool)ᵒᵖ) : Bool := p.unop.1 && p.unop.2

private theorem gate_mono {p q : (Bool × Bool)ᵒᵖ} (f : p ⟶ q) : gate q ≤ gate p := by
  change (q.unop.1 && q.unop.2) ≤ (p.unop.1 && p.unop.2)
  have h : q.unop.1 ≤ p.unop.1 ∧ q.unop.2 ≤ p.unop.2 := ⟨leOfHom f.unop.1,leOfHom f.unop.2⟩
  rcases p with ⟨⟨a,b⟩⟩
  rcases q with ⟨⟨c,d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private def P : (Bool × Bool)ᵒᵖ ⥤ Type where
  obj p := {b : Bool // b ≤ gate p}
  map {p q} _ := TypeCat.ofHom (fun b => ⟨b.val && gate q, by
    cases b.val <;> simp⟩)
  map_id p := by
    apply ConcreteCategory.hom_ext (CC := fun X : Type => X)
    intro b
    apply Subtype.ext
    change (b.val && gate p) = b.val
    have hb := b.property
    cases hbv : b.val <;> cases hp : gate p <;> simp_all
    exact (by decide : ¬ (true : Bool) ≤ false) hb
  map_comp {p q r} f g := by
    apply ConcreteCategory.hom_ext (CC := fun X : Type => X)
    intro b
    apply Subtype.ext
    change (b.val && gate r) = ((b.val && gate q) && gate r)
    have h := gate_mono g
    cases hbv : b.val <;> cases hq : gate q <;> cases hr : gate r <;> simp_all
    exact (by decide : ¬ (true : Bool) ≤ false) h

end OMA.X_mo_348763

open OMA.X_mo_348763

theorem OMA.solution : type_of% @OMA.S_mo_348763.main := by
  refine ⟨Bool,Bool,inferInstance,inferInstance,P,?_⟩
  intro X Y h
  obtain ⟨e,he,hn⟩ := h
  let u : P.obj (op (true,true)) := ⟨true,by decide⟩
  let v : P.obj (op (true,true)) := ⟨false,by decide⟩
  let f : false ⟶ true := homOfLE (by decide)
  have h1 :
      P.map ((show (false,true) ⟶ (true,true) from (f,𝟙 true)).op) u =
      P.map ((show (false,true) ⟶ (true,true) from (f,𝟙 true)).op) v := by apply Subtype.ext; rfl
  have h2 :
      P.map ((show (true,false) ⟶ (true,true) from (𝟙 true,f)).op) u =
      P.map ((show (true,false) ⟶ (true,true) from (𝟙 true,f)).op) v := by apply Subtype.ext; rfl
  have hf := congrArg Prod.snd ((hn f (𝟙 true) u).symm.trans
    ((congrArg (e false true) h1).trans (hn f (𝟙 true) v)))
  have hg := congrArg Prod.fst ((hn (𝟙 true) f u).symm.trans
    ((congrArg (e true false) h2).trans (hn (𝟙 true) f v)))
  have hfy : (e true true u).2 = (e true true v).2 := by
    simpa only [op_id,Y.map_id_apply] using hf
  have hfx : (e true true u).1 = (e true true v).1 := by
    simpa only [op_id,X.map_id_apply] using hg
  have heq := he true true (Prod.ext hfx hfy)
  have hc : (true : Bool) = false := congrArg Subtype.val heq
  contradiction
