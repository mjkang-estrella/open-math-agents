import OMAStatements.S_mo_17211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_17211.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ k _ _ _
    infer_instance
  · intro p hp R _ _ _ P hP
    haveI : P.IsPrime := hP
    haveI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    have hpzero : (p : R ⧸ P) = 0 := by
      simpa only [map_natCast, map_zero] using
        congrArg (Ideal.Quotient.mk P) (CharP.cast_eq_zero R p)
    let f : ZMod p →+* R ⧸ P := ZMod.castHom ((ringChar.spec (R ⧸ P) p).mp hpzero) _
    haveI : CharP (R ⧸ P) p := charP_of_injective_ringHom f.injective p
    exact ⟨WittVector.map_surjective _ Ideal.Quotient.mk_surjective, inferInstance⟩
  · intro p hp
    let f (n : ℕ) : WittVector p (ZMod p) := WittVector.mk p (fun k => if k = n then 1 else 0)
    apply Infinite.of_injective f
    intro m n h
    have he := congrArg (fun x : WittVector p (ZMod p) => x.coeff m) h
    by_contra hmn
    simp [f, WittVector.coeff_mk, hmn] at he
