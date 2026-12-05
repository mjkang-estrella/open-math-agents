import OMAStatements.S_arxiv_2006_01257

open NumberField Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_01257.main := by
  classical
  intro E _ _ _ h η N hN a
  let B := Module.finBasis ℤ (𝓞 E)
  let M := Algebra.lmul ℤ (𝓞 E) (η : 𝓞 E)
  have hB : Fintype.card (Fin (Module.finrank ℤ (𝓞 E))) = 2 := by
    simpa [RingOfIntegers.rank] using h
  have hc : M.charpoly = X^2 - C (Algebra.trace ℤ (𝓞 E) (η : 𝓞 E))*X +
      C (Algebra.norm ℤ (η : 𝓞 E)) := by
    rw [← M.charpoly_toMatrix B,(LinearMap.toMatrix B B M).charpoly_of_card_eq_two hB,
      Algebra.trace_apply,Algebra.norm_apply,LinearMap.trace_eq_matrix_trace ℤ B,LinearMap.det_toMatrix]
  change ((M.charpoly).map (Int.castRingHom (ZMod N))).IsRoot (a : ZMod N) ↔ _
  rw [hc,Polynomial.IsRoot,Polynomial.eval_map]
  simp only [eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
  let x : ZMod N := ↑a
  let y : ZMod N := ↑a⁻¹
  have hxy : x*y = 1 := Units.mul_inv a
  have hyx : y*x = 1 := Units.inv_mul a
  let t : ZMod N := Algebra.trace ℤ (𝓞 E) (η : 𝓞 E)
  let n : ZMod N := Algebra.norm ℤ (η : 𝓞 E)
  change x^2-t*x+n=0 ↔ x+n*y=t
  constructor
  · intro he
    linear_combination y*he-(x-t)*hxy
  · intro he
    linear_combination x*he-n*hyx
