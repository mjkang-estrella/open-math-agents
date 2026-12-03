import OMAStatements.S_mo_372385

open Ideal

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  let f := Ideal.Quotient.mk I
  let K := J.map f
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hK : K.comap f = I ⊔ J := by
    change (J.map f).comap f = I ⊔ J
    rw [comap_map_of_surjective _ hf, ← RingHom.ker_eq_comap_bot]
    change J ⊔ RingHom.ker (Ideal.Quotient.mk I) = I ⊔ J
    rw [mk_ker,sup_comm]
  rw [← hK]
  constructor
  · constructor
    · intro h
      letI := h
      have he := map_isPrime_of_surjective hf (show RingHom.ker f ≤ K.comap f from by
        rw [RingHom.ker_eq_comap_bot]; exact comap_mono bot_le)
      rwa [map_comap_of_surjective _ hf] at he
    · intro h
      letI := h
      exact comap_isPrime f K
  · constructor
    · intro h x
      rintro ⟨n,hx⟩
      obtain ⟨a,rfl⟩ := hf x
      apply h
      refine ⟨n,?_⟩
      change f (a^n) ∈ K
      rwa [map_pow]
    · exact IsRadical.comap f
