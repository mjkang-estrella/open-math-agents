import OMAStatements.S_arxiv_2410_16217

open OMA.S_arxiv_2410_16217

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217.main := by
  intro n x eig v hinj hv S T
  let op (i : Fin n) (M : Module.End ℂ (Space n)) := (x - eig i • LinearMap.id).comp M
  have hfold (l : List (Fin n)) (j : Fin n) :
      l.foldr op LinearMap.id (v j) = ((l.map fun i => eig j - eig i).prod) • v j := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, op, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, ih, map_smul, hv, smul_smul]
      rw [sub_mul, sub_smul]
      module
  let l (s : Fin n) := (List.finRange n).filter (fun i => i < s)
  have hmem (i s : Fin n) : i ∈ l s ↔ i < s := by simp [l]
  have he (s j : Fin n) : flagEndomorphism x eig s (v j) =
      (((l s).map fun i => eig j - eig i).prod) • v j := hfold _ _
  have hn (s : Fin n) : ((l s).map fun i => eig s - eig i).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro hz
    obtain ⟨i, hi, hv⟩ := List.mem_map.mp hz
    exact (hmem i s).mp hi |>.ne (hinj (sub_eq_zero.mp hv).symm)
  constructor
  · intro h s hs t ht
    have hz := h s hs t ht (v s) (Submodule.subset_span ⟨s, (show s ≤ s from le_rfl), rfl⟩)
    rw [he, Pi.smul_apply, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hn s)
  · intro h s hs t ht z hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, hj, rfl⟩ := hu
      rw [he, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le (show j ≤ s from hj) with hj | heq
      · have hz : (0 : ℂ) ∈ (l s).map (fun i => eig j - eig i) :=
          List.mem_map.mpr ⟨j, (hmem _ _).mpr hj, sub_self _⟩
        rw [List.prod_eq_zero hz, zero_mul]
      · subst j
        rw [h s hs t ht, mul_zero]
    | zero => simp
    | add x y _ _ h₁ h₂ => simp [map_add, Pi.add_apply, h₁, h₂]
    | smul c y _ hy => simp [map_smul, Pi.smul_apply, hy]
