import OMAStatements.S_mo_485328

open OMA.S_mo_485328

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485328.main) := by
  classical
  intro h
  obtain ⟨N, _, hN⟩ := h ℚ (Fin 2) 1 (by norm_num)
  let G : Graph (Fin 2) := {(0, 1)}
  let v : Graph (Fin 2) →₀ ℚ := Finsupp.single G 1
  have hrel : -v ∈ relations ℚ (Fin 2) := by
    apply Submodule.subset_span
    refine ⟨G, G, ?_⟩
    simp [joinG, v]
  have hz : gen ℚ G = 0 := by
    change (relations ℚ (Fin 2)).mkQ v = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact neg_mem_iff.mp hrel
  have hw := hN G
  rw [hz, map_zero] at hw
  norm_num [weight, deg, G, Real.rpow_one, Finset.filter_singleton] at hw
