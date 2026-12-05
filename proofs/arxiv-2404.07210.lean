import OMAStatements.S_arxiv_2404_07210

open OMA.S_arxiv_2404_07210 Finset Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07210.main := by
  intro ι _ L K c v j d a b β hd ha hβ hβ1 hK hcard hord hsum
  let B := layerBound a b d j
  let N : ℝ := v+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := by
    dsimp [B,layerBound]
    have : 0 < max j 1 := by omega
    positivity
  by_cases hv : L.card ≤ v
  · have eq : K = L := eq_of_subset_of_card_le hK (by rw [hcard,min_eq_right hv])
    rw [eq,sdiff_self]
    change 0 ≤ _
    exact mul_nonneg (rpow_nonneg hN.le _) hB.le
  have cardK : K.card = v := hcard.trans (min_eq_left (by omega))
  let U := (B^β / N)^β⁻¹
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have point (i) (hi : i ∈ L \ K) : ‖c i‖ ≤ U := by
    apply (le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hβ).mpr
    apply (le_div_iff₀ hN).mpr
    have hin := mem_sdiff.mp hi
    calc
      _ = (∑ _k ∈ insert i K, ‖c i‖^β) := by simp [hin.2,cardK,N]; ring
      _ ≤ ∑ k ∈ insert i K, ‖c k‖^β := sum_le_sum (fun k hk => by
        rcases mem_insert.mp hk with rfl | hk
        · exact le_rfl
        · exact rpow_le_rpow (norm_nonneg _) (hord i hi k hk) hβ.le)
      _ ≤ ∑ k ∈ L, ‖c k‖^β := sum_le_sum_of_subset_of_nonneg
        (insert_subset hin.1 hK) (fun _ _ _ => by positivity)
      _ ≤ _ := hsum
  have tail : (∑ i ∈ L \ K, ‖c i‖^β) ≤ B^β :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)).trans hsum
  calc
    _ ≤ ∑ i ∈ L \ K, ‖c i‖^β * U^(1-β) := by
      apply sum_le_sum
      intro i hi
      calc
        ‖c i‖ = ‖c i‖^β * ‖c i‖^(1-β) := by
          rw [← rpow_add' (norm_nonneg _) (by linarith : β+(1-β) ≠ 0),
            show β+(1-β) = 1 by ring,rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) (point i hi)
          (sub_nonneg.mpr hβ1)) (by positivity)
    _ ≤ B^β * U^(1-β) := by rw [← sum_mul]; gcongr
    _ = N^(1-1/β)*B := by
      dsimp only [U]
      rw [← rpow_mul (by positivity), div_rpow (by positivity) hN.le, ← rpow_mul hB.le,
        ← mul_div_assoc, ← rpow_add hB]
      have h1 : β + β * (β⁻¹ * (1-β)) = 1 := by field_simp; ring
      have h2 : 1-1/β = -(β⁻¹*(1-β)) := by field_simp; ring
      rw [h1,rpow_one,h2,rpow_neg hN.le]
      ring
