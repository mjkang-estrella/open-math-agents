import OMAStatements.S_mo_203462

namespace OMA.X_mo_203462

open MvPolynomial Finset

private theorem nonzero_coord {K : Type*} [Field K] (p : Fin 3 → K) (hp : p ≠ 0) :
    ∃ k, p k ≠ 0 := by
  by_contra! h
  exact hp (funext h)

private theorem separate_linear {K : Type*} [Field K] (x z : Fin 3 → K)
    (hz : z ≠ 0) (hn : ∀ c : K, x ≠ c • z) :
    ∃ F : MvPolynomial (Fin 3) K, F.IsHomogeneous 1 ∧ eval z F = 0 ∧ eval x F ≠ 0 := by
  obtain ⟨k,hk⟩ := nonzero_coord z hz
  have h : ∃ l, x l * z k - x k * z l ≠ 0 := by
    by_contra! h
    apply hn (x k / z k)
    ext l
    change x l = (x k / z k) * z l
    rw [div_mul_eq_mul_div, eq_div_iff hk]
    exact sub_eq_zero.1 (h l)
  obtain ⟨l, hl⟩ := h
  refine ⟨C (z k) * X l - C (z l) * X k, ?_, ?_, ?_⟩
  · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  · simp [mul_comm]
  · simpa [mul_comm] using hl

theorem result : type_of% @OMA.S_mo_203462.main := by
  intro K _ d m hd p hp hdiff y
  classical
  choose k hk using fun i => nonzero_coord (p i) (hp i)
  have h (i j : Fin m) : ∃ L : MvPolynomial (Fin 3) K, L.IsHomogeneous 1 ∧
      (i ≠ j → eval (p j) L = 0) ∧ eval (p i) L ≠ 0 := by
    by_cases hne : i = j
    · refine ⟨X (k i), isHomogeneous_X _ _, fun hh => (hh hne).elim, ?_⟩
      simpa using hk i
    · obtain ⟨L, hL, hzero, hnon⟩ := separate_linear (p i) (p j) (hp j) (hdiff i j hne)
      exact ⟨L,hL,fun _ => hzero,hnon⟩
  choose L hL hzero hnon using h
  let P (i : Fin m) :=
    (∏ j ∈ univ.erase i, L i j) * X (k i)^(d-(m-1))
  have hP (i : Fin m) : (P i).IsHomogeneous d := by
    have hprod : (∏ j ∈ univ.erase i, L i j).IsHomogeneous ((univ.erase i).card) := by
      simpa using IsHomogeneous.prod (univ.erase i) (L i) (fun _ => 1) (fun j _ => hL i j)
    have hcard : (univ.erase i).card = m-1 := by simp
    have hdeg : (univ.erase i).card + (d-(m-1)) = d := by rw [hcard]; omega
    exact hdeg ▸ hprod.mul (isHomogeneous_X_pow _ _)
  have hPnon (i : Fin m) : eval (p i) (P i) ≠ 0 := by
    unfold P
    rw [map_mul, map_prod, map_pow, eval_X]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun j _ => hnon i j) (pow_ne_zero _ (hk i))
  have hPzero (i j : Fin m) (hij : i ≠ j) : eval (p j) (P i) = 0 := by
    unfold P
    rw [map_mul, map_prod, prod_eq_zero (mem_erase.2 ⟨hij.symm, mem_univ _⟩) (hzero i j hij),
      zero_mul]
  let F (i : Fin m) := C (y i / eval (p i) (P i)) * P i
  refine ⟨∑ i, F i, IsHomogeneous.sum _ _ _ fun i _ => (hP i).C_mul _, ?_⟩
  intro i
  rw [map_sum, sum_eq_single i]
  · simp [F, div_mul_cancel₀ _ (hPnon i)]
  · intro j _ hji
    simp [F, hPzero j i hji]
  · exact fun h => (h (mem_univ i)).elim

end OMA.X_mo_203462

theorem OMA.solution : type_of% @OMA.S_mo_203462.main := OMA.X_mo_203462.result
