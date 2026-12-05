import OMAStatements.S_arxiv_2012_02244

open OMA.S_arxiv_2012_02244

namespace OMA.X_arxiv_2012_02244

noncomputable def edge {k : ℕ} (q : Fin (k+1) → ℝ) (i : Fin k) :=
  Real.exp (q i.castSucc - q i.succ)

lemma H_eq {k : ℕ} (c : ℝ) (q p : Fin (k+1) → ℝ) :
    H (k+1) c q p = (1/2)* ∑ i, p i^2 + ∑ i, edge q i + c*(q 0-q (Fin.last k)) := by
  unfold H
  congr 2
  · rw [Fin.sum_univ_castSucc]
    simp [edge, Fin.val_last, Fin.val_castSucc, Nat.succ_lt_succ_iff, Fin.isLt]
    rfl

lemma power {k : ℕ} (c : ℝ) (q p : Fin (k+1) → ℝ) :
    ∑ i, p i * force (k+1) c q i +
      (∑ i : Fin k, edge q i * (p i.castSucc - p i.succ)) + c*(p 0-p (Fin.last k)) = 0 := by
  unfold force
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  have out : (∑ i : Fin (k+1), if h : i.val+1 < k+1 then
      p i * -Real.exp (q i - q ⟨i.val+1,h⟩) else 0) =
      ∑ i : Fin k, -(p i.castSucc * edge q i) := by
    rw [Fin.sum_univ_castSucc]
    simp [edge, Fin.val_last, Fin.val_castSucc, Nat.succ_lt_succ_iff, Fin.isLt]
    rfl
  have inc : (∑ i : Fin (k+1), if h : 0 < i.val then
      p i * Real.exp (q ⟨i.val-1,by omega⟩ - q i) else 0) =
      ∑ i : Fin k, p i.succ * edge q i := by
    rw [Fin.sum_univ_succ]
    simp [edge, Fin.val_zero, Fin.val_succ]
    rfl
  simp only [mul_dite, mul_zero]
  rw [out,inc]
  have last (i : Fin (k+1)) : i.val+1=k+1 ↔ i=Fin.last k := by
    rw [Fin.ext_iff]; simp
  simp_rw [Fin.val_eq_zero_iff, last]
  simp [mul_sub, Finset.sum_sub_distrib, mul_comm, Finset.sum_neg_distrib]
  ring_nf
  rw [Finset.sum_sub_distrib]
  ring

end OMA.X_arxiv_2012_02244

open OMA.X_arxiv_2012_02244 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02244.main := by
  intro N _ hN c _ q p dq dp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  let E (t : ℝ) := H (k+1) c (q t) (p t)
  have dE (t : ℝ) : HasDerivAt E 0 t := by
    have hk := (HasDerivAt.fun_sum (u := Finset.univ)
      (fun (i : Fin (k+1)) _ => (dp t i).pow 2)).const_mul (1/2:ℝ)
    have he := HasDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin k) _ =>
      ((dq t i.castSucc).sub (dq t i.succ)).exp)
    have hb := ((dq t 0).sub (dq t (Fin.last k))).const_mul c
    have h := (hk.add he).add hb
    have eq : E = fun t => (1/2:ℝ)* ∑ i, (p t i)^2 + ∑ i, edge (q t) i + c*(q t 0-q t (Fin.last k)) :=
      funext (fun t => H_eq c _ _)
    rw [eq]
    apply h.congr_deriv
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.sub_apply]
    have hh := power c (q t) (p t)
    unfold edge at hh
    simp_rw [mul_assoc (2:ℝ), ← Finset.mul_sum]
    linarith
  have cons := is_const_of_deriv_eq_zero (fun t => (dE t).differentiableAt) (fun t => (dE t).deriv)
  refine ⟨fun t => cons t 0, ?_⟩
  intro t
  have derivΔ : deriv (fun s => q s 0-q s (lastIdx (k+1))) t = _ :=
    ((dq t 0).sub (dq t (lastIdx (k+1)))).deriv
  have eq := cons t 0
  change H _ c (q t) (p t) = H _ c (q 0) (p 0) at eq
  rw [derivΔ, ← eq]
  change (p t 0 - p t (Fin.last k))^2 ≤ 4*(H (k+1) c (q t) (p t) - c*(q t 0-q t (Fin.last k)))
  rw [H_eq]
  have distinct : (0 : Fin (k+1)) ≠ Fin.last k := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
    omega
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (p t i)^2)
    (Finset.subset_univ ({0,Fin.last k} : Finset (Fin (k+1)))) (fun i _ _ => sq_nonneg _)
  rw [Finset.sum_pair distinct] at bound
  have pos : 0 ≤ ∑ i, edge (q t) i := Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
  nlinarith [sq_nonneg (p t 0 + p t (Fin.last k))]
