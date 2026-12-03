import OMAStatements.S_arxiv_2007_15160

open Filter Asymptotics Finset Set OMA.S_arxiv_2007_15160
open scoped Topology

namespace OMA.X_arxiv_2007_15160

private theorem count_bound (a : ℝ) (ha : 0 < a) :
    (fun σ => countFamily a σ - σ / a) =O[atTop] (fun _ : ℝ => (1:ℝ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (0:ℝ)] with σ hσ
  let x := σ/a
  have hx : 0 ≤ x := div_nonneg hσ ha.le
  have hsets : {n : ℕ | 0 < n ∧ (n:ℝ)*a < σ} = Set.Ioo 0 ⌈x⌉₊ := by
    ext n
    simp [Nat.lt_ceil,lt_div_iff₀ ha,x]
  have hlow : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hhigh : (⌈x⌉₊ : ℝ) < x+1 := Nat.ceil_lt_add_one hx
  rw [Real.norm_eq_abs,norm_one,mul_one,abs_le]
  unfold countFamily
  rw [hsets,Set.ncard_Ioo_nat,Nat.sub_zero]
  cases h : ⌈x⌉₊ with
  | zero =>
    simp only [h,Nat.cast_zero] at hlow
    have he : x = 0 := le_antisymm hlow hx
    change -1 ≤ ((0-1:ℕ):ℝ)-x ∧ ((0-1:ℕ):ℝ)-x ≤ 1
    norm_num [he]
  | succ n =>
    have hl : x ≤ (n:ℝ)+1 := by simpa [h] using hlow
    have hu : (n:ℝ)+1 < x+1 := by simpa [h] using hhigh
    change -1 ≤ (n:ℝ)-x ∧ (n:ℝ)-x ≤ 1
    exact ⟨by linarith,by linarith⟩

private theorem corner_pos {q m : ℕ} (hq : 1 ≤ q) (hm : m < q/2) : 0 < cornerSine q m := by
  unfold cornerSine
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  · have h : (2*(m:ℝ)+1) < 2*(q:ℝ) := by exact_mod_cast (show 2*m+1 < 2*q by omega)
    have hqp : 0 < 2*(q:ℝ) := by positivity
    rw [← mul_div_assoc,div_lt_iff₀ hqp]
    simpa only [mul_comm Real.pi (2*(q:ℝ))] using mul_lt_mul_of_pos_right h Real.pi_pos

end OMA.X_arxiv_2007_15160

open OMA.X_arxiv_2007_15160

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr _ M hM
  let p := (((q*r)%2 : ℕ):ℝ)
  let error (a : ℝ) (σ : ℝ) := countFamily a σ - σ/a
  have hp := (count_bound (Real.pi/M) (div_pos Real.pi_pos hM)).const_mul_left p
  have hf (s : ℕ) (hs : 1 ≤ s) :
      (fun σ => ∑ m ∈ range (s/2), error (Real.pi*cornerSine s m/M) σ) =O[atTop] (fun _ : ℝ => (1:ℝ)) := by
    have h (m : ℕ) (hm : m ∈ range (s/2)) := count_bound _ (div_pos
      (mul_pos Real.pi_pos (corner_pos hs (mem_range.mp hm))) hM)
    have he : (∑ m ∈ range (s/2), error (Real.pi*cornerSine s m/M)) =
        (fun σ => ∑ m ∈ range (s/2), error (Real.pi*cornerSine s m/M) σ) := by
      funext σ
      simp only [Finset.sum_apply]
    rw [← he]
    exact IsBigO.sum h
  have h := (hp.add (hf q hq)).add (hf r hr)
  apply h.congr' _ (Filter.EventuallyEq.rfl)
  filter_upwards [] with σ
  have he (a : ℝ) : σ/(a/M) = M*σ/a := by rw [div_div_eq_mul_div,mul_comm]
  simp only [error,edgeCount,p]
  simp_rw [he,Finset.sum_sub_distrib]
  ring
