import OMAStatements.S_mo_476796

namespace OMA.S_mo_476796

noncomputable section

private abbrev ee := gen .e
private abbrev ff := gen .f
private abbrev kk := gen .k
private abbrev ki := gen .kinv
private abbrev aa := ki * ee
private abbrev cc := ee * ff - (1 / 9 : ℚ) • (ff * ee)

private theorem k_ki : kk * ki = 1 := by
  simpa only [map_mul, map_one, gen] using RingQuot.mkAlgHom_rel ℚ Relations.k_kinv

private theorem ki_k : ki * kk = 1 := by
  simpa only [map_mul, map_one, gen] using RingQuot.mkAlgHom_rel ℚ Relations.kinv_k

private theorem ke : kk * ee = (9 : ℚ) • (ee * kk) := by
  have h := RingQuot.mkAlgHom_rel ℚ Relations.k_e
  simpa only [map_mul, map_nsmul, gen, ofNat_smul_eq_nsmul] using h

private theorem kf : kk * ff = (1 / 9 : ℚ) • (ff * kk) := by
  simpa only [map_mul, map_smul, gen] using RingQuot.mkAlgHom_rel ℚ Relations.k_f

private theorem ef : ee * ff - ff * ee = (3 / 8 : ℚ) • (kk - ki) := by
  simpa only [map_mul, map_sub, map_smul, gen] using RingQuot.mkAlgHom_rel ℚ Relations.e_f

private theorem ek : ee * kk = (1 / 9 : ℚ) • (kk * ee) := by
  rw [ke]
  module

private theorem fk : ff * kk = (9 : ℚ) • (kk * ff) := by
  rw [kf]
  module

private theorem ke_ki : kk * ee * ki = (9 : ℚ) • ee := by
  rw [ke, smul_mul_assoc, mul_assoc, k_ki, mul_one]

private theorem kf_ki : kk * ff * ki = (1 / 9 : ℚ) • ff := by
  rw [kf, smul_mul_assoc, mul_assoc, k_ki, mul_one]

private theorem eki : ee * ki = (9 : ℚ) • aa := by
  calc
    ee * ki = ki * (kk * ee * ki) := by simp [← mul_assoc, ki_k]
    _ = (9 : ℚ) • aa := by rw [ke_ki, mul_smul_comm]

private theorem fki : ff * ki = (1 / 9 : ℚ) • (ki * ff) := by
  calc
    ff * ki = ki * (kk * ff * ki) := by simp [← mul_assoc, ki_k]
    _ = (1 / 9 : ℚ) • (ki * ff) := by rw [kf_ki, mul_smul_comm]

private theorem ki_f_k : ki * ff * kk = (9 : ℚ) • ff := by
  rw [mul_assoc, fk, mul_smul_comm, ← mul_assoc ki kk ff, ki_k, one_mul]

private theorem conj_mul (x y : QuantumGroup) :
    kk * (x * y) * ki = (kk * x * ki) * (kk * y * ki) := by
  simp only [mul_assoc, ← mul_assoc ki kk, ki_k, one_mul]

private theorem ka_ki : kk * aa * ki = (9 : ℚ) • aa := by
  change kk * (ki * ee) * ki = _
  rw [conj_mul, ke_ki, k_ki, one_mul, mul_smul_comm]

private theorem kc_ki : kk * cc * ki = cc := by
  change kk * (ee * ff - (1 / 9 : ℚ) • (ff * ee)) * ki = _
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, conj_mul, ke_ki, kf_ki]
  unfold cc
  module

private theorem reverse_conj {x : QuantumGroup} {r : ℚ} (hr : r ≠ 0)
    (h : kk * x * ki = r • x) : ki * x * kk = r⁻¹ • x := by
  have he : x = r • (ki * x * kk) := calc
    x = ki * (kk * x * ki) * kk := by
      rw [← mul_assoc ki (kk * x) ki, ← mul_assoc ki kk x, ki_k, one_mul,
        mul_assoc, ki_k, mul_one]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]
  calc
    ki * x * kk = r⁻¹ • (r • (ki * x * kk)) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    _ = r⁻¹ • x := by rw [← he]

private theorem adj_e_ki : adj .e ki = (8 : ℚ) • aa := by
  change ee * ki - kk * ki * ki * ee = _
  rw [eki, k_ki, one_mul]
  change (9 : ℚ) • aa - aa = _
  module

private theorem adj_f_ki : adj .f ki = (-8 : ℚ) • ff := by
  change (ff * ki - ki * ff) * kk = _
  rw [fki, sub_mul, smul_mul_assoc, ki_f_k]
  module

private theorem adj_e_a : adj .e aa = 0 := by
  change ee * (ki * ee) - kk * aa * ki * ee = _
  rw [← mul_assoc ee ki ee, eki, ka_ki, smul_mul_assoc, sub_self]

private theorem adj_f_a : adj .f aa = -cc := by
  change (ff * (ki * ee) - ki * ee * ff) * kk = -cc
  calc
    _ = -(ki * cc * kk) := by
      rw [← mul_assoc ff ki ee, fki]
      unfold cc
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      module
    _ = -cc := by
      have h := reverse_conj (r := 1) (by norm_num) (by simpa using kc_ki)
      simpa using congrArg Neg.neg h

private theorem adj_e_f : adj .e ff = cc := by
  change ee * ff - kk * ff * ki * ee = cc
  rw [kf_ki, smul_mul_assoc]

private theorem c_eq₁ : cc = (8 / 9 : ℚ) • (ff * ee) + (3 / 8 : ℚ) • (kk - ki) := by
  rw [← ef]
  unfold cc
  module

private theorem c_eq₂ : cc = (8 / 9 : ℚ) • (ee * ff) + (1 / 24 : ℚ) • (kk - ki) := by
  calc
    cc = (8 / 9 : ℚ) • (ee * ff) + (1 / 9 : ℚ) • (ee * ff - ff * ee) := by
      unfold cc
      module
    _ = _ := by rw [ef, smul_smul]; norm_num

private theorem adj_e_c : adj .e cc = (-10 / 3 : ℚ) • aa := by
  change ee * cc - kk * cc * ki * ee = _
  rw [kc_ki]
  calc
    ee * cc - cc * ee =
        (8 / 9 : ℚ) • ((ee * ff - ff * ee) * ee) +
          (3 / 8 : ℚ) • (ee * (kk - ki) - (kk - ki) * ee) := by
      rw [c_eq₁]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, sub_mul, mul_assoc]
      module
    _ = _ := by
      rw [ef]
      simp only [mul_sub, sub_mul, smul_mul_assoc, ek, eki]
      unfold aa
      module

private theorem adj_f_c : adj .f cc = (10 / 3 : ℚ) • ff := by
  change (ff * cc - cc * ff) * kk = _
  have h : ff * ee - ee * ff = ((-3 : ℚ) / 8) • (kk - ki) := calc
    _ = -((3 / 8 : ℚ) • (kk - ki)) := by
      rw [← ef]
      abel
    _ = _ := by module
  have hc : ff * cc - cc * ff = (10 / 27 : ℚ) • (ki * ff) := calc
    _ = (8 / 9 : ℚ) • ((ff * ee - ee * ff) * ff) +
          (1 / 24 : ℚ) • (ff * (kk - ki) - (kk - ki) * ff) := by
      rw [c_eq₂]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, sub_mul, mul_assoc]
      module
    _ = _ := by
      rw [h]
      simp only [mul_sub, sub_mul, smul_mul_assoc, fk, fki]
      module
  rw [hc, smul_mul_assoc, ki_f_k]
  module

private def adjLinear (g : Generator) : QuantumGroup →ₗ[ℚ] QuantumGroup where
  toFun := adj g
  map_add' x y := by
    cases g <;> simp only [adj, mul_add, add_mul, sub_mul] <;> abel
  map_smul' r x := by
    cases g <;> simp only [adj, mul_smul_comm, smul_mul_assoc, ← smul_sub, RingHom.id_apply]

private def orbitBasis : Finset QuantumGroup := by
  classical
  exact {ki, aa, ff, cc}

private abbrev orbitSpan := Submodule.span ℚ (orbitBasis : Set QuantumGroup)

private theorem cyclic_le_span : Cyclic ≤ orbitSpan := by
  classical
  have hl : ki ∈ orbitSpan := Submodule.subset_span (by simp [orbitBasis])
  have ha : aa ∈ orbitSpan := Submodule.subset_span (by simp [orbitBasis])
  have hf : ff ∈ orbitSpan := Submodule.subset_span (by simp [orbitBasis])
  have hc : cc ∈ orbitSpan := Submodule.subset_span (by simp [orbitBasis])
  have hKa : adj .k aa = (9 : ℚ) • aa := ka_ki
  have hKf : adj .k ff = (1 / 9 : ℚ) • ff := kf_ki
  have hKc : adj .k cc = cc := kc_ki
  have hLa : adj .kinv aa = (1 / 9 : ℚ) • aa := by
    simpa [adj] using reverse_conj (x := aa) (r := 9) (by norm_num) ka_ki
  have hLf : adj .kinv ff = (9 : ℚ) • ff := ki_f_k
  have hLc : adj .kinv cc = cc := by
    simpa [adj] using reverse_conj (x := cc) (r := 1) (by norm_num) (by simpa using kc_ki)
  have hKl : adj .k ki = ki := by simp [adj, k_ki]
  have hLl : adj .kinv ki = ki := by
    change ki * ki * kk = ki
    rw [mul_assoc, ki_k, mul_one]
  apply sInf_le
  refine ⟨hl, fun g x hx ↦ ?_⟩
  suffices h : orbitSpan ≤ orbitSpan.comap (adjLinear g) by exact h hx
  apply Submodule.span_le.mpr
  intro a hmem
  simp only [Finset.mem_coe, orbitBasis, Finset.mem_insert, Finset.mem_singleton] at hmem
  change adj g a ∈ orbitSpan
  rcases hmem with rfl | rfl | rfl | rfl <;> cases g
  all_goals
    first
    | simpa only [adj_e_ki, adj_f_ki, hKl, hLl, adj_e_a, adj_f_a, hKa, hLa,
        adj_e_f, hKf, hLf, adj_e_c, adj_f_c, hKc, hLc] using hl
    | rw [adj_e_ki]; exact orbitSpan.smul_mem _ ha
    | rw [adj_f_ki]; exact orbitSpan.smul_mem _ hf
    | rw [adj_e_a]; exact orbitSpan.zero_mem
    | rw [adj_f_a]; exact orbitSpan.neg_mem hc
    | rw [hKa]; exact orbitSpan.smul_mem _ ha
    | rw [hLa]; exact orbitSpan.smul_mem _ ha
    | rw [adj_e_f]; exact hc
    | simp only [adj, sub_self, zero_mul]; exact orbitSpan.zero_mem
    | rw [hKf]; exact orbitSpan.smul_mem _ hf
    | rw [hLf]; exact orbitSpan.smul_mem _ hf
    | rw [adj_e_c]; exact orbitSpan.smul_mem _ ha
    | rw [adj_f_c]; exact orbitSpan.smul_mem _ hf
    | rw [hKc]; exact hc
    | rw [hLc]; exact hc

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ

private def genMat : Generator → Mat
  | .e => !![0, 10 / 3, 0; 0, 0, 10 / 3; 0, 0, 0]
  | .f => !![0, 0, 0; 1, 0, 0; 0, 1, 0]
  | .k => !![9, 0, 0; 0, 1, 0; 0, 0, 1 / 9]
  | .kinv => !![1 / 9, 0, 0; 0, 1, 0; 0, 0, 9]

private def freeRep : Free →ₐ[ℚ] Mat := FreeAlgebra.lift ℚ genMat

private theorem freeRep_respects {x y : Free} (h : Relations x y) :
    freeRep x = freeRep y := by
  cases h <;>
    simp only [freeRep, freeGen, map_mul, map_one, map_nsmul, map_smul, map_sub,
      FreeAlgebra.lift_ι_apply] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [genMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.cons_val_two, Fin.isValue]

private def rep : QuantumGroup →ₐ[ℚ] Mat :=
  RingQuot.liftAlgHom ℚ ⟨freeRep, fun _ _ h ↦ freeRep_respects h⟩

private theorem rep_gen (g : Generator) : rep (gen g) = genMat g := by
  simp [rep, gen, freeRep, freeGen]

private def diagFunctional : Mat →ₗ[ℚ] ℚ where
  toFun x := 9 * x 0 0 - 10 * x 1 1 + x 2 2
  map_add' x y := by simp only [Matrix.add_apply]; ring
  map_smul' r x := by simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]; ring

private def separator : QuantumGroup →ₗ[ℚ] ℚ :=
  diagFunctional.comp rep.toLinearMap

private theorem span_le_ker : orbitSpan ≤ separator.ker := by
  classical
  apply Submodule.span_le.mpr
  intro x hx
  simp only [Finset.mem_coe, orbitBasis, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    change diagFunctional (rep _) = 0 <;>
    simp only [aa, cc, map_mul, map_sub, map_smul, rep_gen] <;>
    norm_num [diagFunctional, genMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two, Fin.isValue]

end

end OMA.S_mo_476796

open OMA.S_mo_476796 in
theorem OMA.solution : type_of% @OMA.S_mo_476796.main := by
  refine ⟨Submodule.finiteDimensional_of_le cyclic_le_span, fun h ↦ ?_⟩
  have hzero := LinearMap.mem_ker.mp (span_le_ker (cyclic_le_span h))
  change diagFunctional (rep kk) = 0 at hzero
  rw [rep_gen] at hzero
  norm_num [diagFunctional, genMat, Matrix.cons_val_two] at hzero
