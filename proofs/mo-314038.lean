import OMAStatements.S_mo_314038

open Matrix OMA.S_mo_314038

namespace OMA.X_mo_314038

abbrev SL := Matrix.SpecialLinearGroup (Fin 3) ℝ

def heis (x y z : ℝ) : SL :=
  ⟨!![1, x, z; 0, 1, y; 0, 0, 1], by
    norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]⟩

private lemma heis_mul (x y z u v w : ℝ) :
    heis x y z * heis u v w = heis (x + u) (y + v) (z + w + x * v) := by
  apply Subtype.ext
  change ((heis x y z * heis u v w : SL) : Matrix (Fin 3) (Fin 3) ℝ) = _
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [heis, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma heis_mem (x y z : ℝ) : InG (heis x y z) := by
  constructor <;> first | rfl | exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma center_mem (z : ℝ) : InH (heis 0 0 z) := ⟨heis_mem _ _ _, rfl, rfl⟩

private lemma heis_coords (g : SL) (hg : InG g) : g = heis (g 0 1) (g 1 2) (g 0 2) := by
  obtain ⟨h00, h11, h22, h10, h20, h21⟩ := hg
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | assumption

private lemma center_coords (g : SL) (hg : InH g) : g = heis 0 0 (g 0 2) := by
  simpa only [hg.2.1, hg.2.2] using heis_coords g hg.1

end OMA.X_mo_314038

open OMA.X_mo_314038

theorem OMA.solution : type_of% @OMA.S_mo_314038.main := by
  constructor
  · refine ⟨fun p => heis p.1 p.2 0, ?_, fun p => heis_mem _ _ _, ?_⟩
    · apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> first | exact continuous_fst | exact continuous_snd | exact continuous_const
    · intro g hg
      refine ⟨(g 0 1, g 1 2), ⟨heis 0 0 (g 0 2), center_mem _, ?_⟩, ?_⟩
      · rw [heis_mul]
        simpa using heis_coords g hg
      · rintro p ⟨h, hh, he⟩
        rw [center_coords h hh, heis_mul] at he
        apply Prod.ext
        · have he' := congrArg (fun q : SL => q 0 1) he
          change g 0 1 = p.1 + 0 at he'
          simpa using he'.symm
        · have he' := congrArg (fun q : SL => q 1 2) he
          change g 1 2 = p.2 + 0 at he'
          simpa using he'.symm
  · rintro ⟨K, hK, hK0, hsurj⟩
    obtain ⟨k, hk, h, hh, e⟩ := hsurj (heis 1 0 0) (heis_mem _ _ _)
    obtain ⟨l, hl, h', hh', e'⟩ := hsurj (heis 0 1 0) (heis_mem _ _ _)
    have kcoord : k = heis 1 0 (k 0 2) := by
      rw [heis_coords k (hK k hk), center_coords h hh, heis_mul] at e
      have h₁ := congrArg (fun q : SL => q 0 1) e
      have h₂ := congrArg (fun q : SL => q 1 2) e
      change 1 = k 0 1 + 0 at h₁
      change 0 = k 1 2 + 0 at h₂
      have hk₁ : k 0 1 = 1 := by simpa using h₁.symm
      have hk₂ : k 1 2 = 0 := by simpa using h₂.symm
      simpa only [hk₁, hk₂] using heis_coords k (hK k hk)
    have lcoord : l = heis 0 1 (l 0 2) := by
      rw [heis_coords l (hK l hl), center_coords h' hh', heis_mul] at e'
      have h₁ := congrArg (fun q : SL => q 0 1) e'
      have h₂ := congrArg (fun q : SL => q 1 2) e'
      change 0 = l 0 1 + 0 at h₁
      change 1 = l 1 2 + 0 at h₂
      have hl₁ : l 0 1 = 0 := by simpa using h₁.symm
      have hl₂ : l 1 2 = 1 := by simpa using h₂.symm
      simpa only [hl₁, hl₂] using heis_coords l (hK l hl)
    have hcomm : k * l = l * k * heis 0 0 1 := by
      let z := k 0 2
      let w := l 0 2
      have hk' : k = heis 1 0 z := kcoord
      have hl' : l = heis 0 1 w := lcoord
      rw [hk', hl', heis_mul, heis_mul, heis_mul]
      congr 1 <;> ring
    have hmem := K.mul_mem (K.inv_mem (K.mul_mem hl hk)) (K.mul_mem hk hl)
    rw [hcomm, ← mul_assoc, inv_mul_cancel, one_mul] at hmem
    have he := hK0 _ hmem (center_mem 1)
    have h01 := congrArg (fun q : SL => q 0 2) he
    norm_num [heis, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, show (0 : Fin 3) ≠ 2 by decide] at h01
    change (1 : ℝ) = 0 at h01
    norm_num at h01
