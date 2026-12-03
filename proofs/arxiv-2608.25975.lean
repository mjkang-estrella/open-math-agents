import OMAStatements.S_arxiv_2608_25975

open OMA.S_arxiv_2608_25975
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25975.main := by
  intro a b c d e f _ hdet
  have h_aff_to_int (x y : ℚ) (h : conic a b c d e f x y = 0) :
      ∃ X Y U : ℤ, U ≠ 0 ∧ hom a b c d e f X Y U = 0 := by
    let U : ℤ := (x.den : ℤ) * y.den
    let X : ℤ := x.num * y.den
    let Y : ℤ := y.num * x.den
    have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    have hx : (X : ℚ) = (U : ℚ) * x := by
      have he : x * (x.den : ℚ) = (x.num : ℚ) :=
        (eq_div_iff hxd).mp (Rat.num_div_den x).symm
      dsimp only [X,U]
      push_cast
      rw [← he]
      ring
    have hy : (Y : ℚ) = (U : ℚ) * y := by
      have he : y * (y.den : ℚ) = (y.num : ℚ) :=
        (eq_div_iff hyd).mp (Rat.num_div_den y).symm
      dsimp only [Y,U]
      push_cast
      rw [← he]
      ring
    refine ⟨X,Y,U,mul_ne_zero (by exact_mod_cast x.den_nz) (by exact_mod_cast y.den_nz),?_⟩
    have hh : hom a b c d e f (X : ℚ) (Y : ℚ) (U : ℚ) = 0 := by
      rw [hx,hy]
      unfold hom conic at *
      linear_combination (U : ℚ)^2 * h
    unfold hom at hh ⊢
    exact_mod_cast hh
  have h_int_to_rat (x y u : ℤ) (hn : (x,y,u) ≠ (0,0,0)) (h : hom a b c d e f x y u = 0) :
      ∃ x y u : ℚ, (x,y,u) ≠ (0,0,0) ∧ hom a b c d e f x y u = 0 := by
    refine ⟨x,y,u,?_ ,?_⟩
    · intro he
      apply hn
      have hx := congrArg (fun s : ℚ × ℚ × ℚ => s.1) he
      have hy := congrArg (fun s : ℚ × ℚ × ℚ => s.2.1) he
      have hu := congrArg (fun s : ℚ × ℚ × ℚ => s.2.2) he
      change (x : ℚ) = 0 at hx
      change (y : ℚ) = 0 at hy
      change (u : ℚ) = 0 at hu
      exact Prod.ext (show x = 0 by exact_mod_cast hx)
        (Prod.ext (show y = 0 by exact_mod_cast hy) (show u = 0 by exact_mod_cast hu))
    · unfold hom at h ⊢
      exact_mod_cast h
  have h_rat_to_aff (x y u : ℚ) (hn : (x,y,u) ≠ (0,0,0)) (h : hom a b c d e f x y u = 0) :
      ∃ x y : ℚ, conic a b c d e f x y = 0 := by
    by_cases hu : u = 0
    · subst u
      have hQ : (a : ℚ)*x^2 + b*x*y + c*y^2 = 0 := by simpa [hom] using h
      let B (r s : ℚ) :=
        (2*(a : ℚ)*x+b*y)*r + (b*x+2*c*y)*s + ((d : ℚ)*x+e*y)
      have hB : ∃ r s, B r s ≠ 0 := by
        by_contra! hnz
        have h0 := hnz 0 0
        have h1 := hnz 1 0
        have h2 := hnz 0 1
        have h3 : (d : ℚ)*x+e*y = 0 := by simpa [B] using h0
        have h4 : 2*(a : ℚ)*x + b*y = 0 := by simpa [B,h3] using h1
        have h5 : (b : ℚ)*x + 2*c*y = 0 := by simpa [B,h3] using h2
        let N : Matrix (Fin 3) (Fin 3) ℤ := !![2 * a, b, d; b, 2*c, e; d, e, 2*f]
        let M := N.map (Int.castRingHom ℚ)
        have hm : M.det ≠ 0 := by
          change ((Int.castRingHom ℚ).mapMatrix N).det ≠ 0
          rw [← RingHom.map_det]
          change ((N.det : ℤ) : ℚ) ≠ 0
          exact_mod_cast (show N.det ≠ 0 from hdet)
        have he : M *ᵥ ![x,y,0] = 0 := by
          funext i
          fin_cases i <;>
            simp [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
              Matrix.vecHead, Matrix.vecTail, h3, h4, h5]
        have hz : (![x,y,0] : Fin 3 → ℚ) = 0 :=
          Matrix.mulVec_injective_of_det_ne_zero hm (he.trans (Matrix.mulVec_zero M).symm)
        exact hn (Prod.ext (congrFun hz 0) (Prod.ext (congrFun hz 1) rfl))
      obtain ⟨r,s,hb⟩ := hB
      let t := -(conic a b c d e f r s) / B r s
      refine ⟨r+t*x,s+t*y,?_⟩
      have ht : t * B r s = -(conic a b c d e f r s) := (div_mul_cancel₀ _ hb)
      unfold B at ht
      unfold conic at ht ⊢
      linear_combination ht + t^2*hQ
    · refine ⟨x/u,y/u,?_⟩
      unfold conic hom at *
      field_simp [hu]
      linear_combination h
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩,?_⟩
  · rintro ⟨x,y,h⟩
    obtain ⟨X,Y,U,hu,hh⟩ := h_aff_to_int x y h
    exact ⟨X,Y,U,fun he => hu (congrArg (fun s : ℤ × ℤ × ℤ => s.2.2) he),hh⟩
  · rintro ⟨X,Y,U,hu,hh⟩
    obtain ⟨x,y,u,hn,he⟩ := h_int_to_rat X Y U hu hh
    exact h_rat_to_aff x y u hn he
  · rintro ⟨x,y,u,hn,he⟩
    exact h_int_to_rat x y u hn he
  · rintro ⟨x,y,u,hn,he⟩
    obtain ⟨x',y',hh⟩ := h_rat_to_aff x y u hn he
    obtain ⟨X,Y,U,hu,hh⟩ := h_aff_to_int x' y' hh
    exact ⟨X,Y,U,fun he => hu (congrArg (fun s : ℤ × ℤ × ℤ => s.2.2) he),hh⟩
  · rintro ⟨x,y,he⟩
    exact h_aff_to_int x y he
