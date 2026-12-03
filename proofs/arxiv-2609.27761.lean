import OMAStatements.S_arxiv_2609_27761

open Matrix OMA.S_arxiv_2609_27761

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T hA hB hL hL' hF hF'
  let R (X : Square n) (Y : Square m) := T * X = Y * T
  have r1 : R 1 1 := by simp [R]
  have ra {X Y X' Y'} (hx : R X X') (hy : R Y Y') : R (X+Y) (X'+Y') := by
    unfold R at *
    rw [Matrix.mul_add,Matrix.add_mul,hx,hy]
  have rs {X Y X' Y'} (hx : R X X') (hy : R Y Y') : R (X-Y) (X'-Y') := by
    unfold R at *
    rw [Matrix.mul_sub,Matrix.sub_mul,hx,hy]
  have rc (v : ℝ) {X Y} (hx : R X Y) : R (v • X) (v • Y) := by
    unfold R at *
    rw [Matrix.mul_smul,Matrix.smul_mul,hx]
  have rm {X Y X' Y'} (hx : R X X') (hy : R Y Y') : R (X*Y) (X'*Y') := by
    unfold R at *
    rw [← Matrix.mul_assoc,hx,Matrix.mul_assoc,hy, ← Matrix.mul_assoc]
  have ri {X Y} (hx : R X Y) (hX : IsUnit X.det) (hY : IsUnit Y.det) : R X⁻¹ Y⁻¹ := by
    change T * X⁻¹ = Y⁻¹ * T
    calc
      T * X⁻¹ = Y⁻¹ * (Y*T) * X⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ hY]
      _ = Y⁻¹ * T := by
        rw [← hx, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hX]
  have rA : R A A' := hA
  have rB : R B B' := hB
  have rAB := ra rA rB
  have rleft : R (midpointLeft h A B) (midpointLeft h A' B') :=
    ra (rs r1 (rc _ rB)) (rc _ (rm rB rAB))
  have rright : R (midpointRight h A B) (midpointRight h A' B') :=
    ra (ra r1 (rc _ rA)) (rc _ (rm rA rAB))
  have rmid : R (midpoint h A B) (midpoint h A' B') := rm (ri rleft hL hL') rright
  have rfinal : R (finalLeft h A B) (finalLeft h A' B') :=
    ra (rs r1 (rc _ rB)) (rc _ (rm rB rAB))
  exact rm (ri rfinal hF hF') (ra (ra (ra r1 (rc _ rA)) (rc _ (rm rA rAB)))
    (rc _ (rm (rm (rs rA rB) rAB) rmid)))
