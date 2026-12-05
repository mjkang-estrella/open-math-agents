import OMAStatements.S_mo_35387

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_35387.main := by
  intro N _ ι s a b k
  let w (j : ZMod N) := ZMod.stdAddChar (-(j*k))
  have hw (i j : ZMod N) : w (i + j) = w i * w j := by
    simp only [w, add_mul, neg_add, AddChar.map_add_eq_mul]
  have hwc (j : ZMod N) : w (-j) = star (w j) := by
    unfold w
    rw [neg_mul, neg_neg, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
    rw [(ZMod.toCircle (N := N)).map_neg_eq_inv, Circle.coe_inv_eq_conj]
    exact (star_star _).symm
  simp only [ZMod.dft_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul']
  change (∑ l, w l * ∑ t, s (t+l) a * star (s t b)) =
    (∑ j, w j * s j a) * ∑ t, star (w t) * star (s t b)
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [← Equiv.sum_comp (Equiv.addLeft t) (fun j : ZMod N =>
    (w j * s j a) * (star (w t) * star (s t b)))]
  apply sum_congr rfl
  intro l hl
  change w l * (s (t+l) a * star (s t b)) =
    (w (t+l) * s (t+l) a) * (star (w t) * star (s t b))
  rw [← hwc, hw t l]
  have hcancel : w t * w (-t) = 1 := by rw [← hw, add_neg_cancel]; simp [w]
  linear_combination -(s (t+l) a * star (s t b) * w l) * hcancel
