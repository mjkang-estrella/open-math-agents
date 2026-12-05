import OMAStatements.S_arxiv_1910_08260
import Mathlib.Tactic

open Set intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_08260.main := by
  intro x y dx dy l r a b hlr ha hb hxl hyl hxr hyr hx hy hdx hdy
  dsimp only
  have ax : StrictAntiOn x (Icc l r) := strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun t ht => (hx t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hx t (interior_subset ht)).deriv.symm ▸ hdx t (interior_subset ht))
  have ay : StrictMonoOn y (Icc l r) := strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hy t (interior_subset ht)).deriv.symm ▸ hdy t (interior_subset ht))
  let g := fun t => y t - x t
  let d := fun t => dy t - dx t
  have hg (t) (ht : t ∈ Icc l r) : HasDerivAt g (d t) t := (hy t ht).sub (hx t ht)
  have hu := uIcc_of_le hlr.le
  trans ∫ t in l..r, d t
  · apply integral_congr
    rw [hu]
    intro t ht
    have dt := hdx t ht
    have et := hdy t ht
    have det : 0 < x t * dy t - dx t * y t := by
      rcases lt_or_eq_of_le ht.2 with h | rfl
      · have xp := ax ht (right_mem_Icc.mpr hlr.le) h
        have yp := ay.monotoneOn (left_mem_Icc.mpr hlr.le) ht ht.1
        rw [hxr] at xp
        rw [hyl] at yp
        have hp := mul_pos xp et
        have hn := mul_nonpos_of_nonpos_of_nonneg dt.le yp
        linarith
      · rw [hxr, hyr, zero_mul, zero_sub]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos dt hb)
    dsimp [d]
    field_simp [det.ne', dt.ne, et.ne']
    ring
  · have hi : IntervalIntegrable d MeasureTheory.volume l r := by
      apply intervalIntegrable_deriv_of_nonneg (g := g)
      · rw [hu]; exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
      · simpa [min_eq_left hlr.le, max_eq_right hlr.le] using
          (fun t (ht : t ∈ Ioo l r) => hg t (Ioo_subset_Icc_self ht))
      · rw [min_eq_left hlr.le, max_eq_right hlr.le]
        intro t ht
        exact sub_nonneg.mpr ((hdx t (Ioo_subset_Icc_self ht)).le.trans (hdy t (Ioo_subset_Icc_self ht)).le)
    rw [integral_eq_sub_of_hasDerivAt (f' := d) (f := g) (by simpa [hu] using hg) hi]
    simp [g, hyr, hyl, hxr, hxl, add_comm]
