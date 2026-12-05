import OMAStatements.S_arxiv_2503_13191

open Finset OMA.S_arxiv_2503_13191

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13191.main := by
  classical
  intro E _ _ d β s f
  simp only [steinOp, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  let up (x : E → Bool) := Function.update x e true
  let dn (x : E → Bool) := Function.update x e false
  let score (x : E → Bool) := ∑ i, β i * s x i
  let weight (x : E → Bool) := Real.exp (score x)
  let Z := ∑ x : E → Bool, weight x
  let T (x : E → Bool) :=
    sigmoid (∑ i, β i * (s (up x) i - s (dn x) i)) * (f (up x) - f (dn x)) + f (dn x) - f x
  let q (x : E → Bool) := weight x / Z * T x
  change (∑ x, q x) = 0
  have hweight (x : E → Bool) : 0 < weight x := Real.exp_pos _
  have hZ : 0 < Z := sum_pos (fun x _ => hweight x) ⟨fun _ => false, mem_univ _⟩
  have hsig (x : E → Bool) :
      sigmoid (∑ i, β i * (s (up x) i - s (dn x) i)) =
        weight (up x) / (weight (up x) + weight (dn x)) := by
    have hh : (∑ i, β i * (s (up x) i - s (dn x) i)) = score (up x) - score (dn x) := by
      simp [score, mul_sub, sum_sub_distrib]
    rw [hh, sigmoid, neg_sub, Real.exp_sub]
    change 1 / (1 + weight (dn x) / weight (up x)) = _
    have ha := hweight (up x)
    have hb := hweight (dn x)
    field_simp [ha.ne', (add_pos ha hb).ne']
    all_goals ring
  have hpairs (x : E → Bool) : q (up x) + q (dn x) = 0 := by
    dsimp only [q, T]
    rw [hsig, hsig]
    have huu : up (up x) = up x := Function.update_idem _ _ _
    have hdu : dn (up x) = dn x := Function.update_idem _ _ _
    have hud : up (dn x) = up x := Function.update_idem _ _ _
    have hdd : dn (dn x) = dn x := Function.update_idem _ _ _
    rw [huu, hdu, hud, hdd]
    field_simp [hZ.ne', (add_pos (hweight (up x)) (hweight (dn x))).ne']
    all_goals ring
  let flip (x : E → Bool) := Function.update x e (!(x e))
  have hf : Function.Involutive flip := by
    intro x
    simp [flip, Function.update_idem, Function.update_eq_self]
  have hxpair (x : E → Bool) : q x + q (flip x) = 0 := by
    cases h : x e
    · have hx : dn x = x := Function.update_eq_self_iff.mpr h.symm
      have hflip : flip x = up x := by simp [flip, up, h]
      rw [hflip, ← hx, add_comm]
      simpa only [hx] using hpairs x
    · have hx : up x = x := Function.update_eq_self_iff.mpr h.symm
      have hflip : flip x = dn x := by simp [flip, dn, h]
      simpa only [hx, hflip] using hpairs x
  have hswap : (∑ x, q (flip x)) = ∑ x, q x := ((⟨flip, flip, hf, hf⟩ : (E → Bool) ≃ (E → Bool))).sum_comp q
  have hs : (∑ x, (q x + q (flip x))) = 0 := sum_eq_zero fun x _ => hxpair x
  rw [sum_add_distrib, hswap] at hs
  linarith
