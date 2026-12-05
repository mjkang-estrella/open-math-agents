import OMAStatements.S_mo_510737

namespace OMA.X_mo_510737

open OMA.S_mo_510737

variable {n : ℕ} [NeZero n]

private theorem phase (ω : ℂ) (hω : ω ^ n = 1) :
    ∃ c : ZMod n, ∀ a j : ZMod n, ZMod.stdAddChar (j * (c * a)) = ω ^ (j.val * a.val) := by
  obtain ⟨i, hi, h⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one hω
  have hchar : ZMod.stdAddChar (i : ZMod n) = ω := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ← h, ← Complex.exp_nat_mul]
    congr 1
    ring
  refine ⟨i, fun a j => ?_⟩
  rw [← hchar, ← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

private theorem transform_apply (u : ZMod n → ℂ) (r : ZMod n) :
    transform u r = ∑ b, ZMod.stdAddChar (b * r) * u b := by
  simp only [transform, ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul]

set_option maxHeartbeats 1500000 in
private theorem convolution_transform (c a l : ZMod n)
    (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    transform (twisted c X Y a) l =
      ∑ i, transform (X i) (c * a + l) * transform (Y (a - i)) l := by
  let ψ : AddChar (ZMod n) ℂ := ZMod.stdAddChar
  calc
    _ = ∑ i, ∑ j, ∑ b, ψ (b * l) * (ψ (j * (c * a)) * X i j * Y (a - i) (b - j)) := by
      rw [transform_apply]
      simp only [twisted, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, (ψ (j * (c * a + l)) * X i j) * (ψ (k * l) * Y (a - i) k) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      refine Fintype.sum_equiv (Equiv.addLeft j).symm _ _ fun b => ?_
      change ψ (b * l) * (ψ (j * (c * a)) * X i j * Y (a - i) (b - j)) =
        (ψ (j * (c * a + l)) * X i j) * (ψ ((-j + b) * l) * Y (a - i) (-j + b))
      rw [show -j + b = b - j by abel]
      have hphase : ψ (b * l) * ψ (j * (c * a)) =
          ψ (j * (c * a + l)) * ψ ((b - j) * l) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      linear_combination (X i j * Y (a - i) (b - j)) * hphase
    _ = _ := by
      simp only [transform_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      rfl

private theorem transform_bijective : Function.Bijective (@transform n _) := by
  let Q : (ZMod n → ℂ) ≃ₗ[ℂ] (ZMod n → ℂ) := ZMod.dft
  constructor
  · intro u v h
    apply Q.injective
    funext r
    simpa [transform, Q] using congrFun h (-r)
  · intro w
    refine ⟨Q.symm (fun r => w (-r)), ?_⟩
    funext r
    change Q (Q.symm (fun s => w (-s))) (-r) = w r
    rw [Q.apply_symm_apply, neg_neg]

private theorem reindex_bijective (R : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n)) :
    Function.Bijective (fun (X : Matrix (ZMod n) (ZMod n) ℂ) (r s : ZMod n) =>
      transform (X (R (r, s)).1) (R (r, s)).2) := by
  let T := Equiv.ofBijective (@transform n _) transform_bijective
  constructor
  · intro X Y h
    funext i j
    apply congrFun (T.injective ?_) j
    funext l
    let q := R.symm (i, l)
    have he := congrFun (congrFun h q.1) q.2
    change transform (X (R (q.1, q.2)).1) (R (q.1, q.2)).2 =
      transform (Y (R (q.1, q.2)).1) (R (q.1, q.2)).2 at he
    change transform (X i) l = transform (Y i) l
    simpa [q] using he
  · intro Y
    let Z (i : ZMod n) := T.symm (fun l => Y (R.symm (i, l)).1 (R.symm (i, l)).2)
    refine ⟨Z, ?_⟩
    funext r s
    change T (Z (R (r, s)).1) (R (r, s)).2 = Y r s
    simp [Z]

end OMA.X_mo_510737

open OMA.S_mo_510737 OMA.X_mo_510737 in
set_option maxHeartbeats 1300000 in
theorem OMA.solution : type_of% @OMA.S_mo_510737.main := by
  intro n hn
  let L : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) :=
    ⟨fun p => (p.1 - p.2, p.1), fun p => (p.2, p.2 - p.1),
      by rintro ⟨r, s⟩; simp, by rintro ⟨r, s⟩; simp⟩
  let R : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) :=
    ⟨fun p => (p.1 - p.2, p.2), fun p => (p.1 + p.2, p.2),
      by rintro ⟨r, s⟩; simp, by rintro ⟨r, s⟩; simp⟩
  refine ⟨phase, convolution_transform, reindex_bijective L, reindex_bijective R, ?_⟩
  intro X Y
  ext r s
  change transform (twisted 1 X Y (r - s)) s =
    ∑ k, transform (X (r - k)) r * transform (Y (k - s)) s
  rw [convolution_transform, one_mul, sub_add_cancel]
  let P : Equiv.Perm (ZMod n) :=
    ⟨fun i => r - i, fun i => r - i, fun i => sub_sub_cancel _ _, fun i => sub_sub_cancel _ _⟩
  refine Fintype.sum_equiv P _ _ fun i => ?_
  change _ = transform (X (r - (r - i))) r * transform (Y (r - i - s)) s
  rw [sub_sub_cancel, show r - i - s = r - s - i by abel]
