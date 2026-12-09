import OMAStatements.S_mo_501779

namespace OMA.S_mo_501779

open scoped BigOperators
open Matrix

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_one : phase 1 = 1 := by
  simpa [phase] using Complex.exp_two_pi_mul_I

private theorem phase_sub_one (a : ℝ) : phase (a - 1) = phase a := by
  simpa [phase_add, phase_one] using (phase_add (a - 1) 1).symm

private theorem phase_add_one (a : ℝ) : phase (a + 1) = phase a := by
  simp [phase_add, phase_one]

private theorem phase_neg (a : ℝ) : phase (-a) = star (phase a) := by
  unfold phase
  change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem phase_eq_phase_imp (a b : ℝ) (h : phase a = phase b) :
    ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n, ?_⟩
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im] at hi
  nlinarith [Real.pi_pos]

private theorem phase_inj_of_small {a b : ℝ}
    (ha : a ∈ Set.Icc (-(1/3 : ℝ)) (1/3)) (hb : b ∈ Set.Icc (-(1/3 : ℝ)) (1/3))
    (h : phase a = phase b) : a = b := by
  obtain ⟨n, hn⟩ := phase_eq_phase_imp a b h
  have hnlo : (-1 : ℝ) < n := by linarith [ha.1, hb.2]
  have hnhi : (n : ℝ) < 1 := by linarith [ha.2, hb.1]
  have hnlo' : (-1 : ℤ) < n := by exact_mod_cast hnlo
  have hnhi' : n < (1 : ℤ) := by exact_mod_cast hnhi
  have hz : n = 0 := by omega
  simpa [hz] using hn

private theorem phase_star_mul (a : ℝ) : star (phase a) * phase a = 1 := by
  rw [← phase_neg, ← phase_add, neg_add_cancel, phase_zero]

private theorem phase_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ j ∈ s, phase (a j)) = phase (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i s hi ih => simp [hi, ih, phase_add]

private abbrev conjugate (u : U3) (a : Mat) : Mat := u.val * a * star u.val

private theorem u_star (u : U3) : u.val * star u.val = 1 :=
  Unitary.mul_star_self_of_mem u.property

private theorem star_u (u : U3) : star u.val * u.val = 1 :=
  Unitary.star_mul_self_of_mem u.property

private theorem conjugate_one (u : U3) : conjugate u 1 = 1 := by
  change u.val * 1 * star u.val = 1
  rw [mul_one, u_star]

private theorem conjugate_mul (u : U3) (a b : Mat) :
    conjugate u (a * b) = conjugate u a * conjugate u b := by
  simp only [show ∀ z : Mat, star u.val * (u.val * z) = z from fun z => by
    rw [← mul_assoc, star_u, one_mul], mul_assoc]

private theorem unconjugate (u : U3) (a : Mat) :
    star u.val * conjugate u a * u.val = a := by
  rw [← mul_assoc (star u.val) (u.val * a), ← mul_assoc (star u.val) u.val, star_u]
  rw [one_mul, mul_assoc, star_u, mul_one]

private theorem conjugate_injective (u : U3) : Function.Injective (conjugate u) := by
  intro a b h
  simpa [unconjugate] using congrArg (fun x => star u.val * x * u.val) h

private theorem conjugate_star (u : U3) (a : Mat) :
    star (conjugate u a) = conjugate u (star a) := by
  simp [star_mul, mul_assoc]

private theorem conjugate_det (u : U3) (a : Mat) : (conjugate u a).det = a.det := by
  have h := congrArg Matrix.det (u_star u)
  simp only [Matrix.det_mul, Matrix.det_one] at h
  simp only [Matrix.det_mul]
  rw [mul_right_comm, h, one_mul]

private theorem conjugate_scalar (u : U3) (z : ℂ) :
    conjugate u (Matrix.scalar (Fin 3) z) = Matrix.scalar (Fin 3) z := by
  unfold conjugate
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc]
  rw [mul_one, u_star]

private theorem diagonal_star (a : Fin 3 → ℂ) :
    star (diagonal a : Mat) = diagonal (fun i => star (a i)) := by
  simp [Matrix.star_eq_conjTranspose]

private theorem diag_phase_mem (a : Fin 3 → ℝ) :
    diagonal (fun j => phase (a j)) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', diagonal_star, diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  exact phase_star_mul (a i)

private noncomputable def anglePoint (u : U3) (a : Fin 3 → ℝ) (ha : ∑ j, a j = 0) :
    SU3 :=
  ⟨angleMatrix u a, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    change conjugate u (diagonal _) ∈ _ ∧ (conjugate u (diagonal _)).det = _
    refine ⟨mul_mem (mul_mem u.property (diag_phase_mem a)) (Unitary.star_mem u.property), ?_⟩
    rw [conjugate_det, Matrix.det_diagonal, phase_prod, ha, phase_zero]⟩

private theorem angle_zero (u : U3) : angleMatrix u (fun _ => 0) = 1 := by
  change conjugate u (diagonal (fun _ => phase 0)) = 1
  rw [phase_zero, Matrix.diagonal_one, conjugate_one]

private theorem angle_add (u : U3) (a b : Fin 3 → ℝ) :
    angleMatrix u (fun j => a j + b j) = angleMatrix u a * angleMatrix u b := by
  unfold angleMatrix
  rw [← conjugate_mul, Matrix.diagonal_mul_diagonal]
  simp only [phase_add]

private theorem angle_neg (u : U3) (a : Fin 3 → ℝ) :
    angleMatrix u (fun j => -a j) = star (angleMatrix u a) := by
  unfold angleMatrix
  rw [show star (conjugate u (diagonal _)) = conjugate u (star (diagonal _)) from
    conjugate_star _ _, diagonal_star]
  simp only [phase_neg]

private theorem phase_cubed (a : ℝ) : phase a ^ 3 = phase (3 * a) := by
  rw [pow_succ, pow_two, ← phase_add, ← phase_add]
  congr 1
  ring

private theorem phase_cubic_pos : phase (1/3) ^ 3 = 1 := by
  rw [phase_cubed, show (3 : ℝ) * (1/3) = 1 by norm_num, phase_one]

private theorem phase_cubic_neg : phase (-(1/3)) ^ 3 = 1 := by
  rw [phase_cubed, show (3 : ℝ) * (-(1/3)) = 0 - 1 by norm_num, phase_sub_one,
    phase_zero]

private theorem phase_square : phase (1/3) ^ 2 = phase (-(1/3)) := by
  rw [pow_two, ← phase_add]
  convert (phase_sub_one ((1/3 : ℝ) + 1/3)).symm using 1 <;> norm_num

private theorem cubic_roots {x : ℂ} (h : x ^ 3 = 1) :
    x = 1 ∨ x = phase (1/3) ∨ x = phase (-(1/3)) := by
  let q := phase (1/3)
  have hq : q ^ 3 = 1 := phase_cubic_pos
  have hne : q ≠ 1 := by
    intro he
    have key := phase_inj_of_small (a := 1/3) (b := 0)
      (by constructor <;> norm_num) (by constructor <;> norm_num) (he.trans phase_zero.symm)
    norm_num at key
  have hsum : 1 + q + q ^ 2 = 0 := by
    have hfac : (q - 1) * (1 + q + q ^ 2) = 0 := by linear_combination hq
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hfac : ((x - 1) * (x - q)) * (x - q ^ 2) = 0 := by
    linear_combination h + (x - x ^ 2) * hsum + (x - 1) * hq
  rw [← phase_square]
  simpa [q, sub_eq_zero] using (or_assoc.mp ((mul_eq_zero.mp hfac).imp_left mul_eq_zero.mp))

private noncomputable def scalarPoint (t : ℝ) (ht : phase t ^ 3 = 1) : SU3 :=
  ⟨Matrix.scalar (Fin 3) (phase t), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.scalar_apply]
    exact ⟨diag_phase_mem (fun _ => t), by simpa [Matrix.det_diagonal, Fin.prod_univ_three, pow_succ,
      pow_two] using ht⟩⟩

private noncomputable abbrev scalarPos := scalarPoint (1/3) phase_cubic_pos
private noncomputable abbrev scalarNeg := scalarPoint (-(1/3)) phase_cubic_neg

private theorem scalar_inv : scalarPos⁻¹ = scalarNeg := by
  apply Subtype.ext
  change star (Matrix.scalar (Fin 3) (phase (1/3))) = Matrix.scalar _ (phase (-(1/3)))
  rw [Matrix.scalar_apply, Matrix.scalar_apply, diagonal_star, phase_neg]

private theorem distinct_diagonal_centralizer {d : Fin 3 → ℂ} (hd : Function.Injective d)
    {b : Mat} (hb : diagonal d * b = b * diagonal d) : b = diagonal b.diag := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · rw [diagonal_apply_ne _ h]
    have he := congrArg (fun x : Mat => x i j) hb
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hz : (d i - d j) * b i j = 0 := by linear_combination he
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun h' => h (hd h')))

private theorem diagonal_centralizers_commute (u : U3) {d : Fin 3 → ℂ}
    (hd : Function.Injective d) (b c : Mat)
    (hb : conjugate u (diagonal d) * b = b * conjugate u (diagonal d))
    (hc : conjugate u (diagonal d) * c = c * conjugate u (diagonal d)) : b * c = c * b := by
  let v : U3 := ⟨star u.val, Unitary.star_mem u.property⟩
  have h_inv (x : Mat) : conjugate u (conjugate v x) = x := by
    have hh : star v.val = u.val := star_star _
    simpa only [conjugate, hh] using (unconjugate v x)
  obtain ⟨b', rfl⟩ : ∃ b', b = conjugate u b' := ⟨_, (h_inv b).symm⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = conjugate u c' := ⟨_, (h_inv c).symm⟩
  rw [← conjugate_mul, ← conjugate_mul] at hb hc ⊢
  apply conjugate_injective u
  nth_rw 1 [distinct_diagonal_centralizer hd (conjugate_injective u hb)]
  nth_rw 2 [distinct_diagonal_centralizer hd (conjugate_injective u hb)]
  rw [distinct_diagonal_centralizer hd (conjugate_injective u hc)]
  simp [diagonal_mul_diagonal, mul_comm]

private theorem diag_cube_roots {d : Fin 3 → ℂ} (hc : ∀ i, d i ^ 3 = 1)
    (hp : ∏ i, d i = 1) : Function.Injective d ∨ ∃ c, ∀ i, d i = c := by
  rw [Fin.prod_univ_three] at hp
  have key {x y : ℂ} (hx : x ^ 3 = 1) (hxy : x * x * y = 1) : y = x := by
    have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    apply mul_left_cancel₀ (mul_ne_zero hx0 hx0)
    rw [hxy, ← pow_two, ← pow_succ, hx]
  by_cases h01 : d 0 = d 1
  · right
    have h20 : d 2 = d 0 := key (hc 0) (by simpa [← h01] using hp)
    exact ⟨d 0, by intro i; fin_cases i <;> first | rfl | exact h01.symm | exact h20⟩
  by_cases h02 : d 0 = d 2
  · right
    have h10 : d 1 = d 0 := key (hc 0) (by simpa [← h02, mul_right_comm] using hp)
    exact ⟨d 0, by intro i; fin_cases i <;> first | rfl | exact h10 | exact h02.symm⟩
  by_cases h12 : d 1 = d 2
  · right
    have h01' : d 0 = d 1 := key (hc 1) (by rw [← h12] at hp; linear_combination hp)
    exact ⟨d 1, by intro i; fin_cases i <;> first | rfl | exact h01' | exact h12.symm⟩
  left
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction | exact (by
    exfalso
    first | exact h01 h.symm | exact h02 h.symm | exact h12 h.symm)

private theorem alternating_six_noncommutes :
    ∃ a b : alternatingGroup (Fin 6), a * b ≠ b * a := by
  let p : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 2
  let q : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 3
  have hp : p ∈ alternatingGroup (Fin 6) := by
    simp [p, Equiv.Perm.mem_alternatingGroup]
  have hq : q ∈ alternatingGroup (Fin 6) := by
    simp [q, Equiv.Perm.mem_alternatingGroup]
  refine ⟨⟨p, hp⟩, ⟨q, hq⟩, ?_⟩
  intro h
  have h' := congrArg (fun x : alternatingGroup (Fin 6) => x.val 0) h
  change (p * q) 0 = (q * p) 0 at h'
  have hne : (p * q) 0 ≠ (q * p) 0 := by decide
  exact hne h'

/-- A nonscalar cube root with determinant one has an abelian centralizer. -/
private theorem contains_scalars (m : MetricSpace SU3) (hm : IsFrobeniusDistance m)
    (H : Subgroup SU3) (hH : IsCentralTripleCover H) : scalarPos ∈ H ∧ scalarNeg ∈ H := by
  obtain ⟨p, hp, hcard, hz⟩ := hH
  letI : Finite p.ker := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := p.ker) 3 (by rw [hcard])
  let z : H := k.val
  have hKpow : k ^ 3 = 1 := by simpa only [hk] using pow_orderOf_eq_one k
  have hZpow : z ^ 3 = 1 := congrArg Subtype.val hKpow
  have hZne : z ≠ 1 := by
    intro h
    have hk1 : k = 1 := Subtype.ext h
    rw [hk1, orderOf_one] at hk
    norm_num at hk
  have hZcentral : z ∈ Subgroup.center H := hz k.property
  obtain ⟨u, a, ha, hza, _⟩ := (hm 1 z.val).1
  change (1⁻¹ * z.val : SU3).val = angleMatrix u a at hza
  simp only [inv_one, one_mul] at hza
  let d (i : Fin 3) := phase (a i)
  change z.val.val = conjugate u (diagonal d) at hza
  have hc : ∀ i, d i ^ 3 = 1 := by
    have h := congrArg (fun x : H => x.val.val) hZpow
    change z.val.val ^ 3 = 1 at h
    rw [hza, pow_succ, pow_two, ← conjugate_mul, ← conjugate_mul, ← conjugate_one u] at h
    have h' := congrArg Matrix.diag (conjugate_injective u h)
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diag_diagonal, Matrix.diag_one] at h'
    intro i
    simpa [pow_succ, pow_two] using congrFun h' i
  have hprod : ∏ i, d i = 1 := by
    simp only [d, phase_prod, ha, phase_zero]
  obtain hi | ⟨l, hl⟩ := diag_cube_roots hc hprod
  · exfalso
    obtain ⟨r, s, hcomm⟩ := alternating_six_noncommutes
    obtain ⟨b, rfl⟩ := hp r
    obtain ⟨c, rfl⟩ := hp s
    have comm (x : H) :
        conjugate u (diagonal d) * x.val.val = x.val.val * conjugate u (diagonal d) := by
      have h := (Subgroup.mem_center_iff.mp hZcentral x).symm
      rw [← hza]
      exact congrArg (fun g : H => g.val.val) h
    have hh := diagonal_centralizers_commute u hi b.val.val c.val.val (comm b) (comm c)
    have hh' : b * c = c * b := Subtype.ext (Subtype.ext hh)
    exact hcomm (by simpa using congrArg p hh')
  have heq : z.val.val = Matrix.scalar (Fin 3) l := by
    rw [show d = fun _ => l from funext hl, ← Matrix.scalar_apply, conjugate_scalar] at hza
    exact hza
  have hpow : l ^ 3 = 1 := by rw [← hl 0]; exact hc 0
  obtain h1 | hpos | hneg := cubic_roots hpow
  · exfalso
    apply hZne
    exact Subtype.ext (Subtype.ext (by simpa [h1] using heq))
  · have hz' : z.val = scalarPos := by
      apply Subtype.ext
      change z.val.val = Matrix.scalar _ (phase (1/3))
      rwa [hpos] at heq
    exact ⟨hz' ▸ z.property, scalar_inv ▸ H.inv_mem (hz' ▸ z.property)⟩
  · have hz' : z.val = scalarNeg := by
      apply Subtype.ext
      change z.val.val = Matrix.scalar _ (phase (-(1/3)))
      rwa [hneg] at heq
    have hneg' : scalarNeg ∈ H := hz' ▸ z.property
    exact ⟨by simpa [← scalar_inv] using H.inv_mem hneg', hneg'⟩

private theorem distance_nonneg (m : MetricSpace SU3) (x y : SU3) : 0 ≤ m.dist x y :=
  @dist_nonneg _ m.toPseudoMetricSpace x y

private theorem distance_symm (m : MetricSpace SU3) (x y : SU3) : m.dist x y = m.dist y x :=
  @dist_comm _ m.toPseudoMetricSpace x y

private theorem distance_tri (m : MetricSpace SU3) (x y z : SU3) :
    m.dist x z ≤ m.dist x y + m.dist y z :=
  @dist_triangle _ m.toPseudoMetricSpace x y z

private theorem distance_self (m : MetricSpace SU3) (x : SU3) : m.dist x x = 0 :=
  @dist_self _ m.toPseudoMetricSpace x

private theorem distance_left (m : MetricSpace SU3) (hm : IsFrobeniusDistance m)
    (a x y : SU3) : m.dist (a*x) (a*y) = m.dist x y := by
  have hs : m.dist (a*x) (a*y) ^ 2 = m.dist x y ^ 2 := by
    have he : (a*x)⁻¹ * (a*y) = x⁻¹ * y := by simp [mul_assoc]
    exact ((he ▸ hm (a*x) (a*y)) : IsLeast (angleLengths (x⁻¹*y))
      (m.dist (a*x) (a*y) ^ 2)).unique (hm x y)
  nlinarith [distance_nonneg m (a*x) (a*y), distance_nonneg m x y,
    mul_nonneg (distance_nonneg m (a*x) (a*y)) (distance_nonneg m x y)]

private theorem distance_upper (m : MetricSpace SU3) (hm : IsFrobeniusDistance m)
    {x y : SU3} (u : U3) (a : Fin 3 → ℝ) (ha : ∑ j, a j = 0)
    (hxa : (x⁻¹ * y).val = angleMatrix u a) : m.dist x y ^ 2 ≤ ∑ j, a j ^ 2 :=
  (hm x y).2 ⟨u, a, ha, hxa, rfl⟩

private noncomputable def shift (i : Fin 3) (s : ℝ) (a : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  a j + s/3 - if j = i then s else 0

private theorem sum_shift (i : Fin 3) (s : ℝ) (a : Fin 3 → ℝ) :
    ∑ j, shift i s a j = ∑ j, a j := by
  fin_cases i <;> simp [Fin.sum_univ_three, shift] <;> ring

private theorem sq_shift (i : Fin 3) (s : ℝ) (a : Fin 3 → ℝ) :
    ∑ j, shift i s a j ^ 2 =
      (∑ j, a j ^ 2) + 2*s/3*(∑ j, a j) - 2*s*a i + 2*s^2/3 := by
  fin_cases i <;> simp [Fin.sum_univ_three, shift] <;> ring

private theorem angle_shift (u : U3) (i : Fin 3) (s : ℝ) (hs : phase s = 1)
    (a : Fin 3 → ℝ) :
    angleMatrix u (shift i s a) = Matrix.scalar (Fin 3) (phase (s/3)) * angleMatrix u a := by
  have hphase (c : ℝ) : phase (c-s) = phase c := by
    simpa [hs, sub_add_cancel] using (phase_add (c-s) s).symm
  have fun_eq : (fun j => phase (shift i s a j)) = fun j => phase (s/3) * phase (a j) := by
    funext j
    by_cases h : j = i <;> simp [shift, h, hphase, phase_add, mul_comm]
  change conjugate u (diagonal (fun j => phase (shift i s a j))) =
      _ * conjugate u (diagonal (fun j => phase (a j)))
  rw [fun_eq, ← conjugate_scalar u (phase (s/3)), ← conjugate_mul]
  congr 1
  rw [Matrix.scalar_apply, diagonal_mul_diagonal]

/-- Comparison with the two scalar sites bounds each minimizing eigenangle. -/
private theorem small_angles (m : MetricSpace SU3) (hm : IsFrobeniusDistance m)
    (H : Subgroup SU3) (hs : scalarPos ∈ H ∧ scalarNeg ∈ H)
    (x : SU3) (hx : x ∈ cell m H 1) :
    ∃ (u : U3) (a : Fin 3 → ℝ), (∑ j, a j) = 0 ∧ x.val = angleMatrix u a ∧
      m.dist 1 x ^ 2 = ∑ j, a j ^ 2 ∧ ∀ i, a i ∈ Set.Icc (-(1/3 : ℝ)) (1/3) := by
  obtain ⟨u, a, ha, hxa, hd⟩ := (hm 1 x).1
  simp only [inv_one, one_mul] at hxa
  refine ⟨u, a, ha, hxa, hd, fun i => ?_⟩
  have compare (c : H) (s : ℝ) (hphase : phase s = 1)
      (hc : (c.val⁻¹).val = Matrix.scalar _ (phase (s/3))) :
      ∑ j, a j ^ 2 ≤ ∑ j, shift i s a j ^ 2 := by
    have hle : m.dist 1 x ≤ m.dist c x := by
      rw [distance_symm m 1 x, distance_symm m c x]
      exact hx c
    have hsquare : m.dist 1 x ^ 2 ≤ m.dist c x ^ 2 := by
      nlinarith [distance_nonneg m 1 x, distance_nonneg m c x]
    rw [← hd]
    refine hsquare.trans (distance_upper m hm u _ ((sum_shift i s a).trans ha) ?_)
    change (c.val⁻¹).val * x.val = angleMatrix u (shift i s a)
    rw [hc, hxa, angle_shift u i s hphase]
  have hnegInv : scalarNeg⁻¹ = scalarPos := by rw [← scalar_inv, inv_inv]
  have hplus := compare ⟨scalarNeg, hs.2⟩ 1 phase_one (by
    change scalarNeg⁻¹.val = _
    rw [hnegInv]
    rfl)
  have hminus := compare ⟨scalarPos, hs.1⟩ (-1) (by
    simpa [phase_one] using (phase_neg 1)) (by
    change scalarPos⁻¹.val = _
    rw [scalar_inv]
    change Matrix.scalar _ (phase (-(1/3))) = Matrix.scalar _ (phase (-1/3))
    rw [neg_div])
  rw [sq_shift, ha] at hplus hminus
  exact ⟨by linarith, by linarith⟩

private theorem entry_norm_le_one (u : U3) (i j : Fin 3) : ‖u.val i j‖ ≤ 1 := by
  have hu := congrArg (fun x : Mat => (x i i).re) (u_star u)
  change (∑ k, u.val i k * (star u.val) k i).re = ((1 : Mat) i i).re at hu
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_apply, Complex.re_sum,
    Matrix.one_apply_eq, Complex.one_re] at hu
  change (∑ k, (u.val i k * (starRingEnd ℂ) (u.val i k)).re) = 1 at hu
  simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hu
  have h : ‖u.val i j‖ ^ 2 ≤ ∑ k, ‖u.val i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖u.val i k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [hu] at h
  nlinarith [norm_nonneg (u.val i j)]

private theorem unitary_compact : CompactSpace U3 := by
  apply isCompact_iff_compactSpace.mp
  have hbound : IsCompact {x : Mat | ∀ i j, x i j ∈ Metric.closedBall 0 1} := by
    exact (isCompact_closedBall (0 : ℂ) 1).matrix
  refine hbound.of_isClosed_subset ?_ ?_
  · change IsClosed {x : Mat | x ∈ Matrix.unitaryGroup (Fin 3) ℂ}
    simp only [Matrix.mem_unitaryGroup_iff]
    exact isClosed_eq (by fun_prop) continuous_const
  · intro x hx i j
    simpa [Metric.mem_closedBall, dist_zero_right] using entry_norm_le_one ⟨x, hx⟩ i j

private def smallAngleSet : Set (Fin 3 → ℝ) :=
  {a | (∑ i, a i) = 0 ∧ ∀ i, a i ∈ Set.Icc (-(1/3 : ℝ)) (1/3)}

private theorem small_angles_compact : CompactSpace smallAngleSet := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsCompact {a : Fin 3 → ℝ | ∀ i, a i ∈ Set.Icc (-(1/3 : ℝ)) (1/3)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hsum : Continuous (fun a : Fin 3 → ℝ => ∑ i, a i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact hc.inter_left (isClosed_eq hsum continuous_const)

private theorem intertwine (u v : U3) (d e : Mat) :
    conjugate u d = conjugate v e ↔ d * (star u.val * v.val) = (star u.val * v.val) * e := by
  have hl : star u.val * conjugate u d * v.val = d * (star u.val * v.val) := by
    change star u.val * (u.val * d * star u.val) * v.val = _
    calc
      _ = (star u.val * u.val) * d * (star u.val * v.val) := by noncomm_ring
      _ = _ := by rw [star_u, one_mul]
  have hr : star u.val * conjugate v e * v.val = (star u.val * v.val) * e := by
    change star u.val * (v.val * e * star v.val) * v.val = _
    calc
      _ = (star u.val * v.val) * e * (star v.val * v.val) := by noncomm_ring
      _ = _ := by rw [star_u, mul_one]
  constructor
  · intro h
    rw [← hl, ← hr, h]
  · intro h
    rw [← hl, ← hr] at h
    have h' := congrArg (fun x : Mat => u.val * x * star v.val) h
    have key (x : Mat) : u.val * (star u.val * x * v.val) * star v.val = x := by
      calc
        _ = (u.val * star u.val) * x * (v.val * star v.val) := by noncomm_ring
        _ = _ := by rw [u_star, u_star, one_mul, mul_one]
    simpa only [key] using h'

private abbrev AngleParams := U3 × smallAngleSet

private theorem sum_scale (a : Fin 3 → ℝ) (t : ℝ) :
    ∑ j, t*a j = t * (∑ j, a j) := by rw [Finset.mul_sum]

private theorem sq_sum_scale (a : Fin 3 → ℝ) (t : ℝ) :
    ∑ j, (t*a j)^2 = t^2 * (∑ j, a j^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private noncomputable def angleAt (p : AngleParams) (t : ℝ) : SU3 :=
  anglePoint p.1 (fun j => t * p.2.val j) (by rw [sum_scale, p.2.property.1, mul_zero])

private theorem angleAt_one_val (p : AngleParams) :
    (angleAt p 1).val = angleMatrix p.1 p.2.val := by
  change angleMatrix p.1 (fun j => 1 * p.2.val j) = _
  simp

private theorem angleAt_zero (p : AngleParams) : angleAt p 0 = 1 := by
  apply Subtype.ext
  change angleMatrix p.1 (fun j => 0 * p.2.val j) = 1
  simpa only [zero_mul] using angle_zero p.1

private theorem angleAt_eq (p q : AngleParams) (t : ℝ) (h : angleAt p 1 = angleAt q 1) :
    angleAt p t = angleAt q t := by
  have hval := congrArg Subtype.val h
  rw [angleAt_one_val, angleAt_one_val] at hval
  apply Subtype.ext
  change conjugate p.1 (diagonal _) = conjugate q.1 (diagonal _)
  apply (intertwine p.1 q.1 _ _).mpr
  have key := (intertwine p.1 q.1 _ _).mp hval
  ext i j
  let b : ℂ := (star p.1.val * q.1.val) i j
  have h' := congrArg (fun x : Mat => x i j) key
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h' ⊢
  change phase (t * p.2.val i) * b = b * phase (t * q.2.val j)
  by_cases hb : b = 0
  · simp [hb]
  · change phase (p.2.val i) * b = b * phase (q.2.val j) at h'
    have hpq : phase (p.2.val i) = phase (q.2.val j) :=
      mul_right_cancel₀ hb (h'.trans (mul_comm _ _))
    rw [phase_inj_of_small (p.2.property.2 i) (q.2.property.2 j) hpq, mul_comm]

private theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private theorem continuous_angleAt {X : Type*} [TopologicalSpace X]
    {p : X → AngleParams} {t : X → ℝ} (hp : Continuous p) (ht : Continuous t) :
    Continuous (fun z => angleAt (p z) (t z)) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : X => (p z).1.val *
    diagonal (fun j => phase (t z * (p z).2.val j)) * star (p z).1.val)
  have hu : Continuous (fun z : X => (p z).1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp hp)
  apply (hu.mul ?_).mul hu.star
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro j
  apply continuous_phase.comp
  have ha : Continuous (fun z : X => (p z).2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp hp)
  exact ht.mul ((continuous_apply j).comp ha)

private def smallMatrixSet : Set SU3 := Set.range (fun p : AngleParams => angleAt p 1)

private noncomputable def liftSmall (x : smallMatrixSet) : AngleParams :=
  x.property.choose

private theorem liftSmall_spec (x : smallMatrixSet) : angleAt (liftSmall x) 1 = x.val :=
  x.property.choose_spec

open scoped unitInterval

private noncomputable def interpolate (z : I × smallMatrixSet) : SU3 :=
  angleAt (liftSmall z.2) z.1

private theorem interpolate_eq (t : I) (x : smallMatrixSet) (p : AngleParams)
    (hp : angleAt p 1 = x.val) : interpolate (t, x) = angleAt p t :=
  angleAt_eq _ _ _ ((liftSmall_spec x).trans hp.symm)

private theorem interpolate_zero (x : smallMatrixSet) : interpolate (0, x) = 1 :=
  angleAt_zero _

private theorem interpolate_one (x : smallMatrixSet) : interpolate (1, x) = x.val :=
  liftSmall_spec x

/-- Compact diagonalization parameters give a quotient map onto the interpolation domain. -/
private theorem continuous_interpolate : Continuous interpolate := by
  let q : AngleParams → smallMatrixSet := fun a => ⟨angleAt a 1, ⟨a, rfl⟩⟩
  have hbase : Continuous (fun a : AngleParams => angleAt a 1) :=
    continuous_angleAt (p := id) (t := fun _ => 1) continuous_id continuous_const
  have hq : Continuous q := hbase.subtype_mk _
  let p : I × AngleParams → I × smallMatrixSet := fun z => (z.1, q z.2)
  have hp : Continuous p := continuous_fst.prodMk (hq.comp continuous_snd)
  have hs : Function.Surjective p := by
    intro z
    obtain ⟨r, hr⟩ := z.2.property
    exact ⟨(z.1, r), Prod.ext rfl (Subtype.ext hr)⟩
  letI : CompactSpace U3 := unitary_compact
  letI : CompactSpace smallAngleSet := small_angles_compact
  have hquot := hp.isClosedMap.isQuotientMap hp hs
  refine hquot.continuous_iff.mpr ?_
  have he : interpolate ∘ p = fun z : I × AngleParams => angleAt z.2 z.1 := by
    funext z
    exact interpolate_eq z.1 _ z.2 rfl
  rw [he]
  exact continuous_angleAt continuous_snd (continuous_subtype_val.comp continuous_fst)

/-- Splitting a minimizing angle vector gives the two distance bounds for the radial path. -/
private theorem interpolate_inside (m : MetricSpace SU3) (hm : IsFrobeniusDistance m)
    (H : Subgroup SU3) (hs : scalarPos ∈ H ∧ scalarNeg ∈ H)
    (x : smallMatrixSet) (hx : x.val ∈ cell m H 1) (t : I) :
    interpolate (t, x) ∈ cell m H 1 := by
  obtain ⟨u, a, ha, hxa, hmin, hbounds⟩ := small_angles m hm H hs x.val hx
  let p : AngleParams := (u, ⟨a, ha, hbounds⟩)
  have hp : angleAt p 1 = x.val := by
    apply Subtype.ext
    rw [angleAt_one_val, hxa]
  rw [interpolate_eq t x p hp]
  let y := angleAt p t
  have hya : y.val = angleMatrix u (fun j => (t : ℝ) * a j) := rfl
  have hz (s : ℝ) : ∑ j, s * a j = 0 := by rw [sum_scale, ha, mul_zero]
  have hfirst : m.dist 1 y ≤ (t : ℝ) * m.dist 1 x.val := by
    have h := distance_upper m hm u (fun j => (t : ℝ) * a j) (hz t)
      (x := 1) (y := y) (by simpa only [inv_one, one_mul] using hya)
    rw [sq_sum_scale, ← hmin, ← mul_pow] at h
    exact (sq_le_sq₀ (distance_nonneg m 1 y)
      (mul_nonneg (unitInterval.nonneg t) (distance_nonneg m 1 x.val))).mp h
  have hsecond : m.dist y x.val ≤ (1 - (t : ℝ)) * m.dist 1 x.val := by
    have hrel : (y⁻¹ * x.val).val = angleMatrix u (fun j => (1 - (t : ℝ)) * a j) := by
      change star y.val * x.val.val = _
      rw [hya, hxa, ← angle_neg, ← angle_add]
      congr 1
      funext j
      ring
    have h := distance_upper m hm u _ (hz (1-t)) hrel
    rw [sq_sum_scale, ← hmin, ← mul_pow] at h
    exact (sq_le_sq₀ (distance_nonneg m y x.val)
      (mul_nonneg (unitInterval.one_minus_nonneg t) (distance_nonneg m 1 x.val))).mp h
  intro h
  change m.dist y 1 ≤ m.dist y h.val
  rw [distance_symm m y 1]
  have hx' : m.dist 1 x.val ≤ m.dist x.val h.val := by
    rw [distance_symm m 1 x.val]
    exact hx h
  have ht := distance_tri m x.val y h.val
  rw [distance_symm m x.val y] at ht
  linarith

private theorem translate_cell (m : MetricSpace SU3) (hm : IsFrobeniusDistance m)
    (H : Subgroup SU3) (c : H) (x : SU3) :
    x ∈ cell m H c ↔ c.val⁻¹ * x ∈ cell m H 1 := by
  have htran (h : H) : m.dist (c.val⁻¹ * x) h.val = m.dist x (c * h).val := by
    symm
    simpa [← mul_assoc] using distance_left m hm c.val (c.val⁻¹ * x) h.val
  have hc : m.dist (c.val⁻¹ * x) 1 = m.dist x c.val := by
    simpa using htran 1
  constructor
  · intro hx h
    change m.dist (c.val⁻¹ * x) 1 ≤ m.dist (c.val⁻¹ * x) h.val
    rw [hc, htran]
    exact hx (c * h)
  · intro hx h
    have hh : m.dist (c.val⁻¹ * x) 1 ≤ m.dist (c.val⁻¹ * x) (c⁻¹ * h : H).val :=
      hx (c⁻¹ * h)
    rwa [hc, htran, mul_inv_cancel_left] at hh

set_option maxHeartbeats 1500000 in
private theorem cells_simplyConnected (m : MetricSpace SU3) (hm : IsFrobeniusDistance m)
    (H : Subgroup SU3) (hH : IsCentralTripleCover H) (c : H) :
    SimplyConnectedSpace (cell m H c) := by
  have hs := contains_scalars m hm H hH
  let center : cell m H c := ⟨c.val, by
    intro h
    rw [distance_self]
    exact distance_nonneg m c.val h.val⟩
  let centered (x : cell m H c) : smallMatrixSet := ⟨c.val⁻¹ * x.val, by
    obtain ⟨u, a, ha, hxa, _, hb⟩ :=
      small_angles m hm H hs _ ((translate_cell m hm H c x.val).mp x.property)
    refine ⟨(u, ⟨a, ha, hb⟩), Subtype.ext ?_⟩
    rw [angleAt_one_val]
    exact hxa.symm⟩
  have hcentered : Continuous centered := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val
  let run (z : I × cell m H c) : cell m H c :=
    ⟨c.val * interpolate (z.1, centered z.2), by
      apply (translate_cell m hm H c _).mpr
      simpa [← mul_assoc] using
        interpolate_inside m hm H hs (centered z.2)
          ((translate_cell m hm H c z.2.val).mp z.2.property) z.1⟩
  have hrun : Continuous run := by
    apply Continuous.subtype_mk
    exact continuous_const.mul
      (continuous_interpolate.comp (continuous_fst.prodMk (hcentered.comp continuous_snd)))
  let h : (ContinuousMap.const (cell m H c) center).Homotopy
      (ContinuousMap.id (cell m H c)) :=
    { toFun := run
      continuous_toFun := hrun
      map_zero_left := fun x => by
        apply Subtype.ext
        change c.val * interpolate (0, centered x) = c.val
        rw [interpolate_zero, mul_one]
      map_one_left := fun x => by
        apply Subtype.ext
        change c.val * interpolate (1, centered x) = x.val
        rw [interpolate_one]
        change c.val * (c.val⁻¹ * x.val) = x.val
        simp [← mul_assoc] }
  letI : ContractibleSpace (cell m H c) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨center, ⟨h.symm⟩⟩
  exact SimplyConnectedSpace.ofContractible _

end OMA.S_mo_501779

open OMA.S_mo_501779 in
theorem OMA.solution : type_of% @OMA.S_mo_501779.main := by
  exact cells_simplyConnected
