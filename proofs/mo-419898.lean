import OMAStatements.S_mo_419898

namespace OMA.S_mo_419898

open Module Matrix
open scoped BigOperators Matrix Kronecker

@[simp] private theorem fin_last_one : Fin.last 1 = (1 : Fin 2) := by decide
@[simp] private theorem rev_zero : (0 : Fin 2).rev = 1 := by decide
@[simp] private theorem rev_one : (1 : Fin 2).rev = 0 := by decide

private def alt : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

private def form : Matrix J J ℤ :=
  fun i j => if i.1 = j.1 then -(alt i.2.1 j.2.1 * alt i.2.2 j.2.2) else 0

private def kick : Matrix J J ℤ := fun i j =>
  if i.1 = 0 ∧ j.1 = 0 ∧ i.2.1 = 1 ∧ j.2.1 = 0 ∧ i.2.2 = j.2.2 then 1 else 0

private noncomputable def N := monodromy kick

private theorem N_apply (x : H) (s i j : Fin 2) :
    N x (s, i, j) = if s = 0 ∧ i = 1 then x (0, 0, j) else 0 := by
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [N, monodromy, Matrix.mulVec, dotProduct, kick,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem form_transpose : form.transpose = form := by
  ext ⟨s, a, b⟩ ⟨t, c, d⟩
  fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> decide

private theorem form_nondegenerate (x : H) (hx : ∀ y, pairing form x y = 0) : x = 0 := by
  ext ⟨s, a, b⟩
  have h := hx (Pi.single (s, a.rev, b.rev) 1)
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    simpa [pairing, form, alt, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.single_apply] using h

private theorem N_square : N.comp N = 0 := by
  ext x ⟨s, a, b⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, N_apply]
  split_ifs <;> simp_all

private theorem N_skew (x y : H) : pairing form (N x) y + pairing form x (N y) = 0 := by
  simp [pairing, form, alt, Fintype.sum_prod_type, Fin.sum_univ_two, N_apply]

private def plane (z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; z, w]

private def ePlane (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := plane z (star z)

private theorem ePlane_det (z : ℂ) (hz : z.im ≠ 0) : (ePlane z).det ≠ 0 := by
  simp only [ePlane, plane, Matrix.det_fin_two]
  intro he
  apply hz
  have him := congrArg Complex.im he
  simp [Complex.sub_im] at him
  linarith

private noncomputable def tensorMatrix
    (E U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) : Matrix J J ℂ :=
  let e : ((Fin 2 × Fin 2) × Fin 2) ≃ J := Equiv.prodComm _ _
  Matrix.reindex e e (Matrix.blockDiagonal fun s => E s ⊗ₖ U s)

private theorem tensorMatrix_apply (E U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (s i j t k l : Fin 2) :
    tensorMatrix E U (s, i, j) (t, k, l) =
      if s = t then E s i k * U s j l else 0 := rfl

private theorem tensorDet (E U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ s, (E s).det ≠ 0) (hU : ∀ s, (U s).det ≠ 0) :
    (tensorMatrix E U).det ≠ 0 := by
  simp only [tensorMatrix, Matrix.det_reindex_self, Matrix.det_blockDiagonal,
    Matrix.det_kronecker]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (pow_ne_zero _ (hE i)) (pow_ne_zero _ (hU i))

private noncomputable def tensorBasis (E U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ s, (E s).det ≠ 0) (hU : ∀ s, (U s).det ≠ 0) : Basis J ℂ H :=
  (Pi.basisFun ℂ J).map ((tensorMatrix E U).toLinearEquiv'
    (Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (tensorDet E U hE hU))))

private def tens (s : Fin 2) (x y : Fin 2 → ℂ) : H :=
  fun t => if t.1 = s then x t.2.1 * y t.2.2 else 0

private theorem tensorBasis_apply (E U : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ s, (E s).det ≠ 0) (hU : ∀ s, (U s).det ≠ 0)
    (s i j : Fin 2) :
    tensorBasis E U hE hU (s, i, j) =
      tens s (fun k => E s k i) (fun k => U s k j) := by
  ext ⟨t, k, l⟩
  rw [tensorBasis, Basis.map_apply, Pi.basisFun_apply]
  change (tensorMatrix E U *ᵥ Pi.single (s, i, j) 1) (t, k, l) = _
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, tensorMatrix_apply, tens]
  split_ifs with h
  · subst t
    rfl
  · rfl

private def detPair (x y : Fin 2 → ℂ) : ℂ := x 0 * y 1 - x 1 * y 0

private theorem form_tens (s t : Fin 2) (x y v w : Fin 2 → ℂ) :
    pairing form (tens s x y) (tens t v w) =
      if s = t then -(detPair x v * detPair y w) else 0 := by
  fin_cases s <;> fin_cases t <;>
    simp [pairing, form, alt, tens, detPair, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem N_tens (s : Fin 2) (x y : Fin 2 → ℂ) :
    N (tens s x y) = if s = 0 then tens s ![0, x 0] y else 0 := by
  ext ⟨t, i, j⟩
  fin_cases s <;> fin_cases t <;> fin_cases i <;> simp [N_apply, tens]


/-- The two weight-three planes have higher Hodge degree three or two. -/
private def wide (swap : Bool) (s : Fin 2) : Bool := if s = 0 then !swap else swap

private def slope (swap : Bool) (s : Fin 2) : ℂ :=
  if wide swap s then Complex.I else -Complex.I

private def secondPlane (swap : Bool) (s : Fin 2) := ePlane (slope swap s)

private def ellipticParam (z : ℂ) (s : Fin 2) : ℂ := if s = 0 then z else Complex.I

private def limitPlane (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if s = 0 then 1 else ePlane Complex.I

private def degree (swap : Bool) (j : J) : ℤ :=
  (if j.2.1 = 0 then 1 else 0) +
    if wide swap j.1 then (if j.2.2 = 0 then 3 else 0)
    else (if j.2.2 = 0 then 2 else 1)

private def partners (j : J) : J := (j.1, j.2.1.rev, j.2.2.rev)

private theorem secondDet (swap : Bool) (s : Fin 2) : (secondPlane swap s).det ≠ 0 := by
  apply ePlane_det
  by_cases h : wide swap s = true <;> simp [slope, h]

private theorem pureDet {z : ℂ} (hz : 0 < z.im) (s : Fin 2) :
    (ePlane (ellipticParam z s)).det ≠ 0 := by
  apply ePlane_det
  by_cases h : s = 0 <;> simp [ellipticParam, h, ne_of_gt hz]

private theorem limitDet (s : Fin 2) : (limitPlane s).det ≠ 0 := by
  by_cases h : s = 0
  · simp [limitPlane, h]
  · simpa [limitPlane, h] using ePlane_det Complex.I (by simp)

private noncomputable def limitBasis (swap : Bool) : Basis J ℂ H :=
  tensorBasis limitPlane (secondPlane swap) limitDet (secondDet swap)

private noncomputable def pureBasis (swap : Bool) (z : ℂ) (hz : 0 < z.im) : Basis J ℂ H :=
  tensorBasis (fun s => ePlane (ellipticParam z s)) (secondPlane swap)
    (pureDet hz) (secondDet swap)

private theorem limitBasis_apply (swap : Bool) (s i j : Fin 2) :
    limitBasis swap (s, i, j) =
      tens s (fun k => limitPlane s k i) (fun k => secondPlane swap s k j) :=
  tensorBasis_apply _ _ _ _ _ _ _

private theorem pureBasis_apply (swap : Bool) (z : ℂ) (hz : 0 < z.im) (s i j : Fin 2) :
    pureBasis swap z hz (s, i, j) =
      tens s (fun k => ePlane (ellipticParam z s) k i) (fun k => secondPlane swap s k j) :=
  tensorBasis_apply _ _ _ _ _ _ _

private theorem conjugate_entry (z : ℂ) (i j : Fin 2) :
    star (ePlane z i j) = ePlane z i j.rev := by
  fin_cases i <;> fin_cases j <;> simp [ePlane, plane]

private theorem pure_conjugate (swap : Bool) (z : ℂ) (hz : 0 < z.im) (j : J) :
    conjugateVector (pureBasis swap z hz j) = pureBasis swap z hz (partners j) ∧
      degree swap j + degree swap (partners j) = 4 := by
  rcases j with ⟨s, i, j⟩
  constructor
  · rw [partners, pureBasis_apply, pureBasis_apply]
    ext ⟨t, k, l⟩
    by_cases h : t = s
    · simp [conjugateVector, tens, h, secondPlane, conjugate_entry]
    · simp [conjugateVector, tens, h]
  · fin_cases i <;> fin_cases j <;> cases h : wide swap s <;> simp [degree, partners, h]

private theorem pure_orthogonal (swap : Bool) (z : ℂ) (hz : 0 < z.im) {i j : J}
    (h : j ≠ partners i) : pairing form (pureBasis swap z hz i) (pureBasis swap z hz j) = 0 := by
  rcases i with ⟨s, a, b⟩
  rcases j with ⟨t, c, d⟩
  rw [pureBasis_apply, pureBasis_apply, form_tens]
  by_cases hst : s = t
  · subst t
    have he : a = c ∨ b = d := by
      by_contra! hn
      apply h
      have hc : c = a.rev := by fin_cases a <;> fin_cases c <;> simp_all
      have hd : d = b.rev := by fin_cases b <;> fin_cases d <;> simp_all
      simp [partners, hc, hd]
    rcases he with (rfl | rfl) <;> simp [detPair, mul_comm]
  · simp [hst]

private theorem pure_positive (swap : Bool) (z : ℂ) (hz : 0 < z.im) (j : J) :
    0 < ((Complex.I ^ (2 * degree swap j - 4)) *
      pairing form (pureBasis swap z hz j) (pureBasis swap z hz (partners j))).re := by
  rcases j with ⟨s, a, b⟩
  rw [partners, pureBasis_apply, pureBasis_apply, form_tens, if_pos rfl]
  have him : 0 < (ellipticParam z s).im := by
    by_cases h : s = 0 <;> simp [ellipticParam, h, hz]
  fin_cases a <;> fin_cases b <;> cases h : wide swap s <;>
    norm_num [degree, h, detPair, ePlane, plane, secondPlane, slope,
      Complex.I_zpow_eq_zpow_mod, Complex.I_sq, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im] <;> linarith

private noncomputable def flag (swap : Bool) : Filtration :=
  fun k => Submodule.span ℂ (limitBasis swap '' {j | k ≤ degree swap j})

private noncomputable def pureFlag (swap : Bool) (z : ℂ) (hz : 0 < z.im) : Filtration :=
  fun k => Submodule.span ℂ (pureBasis swap z hz '' {j | k ≤ degree swap j})

private theorem pure_polarized (swap : Bool) (z : ℂ) (hz : 0 < z.im) :
    Polarized form (pureFlag swap z hz) :=
  ⟨pureBasis swap z hz, partners, degree swap, pure_conjugate swap z hz, fun _ => rfl,
    fun _ _ => pure_orthogonal swap z hz, pure_positive swap z hz⟩

private theorem N_limitBasis (swap : Bool) (s i j : Fin 2) :
    N (limitBasis swap (s, i, j)) =
      if s = 0 ∧ i = 0 then limitBasis swap (s, 1, j) else 0 := by
  rw [limitBasis_apply, limitBasis_apply, N_tens]
  ext ⟨t, a, b⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases a <;>
    simp [tens, limitPlane, Matrix.one_apply]

private noncomputable def shift (z : ℂ) : H →ₗ[ℂ] H := LinearMap.id + z • N

private theorem move_basis (swap : Bool) (z : ℂ) (hz : 0 < z.im) (s i j : Fin 2) :
    pureBasis swap z hz (s, i, j) =
      if s = 0 ∧ i = 1 then
        shift z (limitBasis swap (s, 0, j)) +
          (star z - z) • shift z (limitBasis swap (s, 1, j))
      else shift z (limitBasis swap (s, i, j)) := by
  simp only [shift, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, N_limitBasis]
  repeat rw [limitBasis_apply]
  rw [pureBasis_apply]
  ext ⟨t, a, b⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases a <;>
    simp [tens, limitPlane, ellipticParam, ePlane, plane, Matrix.one_apply, smul_eq_mul]; ring


private theorem degree_step (swap : Bool) (s j : Fin 2) :
    degree swap (s, 0, j) = degree swap (s, 1, j) + 1 := by
  simp [degree]
  omega

private theorem translate_flag (swap : Bool) (z : ℂ) (hz : 0 < z.im) :
    translated N z (flag swap) = pureFlag swap z hz := by
  funext k
  have memPure (p : J) (hp : k ≤ degree swap p) :
      pureBasis swap z hz p ∈ pureFlag swap z hz k :=
    Submodule.subset_span ⟨p, hp, rfl⟩
  have memShift (p : J) (hp : k ≤ degree swap p) :
      shift z (limitBasis swap p) ∈ translated N z (flag swap) k :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨p, hp, rfl⟩)
  apply le_antisymm
  · change (flag swap k).map (shift z) ≤ pureFlag swap z hz k
    rw [flag, Submodule.map_span, Set.image_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, i, j⟩, hp, rfl⟩
    by_cases h : s = 0 ∧ i = 1
    · rcases h with ⟨rfl, rfl⟩
      have hHigh : k ≤ degree swap (0, 0, j) :=
        hp.trans (by rw [degree_step]; omega)
      have hd : star z - z ≠ 0 := by
        intro h
        have hi := congrArg Complex.im h
        simp [Complex.sub_im] at hi
        linarith
      have hdiff : pureBasis swap z hz (0, 1, j) - pureBasis swap z hz (0, 0, j) =
          (star z - z) • shift z (limitBasis swap (0, 1, j)) := by
        rw [move_basis swap z hz 0 1 j, move_basis swap z hz 0 0 j]
        simp
      have hmem := (pureFlag swap z hz k).smul_mem (star z - z)⁻¹
        ((pureFlag swap z hz k).sub_mem (memPure (0, 1, j) hp) (memPure (0, 0, j) hHigh))
      rw [hdiff, smul_smul, inv_mul_cancel₀ hd, one_smul] at hmem
      exact hmem
    · have he := move_basis swap z hz s i j
      rw [if_neg h] at he
      change shift z (limitBasis swap (s, i, j)) ∈ pureFlag swap z hz k
      rw [← he]
      exact memPure (s, i, j) hp
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, i, j⟩, hp, rfl⟩
    rw [move_basis]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      have hHigh : k ≤ degree swap (0, 0, j) :=
        hp.trans (by rw [degree_step]; omega)
      exact (translated N z (flag swap) k).add_mem (memShift (0, 0, j) hHigh)
        ((translated N z (flag swap) k).smul_mem _ (memShift (0, 1, j) hp))
    · exact memShift (s, i, j) hp

private theorem flag_orbit (swap : Bool) : IsOrbit form N (flag swap) := by
  refine ⟨?_, ?_, 0, ?_⟩
  · intro k l hkl
    exact Submodule.span_mono (Set.image_mono (fun _ hx => hkl.trans hx))
  · intro k
    rw [flag, Submodule.map_span, Set.image_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, i, j⟩, hj, rfl⟩
    change N (limitBasis _ (s, i, j)) ∈ _
    rw [N_limitBasis]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      change k ≤ degree swap (0, 0, j) at hj
      have hlow : k - 1 ≤ degree swap (0, 1, j) := by
        rw [degree_step] at hj
        omega
      exact Submodule.subset_span ⟨(0, 1, j), hlow, rfl⟩
    · exact Submodule.zero_mem _
  · intro z hz
    rw [translate_flag swap z hz]
    exact pure_polarized swap z hz

private def exchange : J ≃ J :=
  Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _)

private theorem degree_exchange (i : J) : degree true (exchange i) = degree false i := by
  rcases i with ⟨s, i, j⟩
  fin_cases s <;> simp [exchange, degree, wide]

private theorem same_flag_rank (k : ℤ) :
    Module.finrank ℂ (flag false k) = Module.finrank ℂ (flag true k) := by
  let e := (limitBasis false).equiv (limitBasis true) exchange
  have he (i : J) : e (limitBasis false i) = limitBasis true (exchange i) :=
    Basis.equiv_apply _ _ _ _
  have hmap : (flag false k).map e.toLinearMap = flag true k := by
    rw [flag, flag, Submodule.map_span, Set.image_image]
    congr 1
    ext x
    change (∃ i : J, k ≤ degree false i ∧ e (limitBasis false i) = x) ↔
      (∃ j : J, k ≤ degree true j ∧ limitBasis true j = x)
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨exchange i, by rwa [degree_exchange], (he i).symm⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨exchange.symm j, ?_, by rw [he, Equiv.apply_symm_apply]⟩
      rw [← degree_exchange, Equiv.apply_symm_apply]
      exact hj
  rw [← hmap]
  exact (e.finrank_map_eq _).symm

private theorem conjugate_limit_top :
    conjugateVector (limitBasis false (0, 0, 0)) = limitBasis false (0, 0, 1) := by
  rw [limitBasis_apply, limitBasis_apply]
  ext ⟨s, a, b⟩
  fin_cases s <;> fin_cases a <;> fin_cases b <;>
    simp [conjugateVector, tens, limitPlane, Matrix.one_apply, secondPlane, ePlane, plane, slope, wide]

private theorem first_hodge_pos : 0 < h41 N (flag false) := by
  let v := limitBasis false (0, 0, 0)
  have hf : v ∈ flag false 4 :=
    Submodule.subset_span ⟨(0, 0, 0), by decide, rfl⟩
  have hc : v ∈ conjugateSubspace (flag false 1) := by
    change conjugateVector (limitBasis false (0, 0, 0)) ∈ flag false 1
    rw [conjugate_limit_top]
    exact Submodule.subset_span ⟨(0, 0, 1), by decide, rfl⟩
  have hn : N v ≠ 0 := by
    change N (limitBasis false (0, 0, 0)) ≠ 0
    rw [N_limitBasis]
    simpa using (limitBasis false).ne_zero (0, 1, 0)
  have hm : N v ∈ (flag false 4).map N ⊓ (conjugateSubspace (flag false 1)).map N :=
    ⟨Submodule.mem_map_of_mem hf, Submodule.mem_map_of_mem hc⟩
  apply Nat.pos_of_ne_zero
  intro h
  unfold h41 at h
  rw [Submodule.finrank_eq_zero] at h
  rw [h] at hm
  exact hn (by simpa using hm)

private theorem second_hodge_zero : h41 N (flag true) = 0 := by
  have h : (flag true 4).map N = ⊥ := by
    apply le_bot_iff.mp
    rw [flag, Submodule.map_span, Set.image_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, i, j⟩, hj, rfl⟩
    change N (limitBasis _ (s, i, j)) ∈ _
    rw [N_limitBasis]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      fin_cases j <;> simp [degree, wide] at hj
    · exact Submodule.zero_mem _
  simp [h41, h]

end OMA.S_mo_419898

theorem OMA.solution : type_of% @OMA.S_mo_419898.main := by
  open OMA.S_mo_419898 in
  exact ⟨form, kick, flag false, flag true, form_transpose, form_nondegenerate, N_square,
    N_skew, same_flag_rank, flag_orbit false, flag_orbit true,
    fun h => (ne_of_gt first_hodge_pos) (h.trans second_hodge_zero)⟩
