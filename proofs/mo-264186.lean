import OMAStatements.S_mo_264186

namespace OMA.S_mo_264186

open Finset Filter
open scoped Topology

variable {n : ℕ} {A : Cartan n} {hdiag : ∀ i, A i i = 2}

private def simple (i : Fin n) : weylGroup A hdiag :=
  ⟨reflection A hdiag i, Subgroup.subset_closure ⟨i, rfl⟩⟩

private lemma reflection_apply (i : Fin n) (x : RootLattice n) :
    reflection A hdiag i x = x - pairing A i x • Pi.single i 1 := rfl

private lemma pairing_apply (i : Fin n) (x : RootLattice n) :
    pairing A i x = ∑ j, A i j * x j := by
  simp [pairing]

private lemma positive_coordinate_across
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    {u v : Fin n} (huv : (diagram A).Adj u v) {x : RootLattice n}
    (hx : ∀ i, 0 ≤ x i) (hu : 0 < x u) (hv : x v = 0) :
    0 < reflection A hdiag v x v := by
  have hadj : u ≠ v ∧ A u v ≠ 0 ∧ A v u ≠ 0 := huv
  have hneg : A v u < 0 := lt_of_le_of_ne (hoff v u hadj.1.symm) hadj.2.2
  have hterm : A v u * x u < 0 := mul_neg_of_neg_of_pos hneg hu
  have hsum : ∑ j ∈ univ.erase u, A v j * x j ≤ 0 := by
    apply sum_nonpos
    intro j hj
    by_cases heq : v = j
    · simp [← heq, hv]
    · exact mul_nonpos_of_nonpos_of_nonneg (hoff v j heq) (hx j)
  have hp : pairing A v x < 0 := by
    rw [pairing_apply, ← sum_erase_add _ _ (mem_univ u)]
    linarith
  rw [reflection_apply]
  simpa [hv] using neg_pos.mpr hp

private lemma orbit_has_coordinate
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hconn : (diagram A).Connected)
    {x : RootLattice n} (hx : x ∈ positiveImaginary A hdiag) (i : Fin n) :
    ∃ w : weylGroup A hdiag, 0 < w.val x i := by
  have hnonzero : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx.1 (funext h)
  obtain ⟨j, hj⟩ := hnonzero
  let Q (k : Fin n) : Prop := ∃ w : weylGroup A hdiag, 0 < w.val x k
  have hQ : Q j := ⟨1, lt_of_le_of_ne (hx.2.1 1 j) (Ne.symm hj)⟩
  have hstep (u v : Fin n) (huv : (diagram A).Adj u v) : Q u → Q v := by
    rintro ⟨w, hw⟩
    rcases eq_or_lt_of_le (hx.2.1 w v) with he | hp
    · exact ⟨simple v * w, positive_coordinate_across (hdiag := hdiag) hoff huv (hx.2.1 w) hw he.symm⟩
    · exact ⟨w, hp⟩
  obtain ⟨walk⟩ := hconn.preconnected j i
  have hwalk {u v : Fin n} (p : (diagram A).Walk u v) : Q u → Q v := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hq ↦ ih (hstep _ _ h hq)
  exact hwalk walk hQ

-- A finite spanning family of the orbit provides a fixed positive perturbation.
private lemma full_support_perturbation
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hconn : (diagram A).Connected)
    {x : RootLattice n} (hx : x ∈ positiveImaginary A hdiag) :
    ∃ z : RootLattice n, ∀ w : weylGroup A hdiag, ∀ i, 0 < w.val z i := by
  classical
  let orb := Set.range (fun w : weylGroup A hdiag ↦ w.val x)
  have hfg : (Submodule.span ℤ orb).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset orb).mp hfg
  refine ⟨∑ v ∈ s, v, fun w i ↦ ?_⟩
  have hnonneg (v : RootLattice n) (hv : v ∈ s) : 0 ≤ w.val v i := by
    obtain ⟨w', rfl⟩ := hs hv
    exact hx.2.1 (w * w') i
  rw [map_sum, Finset.sum_apply]
  by_contra! h
  have hz : ∑ v ∈ s, w.val v i = 0 := le_antisymm h (sum_nonneg hnonneg)
  let f : RootLattice n →ₗ[ℤ] ℤ := (LinearMap.proj i).comp w.val.toLinearMap
  have hker : Submodule.span ℤ orb ≤ LinearMap.ker f := by
    rw [hspan, Submodule.span_le]
    intro v hv
    exact LinearMap.mem_ker.mpr ((sum_eq_zero_iff_of_nonneg hnonneg).mp hz v hv)
  obtain ⟨u, hu⟩ := orbit_has_coordinate hoff hconn hx i
  have hm : (w⁻¹ * u).val x ∈ Submodule.span ℤ orb := Submodule.subset_span ⟨w⁻¹ * u, rfl⟩
  have he := LinearMap.mem_ker.mp (hker hm)
  change (w * (w⁻¹ * u)).val x i = 0 at he
  rw [← mul_assoc, mul_inv_cancel, one_mul] at he
  exact hu.ne' he

private def height (x : RootLattice n) : ℕ := (∑ i, x i).toNat

private lemma height_reflection_sum (i : Fin n) (x : RootLattice n) :
    (∑ j, reflection A hdiag i x j) = (∑ j, x j) - pairing A i x := by
  rw [reflection_apply]
  simp [Finset.sum_sub_distrib, Pi.single_apply, mul_ite]

-- Minimizing height forces all simple-coroot pairings to be nonpositive.
private lemma imaginary_of_full_orbit (hconn : (diagram A).Connected)
    {x : RootLattice n} (hx : ∀ w : weylGroup A hdiag, ∀ i, 0 < w.val x i) :
    x ∈ positiveImaginary A hdiag := by
  classical
  let P (k : ℕ) := ∃ w : weylGroup A hdiag, height (w.val x) = k
  have hP : ∃ k, P k := ⟨_, 1, rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec hP
  have hmin (u : weylGroup A hdiag) : height (w.val x) ≤ height (u.val x) := by
    rw [hw]
    exact Nat.find_min' hP ⟨u, rfl⟩
  refine ⟨?_, fun u i ↦ (hx u i).le, w, ?_, fun i ↦ ?_⟩
  · obtain ⟨i⟩ := hconn.nonempty
    intro he
    have hi := hx 1 i
    rw [he, map_zero] at hi
    exact lt_irrefl _ hi
  · have hfull : {i | w.val x i ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall (fun i ↦ (hx w i).ne')
    rw [hfull]
    exact (SimpleGraph.induceUnivIso _).connected_iff.mpr hconn
  · have h := hmin (simple i * w)
    change (∑ j, w.val x j).toNat ≤ (∑ j, reflection A hdiag i (w.val x) j).toNat at h
    rw [height_reflection_sum] at h
    have hs : 0 ≤ ∑ j, w.val x j := sum_nonneg (fun j _ ↦ (hx w j).le)
    have hs' : 0 ≤ (∑ j, w.val x j) - pairing A i (w.val x) := by
      rw [← height_reflection_sum (hdiag := hdiag)]
      exact sum_nonneg (fun j _ ↦ (hx (simple i * w) j).le)
    omega

private lemma convexHull_subset_closure
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hconn : (diagram A).Connected)
    (hne : (positiveImaginary A hdiag).Nonempty) :
    convexHull ℝ (insert 0 (realCoordinates '' positiveImaginary A hdiag)) ⊆
      closure (rays A hdiag) := by
  classical
  obtain ⟨root, hroot⟩ := hne
  obtain ⟨z₀, hz₀⟩ := full_support_perturbation hoff hconn hroot
  intro y hy
  obtain ⟨ι, _, c, v, hc, _, hv, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hy
  have hp (i : ι) :
      ∃ x : RootLattice n, (x = 0 ∨ x ∈ positiveImaginary A hdiag) ∧ realCoordinates x = v i := by
    rcases Set.mem_insert_iff.mp (hv i) with h | h
    · exact ⟨0, Or.inl rfl, by rw [h]; funext j; simp [realCoordinates]⟩
    · obtain ⟨x, hx, h⟩ := h
      exact ⟨x, Or.inr hx, h⟩
  choose x hx using hp
  let z (k : ℕ) : RootLattice n := (∑ i, ⌊c i * (k : ℝ)⌋₊ • x i) + z₀
  have hz (k : ℕ) : z k ∈ positiveImaginary A hdiag := by
    apply imaginary_of_full_orbit hconn
    intro w j
    simp only [z, map_add, map_sum, map_nsmul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    apply add_pos_of_nonneg_of_pos _ (hz₀ w j)
    apply sum_nonneg
    intro i hi
    apply nsmul_nonneg
    rcases (hx i).1 with h | h
    · simp [h]
    · exact h.2.1 w j
  let approx (k : ℕ) : Fin n → ℝ := (k : ℝ)⁻¹ • realCoordinates (z k)
  have hmem (k : ℕ) : approx k ∈ rays A hdiag :=
    ⟨z k, hz k, (k : ℝ)⁻¹, by positivity, rfl⟩
  have ht : Tendsto approx atTop (𝓝 y) := by
    rw [← hcomb]
    apply tendsto_pi_nhds.mpr
    intro j
    have ht₀ : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * (z₀ j : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop)).mul_const
          (z₀ j : ℝ)
    have ht₁ (i : ι) :
        Tendsto (fun k : ℕ ↦ ((⌊c i * (k : ℝ)⌋₊ : ℝ) / (k : ℝ)) * (x i j : ℝ)) atTop
          (𝓝 (c i * (x i j : ℝ))) :=
      ((tendsto_nat_floor_mul_div_atTop (hc i)).comp tendsto_natCast_atTop_atTop).mul_const _
    have hs := (tendsto_finsetSum univ fun i _ ↦ ht₁ i).add ht₀
    convert hs using 1
    · funext k
      simp only [approx, realCoordinates, z, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
        Finset.sum_apply, Int.cast_add, Int.cast_sum, nsmul_eq_mul, Pi.mul_apply,
        Int.cast_mul, Pi.natCast_apply, Int.cast_natCast]
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      ring
    · simp only [add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [← (hx i).2]
      rfl
  exact isClosed_closure.mem_of_tendsto ht (.of_forall fun k ↦ subset_closure (hmem k))

private theorem prove_density : type_of% @OMA.S_mo_264186.main := by
  intro n A hdiag hoff _ hconn
  refine ⟨convexHull_subset_closure hoff hconn, fun h ↦ ?_⟩
  by_contra! hn
  have he : rays A hdiag = ∅ := by
    ext y
    constructor
    · rintro ⟨x, hx, _⟩
      simp [hn] at hx
    · simp
  have hzero : (0 : Fin n → ℝ) ∈
      convexHull ℝ (insert 0 (realCoordinates '' positiveImaginary A hdiag)) :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  simpa [he] using h hzero

end OMA.S_mo_264186

theorem OMA.solution : type_of% @OMA.S_mo_264186.main :=
  OMA.S_mo_264186.prove_density
