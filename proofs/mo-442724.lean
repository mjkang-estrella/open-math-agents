import OMAStatements.S_mo_442724
import Mathlib

open Set
open scoped ContDiff Topology

namespace OMA.S_mo_442724

private noncomputable def polynomial (z : ℂ) : ℝ :=
  (z.re ^ 2 - 1) ^ 2 + (30 - 6 * z.re ^ 2) * z.im ^ 2 + z.im ^ 4

private noncomputable def potential (z : ℂ) : ℝ := (polynomial z + 1) / 3

private noncomputable def xPartial (z : ℂ) : ℝ :=
  4 * z.re * (z.re ^ 2 - 1 - 3 * z.im ^ 2) / 3

private noncomputable def yPartial (z : ℂ) : ℝ :=
  2 * z.im * (30 - 6 * z.re ^ 2 + 2 * z.im ^ 2) / 3

private lemma potential_smooth : ContDiff ℝ ∞ potential := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold potential polynomial
  fun_prop

private lemma potential_fderiv (z : ℂ) :
    fderiv ℝ potential z = xPartial z • Complex.reCLM + yPartial z • Complex.imCLM := by
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h := ((((hre.pow 2).sub_const 1).pow 2).add
    (((hre.pow 2).const_mul 6).const_sub 30 |>.mul (him.pow 2))).add (him.pow 4)
  have heq : potential = fun w : ℂ => (1 / 3 : ℝ) *
      ((w.re ^ 2 - 1) ^ 2 + (30 - 6 * w.re ^ 2) * w.im ^ 2 + w.im ^ 4 + 1) := by
    funext w
    unfold potential polynomial
    ring
  have hn := (h.add_const 1).const_mul (1 / 3 : ℝ)
  rw [heq]
  erw [hn.fderiv]
  ext v
  simp [xPartial, yPartial]
  ring

private lemma fderiv_xPartial (z : ℂ) :
    fderiv ℝ xPartial z 1 = (12 * z.re ^ 2 - 4 - 12 * z.im ^ 2) / 3 := by
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h := ((hre.const_mul 4).mul
    (((hre.pow 2).sub_const 1).sub ((him.pow 2).const_mul 3))).const_mul (1 / 3 : ℝ)
  have heq : xPartial = fun w : ℂ =>
      (1 / 3 : ℝ) * (4 * w.re * (w.re ^ 2 - 1 - 3 * w.im ^ 2)) := by
    funext w
    unfold xPartial
    ring
  rw [heq]
  erw [h.fderiv]
  simp
  ring

private lemma fderiv_yPartial (z : ℂ) :
    fderiv ℝ yPartial z Complex.I = (60 - 12 * z.re ^ 2 + 12 * z.im ^ 2) / 3 := by
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hcoeff := (((hre.pow 2).const_mul 6).const_sub 30).add ((him.pow 2).const_mul 2)
  have h := ((him.const_mul 2).mul hcoeff).const_mul (1 / 3 : ℝ)
  have heq : yPartial = fun w : ℂ =>
      (1 / 3 : ℝ) * (2 * w.im * (30 - 6 * w.re ^ 2 + 2 * w.im ^ 2)) := by
    funext w
    unfold yPartial
    ring
  rw [heq]
  erw [h.fderiv]
  simp
  ring

private lemma potential_second_direction (z v : ℂ) :
    iteratedFDeriv ℝ 2 potential z ![v, v] =
      fderiv ℝ (fun w => fderiv ℝ potential w v) z v := by
  have h := (potential_smooth.differentiable_iteratedFDeriv
    (m := 1) (by simp)).differentiableAt (x := z)
  rw [h.iteratedFDeriv_succ_apply_left']
  simp

private lemma potential_laplacian (z : ℂ) :
    Laplacian.laplacian potential z = 56 / 3 := by
  have hx : (fun w => fderiv ℝ potential w 1) = xPartial := by
    funext w
    simp [potential_fderiv]
  have hy : (fun w => fderiv ℝ potential w Complex.I) = yPartial := by
    funext w
    simp [potential_fderiv]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 potential z ![1, 1] +
    iteratedFDeriv ℝ 2 potential z ![Complex.I, Complex.I] = _
  rw [potential_second_direction, potential_second_direction, hx, hy,
    fderiv_xPartial, fderiv_yPartial]
  ring

private def closedBox : Set ℂ := {z | |z.re| ≤ 2} ∩ {z | |z.im| ≤ 1}

private def openBox : Set ℂ := {z | |z.re| < 2} ∩ {z | |z.im| < 1}

private def domain : Set ℂ := closedBox ∩ {z | potential z ≤ 1}

private def strictSublevel : Set ℂ := openBox ∩ {z | potential z < 1}

private lemma openBox_isOpen : IsOpen openBox :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

private lemma closedBox_isClosed : IsClosed closedBox :=
  (isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)

private lemma domain_isClosed : IsClosed domain :=
  closedBox_isClosed.inter (isClosed_le potential_smooth.continuous continuous_const)

private lemma domain_isCompact : IsCompact domain := by
  refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset domain_isClosed ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx : |z.re| ≤ 2 := hz.1.1
  have hy : |z.im| ≤ 1 := hz.1.2
  have hn := Complex.norm_le_abs_re_add_abs_im z
  linarith

private lemma nonneg_coefficient {z : ℂ} (hx : |z.re| ≤ 2) :
    6 ≤ 30 - 6 * z.re ^ 2 := by
  have hs : z.re ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hx)
  linarith

private lemma polynomial_nonneg {z : ℂ} (hx : |z.re| ≤ 2) : 0 ≤ polynomial z := by
  unfold polynomial
  have hc : 0 ≤ 30 - 6 * z.re ^ 2 := by linarith [nonneg_coefficient hx]
  exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hc (sq_nonneg _))) (by positivity)

private lemma domain_subset_openBox : domain ⊆ openBox := by
  intro z hz
  obtain ⟨⟨hx, hy⟩, hz⟩ := hz
  change potential z ≤ 1 at hz
  have hpoly : polynomial z ≤ 2 := by
    unfold potential at hz
    linarith
  change |z.re| ≤ 2 at hx
  change |z.im| ≤ 1 at hy
  have hc := nonneg_coefficient hx
  have hmul : 0 ≤ (30 - 6 * z.re ^ 2) * z.im ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  change |z.re| < 2 ∧ |z.im| < 1
  refine ⟨lt_of_le_of_ne hx ?_, lt_of_le_of_ne hy ?_⟩
  · intro heq
    have hsq : z.re ^ 2 = (2 : ℝ) ^ 2 :=
      calc
        z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
        _ = (2 : ℝ) ^ 2 := by rw [heq]
    unfold polynomial at hpoly
    rw [hsq] at hpoly
    nlinarith [sq_nonneg (z.im ^ 2)]
  · intro heq
    have hsq : z.im ^ 2 = 1 := by
      calc
        z.im ^ 2 = |z.im| ^ 2 := (sq_abs z.im).symm
        _ = 1 := by rw [heq, one_pow]
    have hfour : z.im ^ 4 = 1 := by
      calc
        z.im ^ 4 = (z.im ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hsq, one_pow]
    unfold polynomial at hpoly
    rw [hsq, hfour, mul_one] at hpoly
    linarith [sq_nonneg (z.re ^ 2 - 1)]

private lemma domain_eq : domain = openBox ∩ {z | potential z ≤ 1} := by
  ext z
  constructor
  · exact fun hz => ⟨domain_subset_openBox hz, hz.2⟩
  · rintro ⟨hz, hu⟩
    change |z.re| < 2 ∧ |z.im| < 1 at hz
    exact ⟨⟨le_of_lt hz.1, le_of_lt hz.2⟩, hu⟩

private lemma potential_bounds {z : ℂ} (hz : z ∈ domain) :
    0 < potential z ∧ potential z ≤ 1 := by
  have h := polynomial_nonneg hz.1.1
  exact ⟨by unfold potential; linarith, hz.2⟩

private lemma potential_critical_iff {z : ℂ} (hx : |z.re| ≤ 2) :
    fderiv ℝ potential z = 0 ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  rw [potential_fderiv]
  constructor
  · intro hd
    have dy : yPartial z = 0 := by
      simpa using DFunLike.congr_fun hd Complex.I
    have dx : xPartial z = 0 := by
      simpa using DFunLike.congr_fun hd (1 : ℂ)
    have hc : 0 < 30 - 6 * z.re ^ 2 + 2 * z.im ^ 2 := by
      linarith [nonneg_coefficient hx, sq_nonneg z.im]
    have hy : z.im = 0 := by
      unfold yPartial at dy
      rcases div_eq_zero_iff.mp dy with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
        · exact (hc.ne' h).elim
      · norm_num at h
    have hfactor : z.re * ((z.re - 1) * (z.re + 1)) = 0 := by
      unfold xPartial at dx
      rw [hy] at dx
      nlinarith
    have hx' : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by
      rcases mul_eq_zero.mp hfactor with h | h
      · exact Or.inr (Or.inl h)
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
    rcases hx' with h | h | h
    · exact Or.inl (by apply Complex.ext <;> simp [h, hy])
    · exact Or.inr (Or.inl (by apply Complex.ext <;> simp [h, hy]))
    · exact Or.inr (Or.inr (by apply Complex.ext <;> simp [h, hy]))
  · rintro (rfl | rfl | rfl) <;> norm_num [xPartial, yPartial]

private lemma level_regular {z : ℂ} (hz : z ∈ openBox) (hu : potential z = 1) :
    fderiv ℝ potential z ≠ 0 := by
  intro hd
  rcases (potential_critical_iff hz.1.le).mp hd with rfl | rfl | rfl <;>
    norm_num [potential, polynomial] at hu

private lemma strictSublevel_isOpen : IsOpen strictSublevel :=
  openBox_isOpen.inter (isOpen_lt potential_smooth.continuous continuous_const)

private lemma strictSublevel_subset_domain : strictSublevel ⊆ domain := by
  rw [domain_eq]
  rintro z ⟨hz, hu⟩
  exact ⟨hz, le_of_lt (show potential z < 1 from hu)⟩

private lemma interior_domain : interior domain = strictSublevel := by
  refine Subset.antisymm ?_
    (interior_maximal strictSublevel_subset_domain strictSublevel_isOpen)
  intro z hz
  have hzd : z ∈ domain := interior_subset hz
  have hzV := domain_subset_openBox hzd
  refine ⟨hzV, ?_⟩
  change potential z < 1
  refine lt_of_le_of_ne hzd.2 ?_
  intro hu
  have hmax : IsLocalMax potential z := by
    show ∀ᶠ w in 𝓝 z, potential w ≤ potential z
    filter_upwards [isOpen_interior.mem_nhds hz] with w hw
    rw [hu]
    exact (interior_subset hw : w ∈ domain).2
  exact level_regular hzV hu hmax.fderiv_eq_zero

private lemma closure_interior_domain : closure (interior domain) = domain := by
  refine Subset.antisymm (closure_minimal interior_subset domain_isClosed) ?_
  intro z hz
  by_contra hn
  have hzV := domain_subset_openBox hz
  have hu : potential z = 1 := by
    refine le_antisymm hz.2 (le_of_not_gt ?_)
    intro hlt
    apply hn
    apply subset_closure
    rw [interior_domain]
    exact ⟨hzV, hlt⟩
  have hmin : IsLocalMin potential z := by
    show ∀ᶠ w in 𝓝 z, potential z ≤ potential w
    have hcompl : (closure (interior domain))ᶜ ∈ 𝓝 z :=
      isClosed_closure.isOpen_compl.mem_nhds hn
    filter_upwards [openBox_isOpen.mem_nhds hzV, hcompl] with w hwV hw
    rw [hu]
    apply le_of_not_gt
    intro hlt
    apply hw
    apply subset_closure
    rw [interior_domain]
    exact ⟨hwV, hlt⟩
  exact level_regular hzV hu hmin.fderiv_eq_zero

private lemma frontier_domain : frontier domain = openBox ∩ {z | potential z = 1} := by
  rw [frontier, domain_isClosed.closure_eq, interior_domain, domain_eq]
  ext z
  constructor
  · rintro ⟨⟨hzV, hle⟩, hn⟩
    exact ⟨hzV, le_antisymm hle (le_of_not_gt fun hlt => hn ⟨hzV, hlt⟩)⟩
  · rintro ⟨hzV, hu⟩
    exact ⟨⟨hzV, le_of_eq hu⟩, fun h => (ne_of_lt (show potential z < 1 from h.2)) hu⟩

private lemma abs_scale_le (t : Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |(t : ℝ) * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg t.2.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 (abs_nonneg x)

private lemma square_gap_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : (b - 1) ^ 2 < 2) :
    (a - 1) ^ 2 < 2 := by
  by_cases h : a ≤ 1
  · have habs : |a - 1| ≤ |(1 : ℝ)| := by
      rw [abs_of_nonpos (sub_nonpos.mpr h), abs_one]
      linarith
    have hs := sq_le_sq.mpr habs
    linarith
  · have hnonneg : 0 ≤ a - 1 := sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))
    have hle : a - 1 ≤ b - 1 := sub_le_sub_right hab 1
    refine lt_of_le_of_lt (sq_le_sq.mpr ?_) hb
    rw [abs_of_nonneg hnonneg, abs_of_nonneg (hnonneg.trans hle)]
    exact hle

private lemma strictSublevel_pathConnected : IsPathConnected strictSublevel := by
  refine ⟨0, ?_, ?_⟩
  · change (|(0 : ℂ).re| < 2 ∧ |(0 : ℂ).im| < 1) ∧ potential 0 < 1
    norm_num [potential, polynomial]
  · intro z hz
    obtain ⟨hzV, hu⟩ := hz
    change |z.re| < 2 ∧ |z.im| < 1 at hzV
    have hpoly : polynomial z < 2 := by
      change (polynomial z + 1) / 3 < 1 at hu
      linarith
    have hcoef : 0 ≤ 30 - 6 * z.re ^ 2 := by
      linarith [nonneg_coefficient hzV.1.le]
    have haxis : (z.re ^ 2 - 1) ^ 2 < 2 := by
      unfold polynomial at hpoly
      linarith [mul_nonneg hcoef (sq_nonneg z.im), show 0 ≤ z.im ^ 4 by positivity]
    let horizontal : Path 0 (z.re : ℂ) :=
      { toFun := fun t => ((t.val * z.re : ℝ) : ℂ)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    let vertical : Path (z.re : ℂ) z :=
      { toFun := fun t => (z.re : ℂ) + (↑(t.val * z.im) : ℂ) * Complex.I
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hh : JoinedIn strictSublevel 0 (z.re : ℂ) := by
      refine ⟨horizontal, fun t => ?_⟩
      let w : ℂ := (↑(t.val * z.re) : ℂ)
      change (|w.re| < 2 ∧ |w.im| < 1) ∧ potential w < 1
      have hsq := square_gap_lt (sq_nonneg (t.val * z.re))
        (sq_le_sq.mpr (abs_scale_le t z.re)) haxis
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [w] using (abs_scale_le t z.re).trans_lt hzV.1
      · norm_num [w]
      · norm_num [w, potential, polynomial]
        linarith
    have hv : JoinedIn strictSublevel (z.re : ℂ) z := by
      refine ⟨vertical, fun t => ?_⟩
      let w : ℂ := (z.re : ℂ) + (↑(t.val * z.im) : ℂ) * Complex.I
      have hre : w.re = z.re := by simp [w, Complex.mul_re]
      have him : w.im = t.val * z.im := by simp [w, Complex.mul_im]
      have hsq : w.im ^ 2 ≤ z.im ^ 2 := by
        rw [him, sq_le_sq]
        exact abs_scale_le t z.im
      have hfour : w.im ^ 4 ≤ z.im ^ 4 := by
        calc
          w.im ^ 4 = (w.im ^ 2) ^ 2 := by ring
          _ ≤ (z.im ^ 2) ^ 2 := (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mpr hsq
          _ = z.im ^ 4 := by ring
      change (|w.re| < 2 ∧ |w.im| < 1) ∧ potential w < 1
      refine ⟨⟨by simpa only [hre] using hzV.1, ?_⟩, ?_⟩
      · rw [him]
        exact (abs_scale_le t z.im).trans_lt hzV.2
      · unfold potential polynomial
        rw [hre]
        unfold polynomial at hpoly
        linarith [mul_le_mul_of_nonneg_left hsq hcoef]
    exact hh.trans hv

private lemma one_mem_domain : (1 : ℂ) ∈ domain := by
  change (|(1 : ℂ).re| ≤ 2 ∧ |(1 : ℂ).im| ≤ 1) ∧ potential 1 ≤ 1
  norm_num [potential, polynomial]

private lemma zero_mem_domain : (0 : ℂ) ∈ domain := by
  change (|(0 : ℂ).re| ≤ 2 ∧ |(0 : ℂ).im| ≤ 1) ∧ potential 0 ≤ 1
  norm_num [potential, polynomial]

private lemma one_critical : fderiv ℝ potential (1 : ℂ) = 0 := by
  exact (potential_critical_iff (by norm_num)).mpr (Or.inr (Or.inr rfl))

private lemma zero_critical : fderiv ℝ potential (0 : ℂ) = 0 := by
  exact (potential_critical_iff (by norm_num)).mpr (Or.inr (Or.inl rfl))

private lemma one_isLeast : IsLeast (potential '' domain) (potential 1) := by
  refine ⟨mem_image_of_mem _ one_mem_domain, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hn := polynomial_nonneg hz.1.1
  have h1 : potential 1 = 1 / 3 := by norm_num [potential, polynomial]
  rw [h1]
  unfold potential
  linarith

private lemma criticalSet_disconnected :
    ¬ IsConnected {z ∈ domain | fderiv ℝ potential z = 0} := by
  intro hconn
  have hconvex := (hconn.image Complex.re Complex.continuous_re.continuousOn).isPreconnected.convex
  have h0 : (0 : ℝ) ∈ Complex.re '' {z ∈ domain | fderiv ℝ potential z = 0} := by
    exact ⟨0, ⟨zero_mem_domain, zero_critical⟩, Complex.zero_re⟩
  have h1 : (1 : ℝ) ∈ Complex.re '' {z ∈ domain | fderiv ℝ potential z = 0} := by
    exact ⟨1, ⟨one_mem_domain, one_critical⟩, Complex.one_re⟩
  have hhalf : (1 / 2 : ℝ) ∈ Complex.re '' {z ∈ domain | fderiv ℝ potential z = 0} := by
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using
      hconvex h0 h1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, ⟨hz, hd⟩, hre⟩ := hhalf
  rcases (potential_critical_iff hz.1.1).mp hd with rfl | rfl | rfl <;> norm_num at hre

private theorem main_proof :
    ∃ (M V : Set ℂ) (u : ℂ → ℝ) (A : ℝ),
      IsCompact M ∧ IsConnected (interior M) ∧ closure (interior M) = M ∧
      IsOpen V ∧ M = V ∩ {z | u z ≤ 1} ∧
      frontier M = V ∩ {z | u z = 1} ∧
      (∀ z ∈ frontier M, fderiv ℝ u z ≠ 0) ∧
      ContDiff ℝ ∞ u ∧ 0 < A ∧
      (∀ z ∈ M, 0 < u z ∧ u z ≤ 1) ∧
      (∀ z ∈ M, Laplacian.laplacian u z = A) ∧
      (∃ p ∈ M, ∃ q ∈ M, fderiv ℝ u p = 0 ∧ fderiv ℝ u q = 0 ∧
        IsLeast (u '' M) (u p) ∧ u p < u q) ∧
      ¬ IsConnected {z ∈ M | fderiv ℝ u z = 0} := by
  refine ⟨domain, openBox, potential, 56 / 3, domain_isCompact, ?_,
    closure_interior_domain, openBox_isOpen, domain_eq, frontier_domain, ?_,
    potential_smooth, by norm_num, fun _ hz => potential_bounds hz,
    fun z _ => potential_laplacian z, ?_, criticalSet_disconnected⟩
  · rw [interior_domain]
    exact strictSublevel_pathConnected.isConnected
  · intro z hz
    rw [frontier_domain] at hz
    exact level_regular hz.1 hz.2
  · exact ⟨1, one_mem_domain, 0, zero_mem_domain, one_critical, zero_critical,
      one_isLeast, by norm_num [potential, polynomial]⟩

end OMA.S_mo_442724

theorem OMA.solution : type_of% @OMA.S_mo_442724.main :=
  OMA.S_mo_442724.main_proof
