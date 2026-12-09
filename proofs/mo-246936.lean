import OMAStatements.S_mo_246936
import Mathlib

-- Problem: Generalizing the fundamental theorem of projective geometry
-- Statement: statements/mo-246936.lean (declaration OMA.S_mo_246936.main)
-- Credit: @mjkang-estrella
--
-- Part 1 (n /= 1): barycentric ratios on a simplex whose vertices are preimages of an affine basis of D,
-- a Cauchy equation forcing the ratio function to be the identity, then extension to all of D along
-- two secants and a sign argument. Part 2 (n = 1): the cube map on the open unit ball of R^1.

open Set Finset Module

namespace OMA.S_mo_246936

section Seg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma endpoint_of_mem {x y u v : E} (hx : x ∈ segment ℝ u v) (hu : u ∈ segment ℝ x y)
    (hv : v ∈ segment ℝ x y) : x = u ∨ x = v := by
  rw [segment_eq_image'] at hu hv hx
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hu
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hv
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := hx
  beta_reduce at hr
  have key : (s + r * (t - s)) • (y - x) = 0 := by
    have hr' : x + s • (y - x) + r • (x + t • (y - x) - (x + s • (y - x))) - x = 0 := by
      rw [hr]; exact sub_self x
    rw [← hr']; module
  rcases smul_eq_zero.mp key with h | h
  · have h1 : 0 ≤ s * (1 - r) := mul_nonneg hs0 (by linarith)
    have h2 : 0 ≤ r * t := mul_nonneg hr0 ht0
    have h3 : s * (1 - r) = 0 := by nlinarith
    have h4 : r * t = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h5 | h5
    · left; simp [h5]
    · right
      have hr1' : r = 1 := by linarith
      subst hr1'
      simp at h4
      simp [h4]
  · left
    rw [sub_eq_zero] at h
    simp [h]

lemma image_segment_subset {D : Set E} {f : E → E} (hinj : InjOn f D) (hD : Convex ℝ D)
    (hseg : ∀ x ∈ D, ∀ y ∈ D, ∃ a b : E, f '' segment ℝ x y = segment ℝ a b)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) : f '' segment ℝ x y ⊆ segment ℝ (f x) (f y) := by
  rcases eq_or_ne x y with rfl | hne
  · rw [segment_same, image_singleton]
    exact singleton_subset_iff.mpr (left_mem_segment _ _ _)
  obtain ⟨a, b, hab⟩ := hseg x hx y hy
  have hxyD : segment ℝ x y ⊆ D := hD.segment_subset hx hy
  obtain ⟨u, hu, hua⟩ : a ∈ f '' segment ℝ x y := hab ▸ left_mem_segment ℝ a b
  obtain ⟨v, hv, hvb⟩ : b ∈ f '' segment ℝ x y := hab ▸ right_mem_segment ℝ a b
  have huvxy : segment ℝ u v ⊆ segment ℝ x y := (convex_segment x y).segment_subset hu hv
  obtain ⟨a', b', hab'⟩ := hseg u (hxyD hu) v (hxyD hv)
  have h1 : segment ℝ a b ⊆ f '' segment ℝ u v := by
    rw [hab']
    apply (convex_segment a' b').segment_subset
    · rw [← hab', ← hua]; exact mem_image_of_mem f (left_mem_segment ℝ u v)
    · rw [← hab', ← hvb]; exact mem_image_of_mem f (right_mem_segment ℝ u v)
  have h2 : segment ℝ x y ⊆ segment ℝ u v := by
    intro z hz
    have hz2 : f z ∈ f '' segment ℝ u v := h1 (hab ▸ mem_image_of_mem f hz)
    obtain ⟨z', hz', hfz⟩ := hz2
    have := hinj (hxyD (huvxy hz')) (hxyD hz) hfz
    rw [← this]; exact hz'
  have hx' := endpoint_of_mem (h2 (left_mem_segment ℝ x y)) hu hv
  have hy' := endpoint_of_mem (h2 (right_mem_segment ℝ x y))
    (segment_symm ℝ x y ▸ hu) (segment_symm ℝ x y ▸ hv)
  rw [hab]
  rcases hx' with h3 | h3 <;> rcases hy' with h4 | h4
  · exact absurd (h3.trans h4.symm) hne
  · rw [← hua, ← hvb, ← h3, ← h4]
  · rw [← hua, ← hvb, ← h3, ← h4, segment_symm]
  · exact absurd (h3.trans h4.symm) hne

lemma openSeg_map {D : Set E} {f : E → E} (hinj : InjOn f D) (hD : Convex ℝ D)
    (hsub : ∀ x ∈ D, ∀ y ∈ D, f '' segment ℝ x y ⊆ segment ℝ (f x) (f y))
    {x y z : E} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) (hz : z ∈ openSegment ℝ x y) :
    f z ∈ openSegment ℝ (f x) (f y) := by
  have hzs : z ∈ segment ℝ x y := openSegment_subset_segment ℝ x y hz
  have hzD : z ∈ D := hD.segment_subset hx hy hzs
  have h1 : f z ∈ segment ℝ (f x) (f y) := hsub x hx y hy (mem_image_of_mem f hzs)
  apply mem_openSegment_of_ne_left_right _ _ h1
  · intro h
    have := hinj hx hzD h
    subst this
    exact hne ((left_mem_openSegment_iff).mp hz)
  · intro h
    have := hinj hy hzD h
    subst this
    exact hne ((right_mem_openSegment_iff).mp hz)

end Seg

section Hull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*}

lemma hull_map [DecidableEq ι] {D : Set E} {f : E → E} (hD : Convex ℝ D)
    (hsub : ∀ x ∈ D, ∀ y ∈ D, f '' segment ℝ x y ⊆ segment ℝ (f x) (f y))
    (p q : ι → E) (hp : ∀ i, p i ∈ D) (hfp : ∀ i, f (p i) = q i) (S : Finset ι) :
    ∀ x ∈ convexHull ℝ (p '' ↑S), f x ∈ convexHull ℝ (q '' ↑S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    intro x hx
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [insert_empty_eq, coe_singleton, image_singleton, convexHull_singleton,
        mem_singleton_iff] at hx ⊢
      rw [hx, hfp]
    · have hne : (p '' ↑S).Nonempty := (Finset.coe_nonempty.mpr hS).image p
      have hne' : (q '' ↑S).Nonempty := (Finset.coe_nonempty.mpr hS).image q
      rw [Finset.coe_insert, Set.image_insert_eq, convexHull_insert hne] at hx
      rw [Finset.coe_insert, Set.image_insert_eq, convexHull_insert hne']
      obtain ⟨a, ha, b, hb, hxab⟩ := mem_convexJoin.mp hx
      rw [mem_singleton_iff] at ha
      subst ha
      have hbD : b ∈ D :=
        convexHull_min (image_subset_iff.mpr (fun i _ => hp i)) hD hb
      have h1 := hsub (p j) (hp j) b hbD (mem_image_of_mem f hxab)
      rw [hfp] at h1
      exact mem_convexJoin.mpr ⟨q j, rfl, f b, ih b hb, h1⟩

lemma coord_nonneg_of_mem_hull [DecidableEq ι] (Q : AffineBasis ι ℝ E) (S : Set ι) {y : E}
    (hy : y ∈ convexHull ℝ (Q '' S)) (k : ι) : 0 ≤ Q.coord k y := by
  have : convexHull ℝ (Q '' S) ⊆ (Q.coord k) ⁻¹' (Ici 0) := by
    apply convexHull_min
    · rintro _ ⟨i, _, rfl⟩
      simp only [Set.mem_preimage, Set.mem_Ici, AffineBasis.coord_apply]
      split_ifs <;> norm_num
    · exact (convex_Ici 0).affine_preimage (Q.coord k)
  exact this hy

lemma coord_zero_of_mem_hull (Q : AffineBasis ι ℝ E) (S : Set ι) {y : E}
    (hy : y ∈ convexHull ℝ (Q '' S)) (k : ι) (hk : k ∉ S) : Q.coord k y = 0 := by
  have : convexHull ℝ (Q '' S) ⊆ (Q.coord k) ⁻¹' {0} := by
    apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact Q.coord_apply_ne (fun h => hk (h ▸ hi))
    · exact (convex_singleton 0).affine_preimage (Q.coord k)
  exact this hy

lemma preimage_indep [Fintype ι] {D : Set E} {f : E → E} (hD : Convex ℝ D)
    (hsub : ∀ x ∈ D, ∀ y ∈ D, f '' segment ℝ x y ⊆ segment ℝ (f x) (f y))
    (Q : AffineBasis ι ℝ E) (p : ι → E) (hp : ∀ i, p i ∈ D) (hfp : ∀ i, f (p i) = Q i) :
    AffineIndependent ℝ p := by
  by_contra h
  obtain ⟨I, z, hz1, hz2⟩ := Convex.radon_partition h
  classical
  have e1 : ((Finset.univ.filter (· ∈ I) : Finset ι) : Set ι) = I := by ext; simp
  have e2 : ((Finset.univ.filter (· ∈ Iᶜ) : Finset ι) : Set ι) = Iᶜ := by ext; simp
  have h1 := hull_map hD hsub p Q hp hfp (Finset.univ.filter (· ∈ I)) z (by rw [e1]; exact hz1)
  have h2 := hull_map hD hsub p Q hp hfp (Finset.univ.filter (· ∈ Iᶜ)) z (by rw [e2]; exact hz2)
  rw [e1] at h1
  rw [e2] at h2
  have hall : ∀ k, Q.coord k (f z) = 0 := by
    intro k
    by_cases hk : k ∈ I
    · exact coord_zero_of_mem_hull Q _ h2 k (by simpa using hk)
    · exact coord_zero_of_mem_hull Q _ h1 k hk
  have := Q.sum_coord_apply_eq_one (f z)
  simp [hall] at this

end Hull

end OMA.S_mo_246936

namespace OMA.S_mo_246936

open Set Finset Module

structure Cfg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type*) where
  D : Set E
  f : E → E
  convex : Convex ℝ D
  inj : InjOn f D
  sub : ∀ x ∈ D, ∀ y ∈ D, f '' segment ℝ x y ⊆ segment ℝ (f x) (f y)
  Q : AffineBasis ι ℝ E
  B : AffineBasis ι ℝ E
  BD : ∀ i, B i ∈ D
  fB : ∀ i, f (B i) = Q i

def w2 {ι : Type*} [DecidableEq ι] (i j : ι) (a b : ℝ) : ι → ℝ :=
  fun m => (if m = i then a else 0) + (if m = j then b else 0)

lemma sum_w2 {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (a b : ℝ) :
    ∑ m, w2 i j a b m = a + b := by
  simp [w2, Finset.sum_add_distrib]

def w3 {ι : Type*} [DecidableEq ι] (i j k : ι) (a b c : ℝ) : ι → ℝ :=
  fun m => (if m = i then a else 0) + (if m = j then b else 0) + (if m = k then c else 0)

lemma sum_w3 {ι : Type*} [Fintype ι] [DecidableEq ι] (i j k : ι) (a b c : ℝ) :
    ∑ m, w3 i j k a b c m = a + b + c := by
  simp [w3, Finset.sum_add_distrib]

namespace Cfg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Cfg E ι)

noncomputable def pt (w : ι → ℝ) : E := ∑ k, w k • C.B k

lemma coord_pt {w : ι → ℝ} (hw : ∑ k, w k = 1) (i : ι) : C.B.coord i (C.pt w) = w i := by
  have := C.B.coord_apply_combination_of_mem (Finset.mem_univ i) hw
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ hw] at this

lemma B_hull {x : E} (S : Finset ι) (h0 : ∀ k, 0 ≤ C.B.coord k x)
    (hS : ∀ k ∉ S, C.B.coord k x = 0) : x ∈ convexHull ℝ (C.B '' ↑S) := by
  have hsum : ∑ k ∈ S, C.B.coord k x = 1 := by
    rw [← C.B.sum_coord_apply_eq_one x]
    exact Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => hS k hk)
  have hx : S.centerMass (fun k => C.B.coord k x) C.B = x := by
    rw [Finset.centerMass, hsum, inv_one, one_smul]
    conv_rhs => rw [← C.B.linear_combination_coord_eq_self x]
    exact Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => by simp [hS k hk])
  rw [← hx]
  apply Finset.centerMass_mem_convexHull
  · intro k _; exact h0 k
  · rw [hsum]; norm_num
  · intro k hk; exact mem_image_of_mem _ hk

lemma mem_D {x : E} (h0 : ∀ k, 0 ≤ C.B.coord k x) : x ∈ C.D := by
  have := C.B_hull Finset.univ h0 (fun k hk => absurd (Finset.mem_univ k) hk)
  exact convexHull_min (image_subset_iff.mpr (fun i _ => C.BD i)) C.convex this

lemma fface {x : E} (S : Finset ι) (h0 : ∀ k, 0 ≤ C.B.coord k x)
    (hS : ∀ k ∉ S, C.B.coord k x = 0) :
    (∀ k, 0 ≤ C.Q.coord k (C.f x)) ∧ ∀ k ∉ S, C.Q.coord k (C.f x) = 0 := by
  have h := hull_map C.convex C.sub C.B C.Q C.BD C.fB S x (C.B_hull S h0 hS)
  exact ⟨coord_nonneg_of_mem_hull C.Q _ h,
    fun k hk => coord_zero_of_mem_hull C.Q _ h k (by simpa using hk)⟩

lemma osg {x y z : E} (hx : x ∈ C.D) (hy : y ∈ C.D) (hne : x ≠ y)
    (hz : z ∈ openSegment ℝ x y) : C.f z ∈ openSegment ℝ (C.f x) (C.f y) :=
  openSeg_map C.inj C.convex C.sub hx hy hne hz

lemma B_ne {i j : ι} (h : i ≠ j) : C.B i ≠ C.B j := fun e => h (C.B.ind.injective e)

noncomputable def edge (i j : ι) (t : ℝ) : E := C.pt (w2 i j (t / (t + 1)) (1 / (t + 1)))

noncomputable def ρ (i j : ι) (t : ℝ) : ℝ :=
  C.Q.coord i (C.f (C.edge i j t)) / C.Q.coord j (C.f (C.edge i j t))

lemma edge_eq (i j : ι) (t : ℝ) :
    C.edge i j t = (t / (t + 1)) • C.B i + (1 / (t + 1)) • C.B j := by
  simp [edge, pt, w2, add_smul, Finset.sum_add_distrib, ite_smul]

lemma edge_coord (i j : ι) {t : ℝ} (ht : 0 < t) (m : ι) :
    C.B.coord m (C.edge i j t) = w2 i j (t / (t + 1)) (1 / (t + 1)) m := by
  apply C.coord_pt
  rw [sum_w2]
  field_simp

lemma edge_pos {i j : ι} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) :
    0 < C.Q.coord i (C.f (C.edge i j t)) ∧ 0 < C.Q.coord j (C.f (C.edge i j t)) := by
  have hmem : C.edge i j t ∈ openSegment ℝ (C.B i) (C.B j) :=
    ⟨t / (t + 1), 1 / (t + 1), by positivity, by positivity, by field_simp,
      (C.edge_eq i j t).symm⟩
  obtain ⟨α, β, hα, hβ, hαβ, h⟩ := C.osg (C.BD i) (C.BD j) (C.B_ne hij) hmem
  rw [C.fB, C.fB] at h
  rw [← h, Convex.combo_affine_apply hαβ, Convex.combo_affine_apply hαβ]
  simp [C.Q.coord_apply_eq, C.Q.coord_apply_ne hij, C.Q.coord_apply_ne hij.symm, hα, hβ]

lemma key {i j : ι} (hij : i ≠ j) {x : E} (h0 : ∀ k, 0 ≤ C.B.coord k x)
    (hi : 0 < C.B.coord i x) (hj : 0 < C.B.coord j x) :
    0 < C.Q.coord i (C.f x) ∧ 0 < C.Q.coord j (C.f x) ∧
      C.Q.coord i (C.f x) / C.Q.coord j (C.f x) = C.ρ i j (C.B.coord i x / C.B.coord j x) := by
  set li := C.B.coord i x with hli
  set lj := C.B.coord j x with hlj
  set t := li / lj with ht_def
  have ht : 0 < t := div_pos hi hj
  set a := li + lj with ha_def
  have ha : 0 < a := by positivity
  set r : ι → ℝ := fun m => if m = i ∨ m = j then 0 else C.B.coord m x with hr_def
  have hr0 : ∀ m, 0 ≤ r m := by
    intro m; simp only [r]; split_ifs
    · exact le_refl 0
    · exact h0 m
  have hsplit : ∀ m, C.B.coord m x = w2 i j li lj m + r m := by
    intro m
    simp only [w2, r]
    by_cases hmi : m = i
    · subst hmi; simp [hij, hli]
    · by_cases hmj : m = j
      · subst hmj; simp [hmi, hlj]
      · simp [hmi, hmj]
  have hrsum : ∑ m, r m = 1 - a := by
    have := C.B.sum_coord_apply_eq_one x
    rw [Finset.sum_congr rfl (fun m _ => hsplit m), Finset.sum_add_distrib, sum_w2] at this
    linarith
  have h1 : t / (t + 1) = li / a := by
    rw [ht_def, ha_def]; field_simp
  have h2 : 1 / (t + 1) = lj / a := by
    rw [ht_def, ha_def]; field_simp
  have he_coord : ∀ m, C.B.coord m (C.edge i j t) = w2 i j (li / a) (lj / a) m := by
    intro m; rw [C.edge_coord i j ht, h1, h2]
  have he0 : ∀ m, 0 ≤ C.B.coord m (C.edge i j t) := by
    intro m; rw [he_coord]; simp only [w2]; split_ifs <;> positivity
  have hpos := C.edge_pos hij ht
  have hrs : 0 ≤ ∑ m, r m := Finset.sum_nonneg (fun m _ => hr0 m)
  rcases eq_or_lt_of_le (show a ≤ 1 by linarith) with ha1 | ha1
  · have hxe : x = C.edge i j t := by
      apply C.B.ext_elem
      intro m
      rw [he_coord, hsplit m, ha1, div_one, div_one]
      have hz : r m = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hr0 m)).mp
          (by rw [hrsum, ha1, sub_self]) m (Finset.mem_univ m)
      rw [hz, add_zero]
    rw [hxe]
    exact ⟨hpos.1, hpos.2, rfl⟩
  · have h1a : 0 < 1 - a := by linarith
    set g := C.pt (fun m => r m / (1 - a)) with hg_def
    have hg_sum : ∑ m, r m / (1 - a) = 1 := by
      rw [← Finset.sum_div, hrsum, div_self h1a.ne']
    have hg_coord : ∀ m, C.B.coord m g = r m / (1 - a) := C.coord_pt hg_sum
    have hg0 : ∀ m, 0 ≤ C.B.coord m g := fun m => by
      rw [hg_coord]; exact div_nonneg (hr0 m) h1a.le
    have hgi : C.B.coord i g = 0 := by rw [hg_coord]; simp [r]
    have hgj : C.B.coord j g = 0 := by rw [hg_coord]; simp [r]
    have hxeg : a • C.edge i j t + (1 - a) • g = x := by
      apply C.B.ext_elem
      intro m
      rw [Convex.combo_affine_apply (by ring), he_coord, hg_coord, hsplit m]
      simp only [smul_eq_mul, w2]
      have : (1 - a) * (r m / (1 - a)) = r m := by field_simp
      rw [this]
      by_cases hmi : m = i
      · subst hmi; simp [hij, mul_div_cancel₀ _ ha.ne']
      · by_cases hmj : m = j
        · subst hmj; simp [hmi, mul_div_cancel₀ _ ha.ne']
        · simp [hmi, hmj]
    have hne : C.edge i j t ≠ g := by
      intro h
      have := he_coord i
      rw [h, hgi, show w2 i j (li / a) (lj / a) i = li / a by simp [w2, hij]] at this
      exact (div_pos hi ha).ne' this.symm
    have hmem : x ∈ openSegment ℝ (C.edge i j t) g :=
      ⟨a, 1 - a, ha, h1a, by ring, hxeg⟩
    obtain ⟨α, β, hα, hβ, hαβ, hfx⟩ := C.osg (C.mem_D he0) (C.mem_D hg0) hne hmem
    have hfg := (C.fface (Finset.univ.filter (fun m => m ≠ i ∧ m ≠ j)) hg0 (by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hk
      rcases hk with rfl | rfl
      · exact hgi
      · exact hgj)).2
    have hfgi : C.Q.coord i (C.f g) = 0 := hfg i (by simp)
    have hfgj : C.Q.coord j (C.f g) = 0 := hfg j (by simp)
    have hci : C.Q.coord i (C.f x) = α * C.Q.coord i (C.f (C.edge i j t)) := by
      rw [← hfx, Convex.combo_affine_apply hαβ, hfgi]; simp
    have hcj : C.Q.coord j (C.f x) = α * C.Q.coord j (C.f (C.edge i j t)) := by
      rw [← hfx, Convex.combo_affine_apply hαβ, hfgj]; simp
    refine ⟨by rw [hci]; exact mul_pos hα hpos.1, by rw [hcj]; exact mul_pos hα hpos.2, ?_⟩
    rw [hci, hcj, mul_div_mul_left _ _ hα.ne']
    rfl

end Cfg

end OMA.S_mo_246936

namespace OMA.S_mo_246936

open Set Finset Module

lemma w3_i {ι : Type*} [DecidableEq ι] {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (a b c : ℝ) :
    w3 i j k a b c i = a := by simp [w3, hij, hik]

lemma w3_j {ι : Type*} [DecidableEq ι] {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (a b c : ℝ) :
    w3 i j k a b c j = b := by simp [w3, hij.symm, hjk]

lemma w3_k {ι : Type*} [DecidableEq ι] {i j k : ι} (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℝ) :
    w3 i j k a b c k = c := by simp [w3, hik.symm, hjk.symm]

lemma w3_other {ι : Type*} [DecidableEq ι] {i j k m : ι} (hmi : m ≠ i) (hmj : m ≠ j)
    (hmk : m ≠ k) (a b c : ℝ) : w3 i j k a b c m = 0 := by simp [w3, hmi, hmj, hmk]

lemma w3_nonneg {ι : Type*} [DecidableEq ι] (i j k : ι) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (m : ι) : 0 ≤ w3 i j k a b c m := by
  simp only [w3]; split_ifs <;> linarith

lemma cauchy_pos (H : ℝ → ℝ) (hadd : ∀ s t, 0 < s → 0 < t → H (s + t) = H s + H t)
    (hpos : ∀ t, 0 < t → 0 < H t) (h1 : H 1 = 1) : ∀ t, 0 < t → H t = t := by
  have mono : ∀ s t, 0 < s → s < t → H s < H t := by
    intro s t hs hst
    have := hadd s (t - s) hs (by linarith)
    rw [show s + (t - s) = t by ring] at this
    rw [this]; linarith [hpos (t - s) (by linarith)]
  have hnat : ∀ (n : ℕ) (x : ℝ), 0 < x → H (((n : ℝ) + 1) * x) = ((n : ℝ) + 1) * H x := by
    intro n x hx
    induction n with
    | zero => simp
    | succ n ih =>
      have := hadd (((n : ℝ) + 1) * x) x (by positivity) hx
      push_cast
      rw [show ((n : ℝ) + 1 + 1) * x = ((n : ℝ) + 1) * x + x by ring, this, ih]
      ring
  have hrat : ∀ (p q : ℕ), 0 < p → 0 < q → H ((p : ℝ) / q) = (p : ℝ) / q := by
    intro p q hp hq
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    push_cast
    have hx : (0 : ℝ) < ((p' : ℝ) + 1) / ((q' : ℝ) + 1) := by positivity
    have e1 := hnat q' (((p' : ℝ) + 1) / ((q' : ℝ) + 1)) hx
    have e2 := hnat p' 1 one_pos
    rw [mul_one, h1, mul_one] at e2
    rw [mul_div_cancel₀ _ (by positivity), e2] at e1
    have hq' : (0 : ℝ) < (q' : ℝ) + 1 := by positivity
    field_simp
    linarith
  have hrat' : ∀ r : ℚ, 0 < r → H (r : ℝ) = r := by
    intro r hr
    have hnum : 0 < r.num := Rat.num_pos.mpr hr
    have hcast : (r : ℝ) = ((r.num.toNat : ℕ) : ℝ) / ((r.den : ℕ) : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      rw [show ((r.num.toNat : ℕ) : ℝ) = ((r.num.toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg hnum.le]
    rw [hcast]
    exact hrat _ _ (by omega) r.den_pos
  intro t ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have hr0 : (0 : ℝ) < r := lt_trans (hpos t ht) hr1
    have := mono r t hr0 hr2
    rw [hrat' r (by exact_mod_cast hr0)] at this
    linarith
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hgt
    have hr0 : (0 : ℝ) < r := lt_trans ht hr1
    have := mono t r ht hr1
    rw [hrat' r (by exact_mod_cast hr0)] at this
    linarith

namespace Cfg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Cfg E ι)

lemma rho_pos {i j : ι} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) : 0 < C.ρ i j t :=
  div_pos (C.edge_pos hij ht).1 (C.edge_pos hij ht).2

noncomputable def cen : E := C.pt (fun _ => 1 / (Fintype.card ι : ℝ))

lemma cen_coord (hne : Nonempty ι) (m : ι) :
    C.B.coord m C.cen = 1 / (Fintype.card ι : ℝ) := by
  apply C.coord_pt
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  field_simp

lemma cen_pos (hne : Nonempty ι) (m : ι) : 0 < C.B.coord m C.cen := by
  rw [C.cen_coord hne]
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  positivity

noncomputable def wt (k : ι) : ℝ := C.Q.coord k (C.f C.cen)

lemma wt_pos (h2 : 1 < Fintype.card ι) (k : ι) : 0 < C.wt k := by
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card h2 k
  have hne : Nonempty ι := ⟨k⟩
  exact (C.key (Ne.symm hj) (fun m => (C.cen_pos hne m).le) (C.cen_pos hne k)
    (C.cen_pos hne j)).1

lemma rho_one {i j : ι} (hij : i ≠ j) : C.ρ i j 1 = C.wt i / C.wt j := by
  have hne : Nonempty ι := ⟨i⟩
  have := (C.key hij (fun m => (C.cen_pos hne m).le) (C.cen_pos hne i) (C.cen_pos hne j)).2.2
  rw [C.cen_coord hne, C.cen_coord hne, div_self (by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    positivity)] at this
  rw [← this]
  rfl

noncomputable def R (i j : ι) (t : ℝ) : ℝ := C.ρ i j t * C.wt j / C.wt i

lemma R_pos (h2 : 1 < Fintype.card ι) {i j : ι} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) :
    0 < C.R i j t := by
  unfold R
  have := C.rho_pos hij ht
  have := C.wt_pos h2 i
  have := C.wt_pos h2 j
  positivity

lemma R_one (h2 : 1 < Fintype.card ι) {i j : ι} (hij : i ≠ j) : C.R i j 1 = 1 := by
  unfold R
  rw [C.rho_one hij]
  have := C.wt_pos h2 i
  have := C.wt_pos h2 j
  field_simp

lemma rho_eq_R (h2 : 1 < Fintype.card ι) (i j : ι) (t : ℝ) :
    C.ρ i j t = C.R i j t * C.wt i / C.wt j := by
  unfold R
  have := C.wt_pos h2 i
  have := C.wt_pos h2 j
  field_simp

noncomputable def tri (i j k : ι) (a b c : ℝ) : E :=
  C.pt (w3 i j k (a / (a + b + c)) (b / (a + b + c)) (c / (a + b + c)))

lemma tri_coord (i j k : ι) {a b c : ℝ} (hT : 0 < a + b + c) (m : ι) :
    C.B.coord m (C.tri i j k a b c) =
      w3 i j k (a / (a + b + c)) (b / (a + b + c)) (c / (a + b + c)) m := by
  apply C.coord_pt
  rw [sum_w3]
  field_simp

lemma tri_nonneg (i j k : ι) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hT : 0 < a + b + c) (m : ι) : 0 ≤ C.B.coord m (C.tri i j k a b c) := by
  rw [C.tri_coord i j k hT]
  apply w3_nonneg <;> positivity

lemma rho_mul {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) : C.ρ i k (s * t) = C.ρ i j s * C.ρ j k t := by
  have hT : 0 < s * t + t + 1 := by positivity
  have hc := C.tri_coord i j k hT
  have h0 := C.tri_nonneg i j k (by positivity : (0 : ℝ) ≤ s * t) ht.le zero_le_one hT
  have hXi := hc i
  have hXj := hc j
  have hXk := hc k
  rw [w3_i hij hik] at hXi
  rw [w3_j hij hjk] at hXj
  rw [w3_k hik hjk] at hXk
  have hpi : 0 < C.B.coord i (C.tri i j k (s * t) t 1) := by rw [hXi]; positivity
  have hpj : 0 < C.B.coord j (C.tri i j k (s * t) t 1) := by rw [hXj]; positivity
  have hpk : 0 < C.B.coord k (C.tri i j k (s * t) t 1) := by rw [hXk]; positivity
  obtain ⟨q1, q2, e1⟩ := C.key hik h0 hpi hpk
  obtain ⟨_, q3, e2⟩ := C.key hij h0 hpi hpj
  obtain ⟨_, _, e3⟩ := C.key hjk h0 hpj hpk
  rw [hXi, hXk, show s * t / (s * t + t + 1) / (1 / (s * t + t + 1)) = s * t by
    field_simp] at e1
  rw [hXi, hXj, show s * t / (s * t + t + 1) / (t / (s * t + t + 1)) = s by
    field_simp] at e2
  rw [hXj, hXk, show t / (s * t + t + 1) / (1 / (s * t + t + 1)) = t by
    field_simp] at e3
  rw [← e1, ← e2, ← e3]
  field_simp

lemma R_mul (h2 : 1 < Fintype.card ι) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : C.R i k (s * t) = C.R i j s * C.R j k t := by
  unfold R
  rw [C.rho_mul hij hik hjk hs ht]
  have := C.wt_pos h2 i
  have := C.wt_pos h2 j
  have := C.wt_pos h2 k
  field_simp

lemma R_first (h2 : 1 < Fintype.card ι) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {t : ℝ} (ht : 0 < t) : C.R i k t = C.R j k t := by
  have := C.R_mul h2 hij hik hjk one_pos ht
  rwa [one_mul, C.R_one h2 hij, one_mul] at this

lemma R_second (h2 : 1 < Fintype.card ι) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {s : ℝ} (hs : 0 < s) : C.R i k s = C.R i j s := by
  have := C.R_mul h2 hij hik hjk hs one_pos
  rwa [mul_one, C.R_one h2 hjk, mul_one] at this

lemma R_eq (h2 : 1 < Fintype.card ι) {i0 j0 k0 : ι} (h01 : i0 ≠ j0) (h02 : i0 ≠ k0)
    (h12 : j0 ≠ k0) {a b : ι} (hab : a ≠ b) {t : ℝ} (ht : 0 < t) :
    C.R a b t = C.R i0 j0 t := by
  have caseA : ∀ b, i0 ≠ b → C.R i0 b t = C.R i0 j0 t := by
    intro b hb
    by_cases hbj : b = j0
    · rw [hbj]
    · exact C.R_second h2 h01 hb (fun h => hbj h.symm) ht
  have caseB : ∀ a b, a ≠ i0 → b ≠ i0 → a ≠ b → C.R a b t = C.R i0 j0 t := by
    intro a b ha hb hab
    rw [C.R_first h2 ha hab (Ne.symm hb) ht]
    exact caseA b (Ne.symm hb)
  by_cases ha : a = i0
  · subst ha; exact caseA b hab
  · by_cases hb : b = i0
    · subst hb
      by_cases haj : a = j0
      · subst haj
        rw [C.R_second h2 h12 hab (Ne.symm h02) ht]
        exact caseB a k0 ha (Ne.symm h02) h12
      · rw [C.R_second h2 haj hab (Ne.symm h01) ht]
        exact caseB a j0 ha (Ne.symm h01) haj
    · exact caseB a b ha hb hab

lemma R_add (h2 : 1 < Fintype.card ι) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : C.R i k (s + t) = C.R i k s + C.R j k t := by
  have hst : 0 < s + t := by positivity
  have hTA : 0 < s + t + 0 + 1 := by positivity
  have hTB : 0 < 0 + (s + t) + 1 := by positivity
  have hTX : 0 < s + t + 1 := by positivity
  set A := C.tri i j k (s + t) 0 1 with hA
  set Bp := C.tri i j k 0 (s + t) 1 with hBp
  set X := C.tri i j k s t 1 with hX
  have cA := C.tri_coord i j k hTA
  have cB := C.tri_coord i j k hTB
  have cX := C.tri_coord i j k hTX
  have A0 : ∀ m, 0 ≤ C.B.coord m A := C.tri_nonneg i j k hst.le le_rfl zero_le_one hTA
  have B0 : ∀ m, 0 ≤ C.B.coord m Bp := C.tri_nonneg i j k le_rfl hst.le zero_le_one hTB
  have X0 : ∀ m, 0 ≤ C.B.coord m X := C.tri_nonneg i j k hs.le ht.le zero_le_one hTX
  -- X lies on the segment [A, Bp]
  have hXAB : (s / (s + t)) • A + (t / (s + t)) • Bp = X := by
    apply C.B.ext_elem
    intro m
    rw [Convex.combo_affine_apply (by field_simp), cA, cB, cX]
    simp only [smul_eq_mul, w3]
    by_cases hmi : m = i
    · subst hmi; simp [hij, hik]; field_simp
    · by_cases hmj : m = j
      · subst hmj; simp [hmi, hjk]; field_simp
      · by_cases hmk : m = k
        · subst hmk; simp [hmi, hmj]; field_simp
        · simp [hmi, hmj, hmk]
  have hXseg : X ∈ segment ℝ A Bp :=
    ⟨s / (s + t), t / (s + t), by positivity, by positivity, by field_simp, hXAB⟩
  obtain ⟨α, β, hα, hβ, hαβ, hfX⟩ :=
    C.sub A (C.mem_D A0) Bp (C.mem_D B0) (mem_image_of_mem C.f hXseg)
  -- coordinates of the images
  have hAj : C.Q.coord j (C.f A) = 0 := by
    refine (C.fface {i, k} A0 ?_).2 j (by simp [hij.symm, hjk])
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [cA]
    by_cases hmj : m = j
    · subst hmj; rw [w3_j hij hjk]; simp
    · exact w3_other hm.1 hmj hm.2 _ _ _
  have hBi : C.Q.coord i (C.f Bp) = 0 := by
    refine (C.fface {j, k} B0 ?_).2 i (by simp [hij, hik])
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [cB]
    by_cases hmi : m = i
    · subst hmi; rw [w3_i hij hik]; simp
    · exact w3_other hmi hm.1 hm.2 _ _ _
  have eA := C.key hik A0 (by rw [cA, w3_i hij hik]; positivity)
    (by rw [cA, w3_k hik hjk]; positivity)
  have eB := C.key hjk B0 (by rw [cB, w3_j hij hjk]; positivity)
    (by rw [cB, w3_k hik hjk]; positivity)
  have eX1 := C.key hik X0 (by rw [cX, w3_i hij hik]; positivity)
    (by rw [cX, w3_k hik hjk]; positivity)
  have eX2 := C.key hjk X0 (by rw [cX, w3_j hij hjk]; positivity)
    (by rw [cX, w3_k hik hjk]; positivity)
  rw [cA, cA, w3_i hij hik, w3_k hik hjk,
    show (s + t) / (s + t + 0 + 1) / (1 / (s + t + 0 + 1)) = s + t by field_simp] at eA
  rw [cB, cB, w3_j hij hjk, w3_k hik hjk,
    show (s + t) / (0 + (s + t) + 1) / (1 / (0 + (s + t) + 1)) = s + t by field_simp] at eB
  rw [cX, cX, w3_i hij hik, w3_k hik hjk,
    show s / (s + t + 1) / (1 / (s + t + 1)) = s by field_simp] at eX1
  rw [cX, cX, w3_j hij hjk, w3_k hik hjk,
    show t / (s + t + 1) / (1 / (s + t + 1)) = t by field_simp] at eX2
  rw [C.rho_eq_R h2] at eA eB eX1 eX2
  rw [← C.R_first h2 hij hik hjk hst] at eB
  obtain ⟨cAi, cAk, eA⟩ := eA
  obtain ⟨cBj, cBk, eB⟩ := eB
  obtain ⟨cXi, cXk, eX1⟩ := eX1
  obtain ⟨_, _, eX2⟩ := eX2
  have wi := C.wt_pos h2 i
  have wj := C.wt_pos h2 j
  have wk := C.wt_pos h2 k
  have e5 : C.Q.coord i (C.f X) = α * C.Q.coord i (C.f A) := by
    rw [← hfX, Convex.combo_affine_apply hαβ, hBi]; simp
  have e6 : C.Q.coord j (C.f X) = β * C.Q.coord j (C.f Bp) := by
    rw [← hfX, Convex.combo_affine_apply hαβ, hAj]; simp
  have e7 : C.Q.coord k (C.f X) = α * C.Q.coord k (C.f A) + β * C.Q.coord k (C.f Bp) := by
    rw [← hfX, Convex.combo_affine_apply hαβ]; simp
  rw [div_eq_iff cAk.ne'] at eA
  rw [div_eq_iff cBk.ne'] at eB
  rw [div_eq_iff cXk.ne'] at eX1 eX2
  have key : (C.R i k (s + t) - C.R i k s - C.R j k t) *
      (C.wt i * C.wt j * C.Q.coord k (C.f X)) = 0 := by
    field_simp at eA eB eX1 eX2
    linear_combination (C.wt j) * eX1 + (C.wt i) * eX2 - C.wt j * C.wt k * e5
      - C.wt i * C.wt k * e6 - C.wt j * α * eA - C.wt i * β * eB
      + C.R i k (s + t) * C.wt i * C.wt j * e7
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · exfalso
    have : 0 < C.wt i * C.wt j * C.Q.coord k (C.f X) := by positivity
    linarith

end Cfg

end OMA.S_mo_246936

namespace OMA.S_mo_246936

open Set Finset Module Filter Topology

lemma linIndep_hom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    (p : ι → E) (hp : AffineIndependent ℝ p) :
    LinearIndependent ℝ (fun i => ((1 : ℝ), p i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : ∑ i, g i = 0 := by
    have := congrArg Prod.fst hg
    simpa [Prod.fst_sum] using this
  have h2 : ∑ i, g i • p i = 0 := by
    have := congrArg Prod.snd hg
    simpa [Prod.snd_sum] using this
  rw [affineIndependent_iff_of_fintype] at hp
  exact hp g h1 (by rw [Finset.weightedVSub_eq_linear_combination _ h1]; exact h2) i

lemma exists_notMem_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h2 : 2 ≤ finrank ℝ E) (d : E) :
    ∃ v : E, v ∉ Submodule.span ℝ {d} := by
  by_contra h
  push_neg at h
  have htop : Submodule.span ℝ {d} = ⊤ := eq_top_iff.mpr (fun v _ => h v)
  have := finrank_span_le_card (R := ℝ) ({d} : Set E)
  rw [htop, finrank_top] at this
  simp at this
  omega

namespace Cfg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Cfg E ι)

lemma R_id (h2 : 1 < Fintype.card ι) {i0 j0 k0 : ι} (h01 : i0 ≠ j0) (h02 : i0 ≠ k0)
    (h12 : j0 ≠ k0) : ∀ a b : ι, a ≠ b → ∀ t, 0 < t → C.R a b t = t := by
  have hH := cauchy_pos (C.R i0 j0) (by
      intro s t hs ht
      rw [C.R_add h2 h02 h01 (Ne.symm h12) hs ht, C.R_eq h2 h01 h02 h12 (Ne.symm h12) ht])
    (fun t ht => C.R_pos h2 h01 ht) (C.R_one h2 h01)
  intro a b hab t ht
  rw [C.R_eq h2 h01 h02 h12 hab ht]
  exact hH t ht

lemma formula (h2 : 1 < Fintype.card ι) (hid : ∀ a b : ι, a ≠ b → ∀ t, 0 < t → C.R a b t = t)
    {x : E} (hx : ∀ k, 0 < C.B.coord k x) (j : ι) :
    C.Q.coord j (C.f x) * ∑ i, C.B.coord i x * C.wt i = C.B.coord j x * C.wt j := by
  have h1 : ∀ i, C.Q.coord i (C.f x) * (C.B.coord j x * C.wt j) =
      C.Q.coord j (C.f x) * (C.B.coord i x * C.wt i) := by
    intro i
    by_cases hij : i = j
    · subst hij; ring
    · obtain ⟨ci, cj, e⟩ := C.key hij (fun k => (hx k).le) (hx i) (hx j)
      rw [C.rho_eq_R h2, hid i j hij _ (div_pos (hx i) (hx j))] at e
      have := C.wt_pos h2 i
      have := C.wt_pos h2 j
      have := hx i
      have := hx j
      field_simp at e
      linear_combination e
  have hs := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => h1 i)
  rw [← Finset.sum_mul, ← Finset.mul_sum, C.Q.sum_coord_apply_eq_one, one_mul] at hs
  linarith [hs]

lemma S_pos (h2 : 1 < Fintype.card ι) {x : E} (hx : ∀ k, 0 < C.B.coord k x) :
    0 < ∑ i, C.B.coord i x * C.wt i := by
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact Finset.sum_pos (fun k _ => mul_pos (hx k) (C.wt_pos h2 k)) ⟨i, Finset.mem_univ i⟩

lemma hom_indep : LinearIndependent ℝ (fun i => ((1 : ℝ), C.B i)) :=
  linIndep_hom C.B C.B.ind

lemma hom_indep' (h2 : 1 < Fintype.card ι) :
    LinearIndependent ℝ (fun i => C.wt i • ((1 : ℝ), C.Q i)) := by
  have hq := linIndep_hom C.Q C.Q.ind
  rw [Fintype.linearIndependent_iff] at hq ⊢
  intro g hg i
  have := hq (fun i => g i * C.wt i) (by simpa [smul_smul] using hg) i
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h (C.wt_pos h2 i).ne'

lemma card_eq [FiniteDimensional ℝ E] (C : Cfg E ι) : Fintype.card ι = finrank ℝ (ℝ × E) := by
  rw [Module.finrank_prod, Module.finrank_self, C.Q.card_eq_finrank_add_one, add_comm]

noncomputable def Pmap [FiniteDimensional ℝ E] (h2 : 1 < Fintype.card ι) :
    (ℝ × E) ≃ₗ[ℝ] (ℝ × E) :=
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  (basisOfLinearIndependentOfCardEqFinrank C.hom_indep C.card_eq).equiv
    (basisOfLinearIndependentOfCardEqFinrank (C.hom_indep' h2) C.card_eq) (Equiv.refl ι)

lemma Pmap_B [FiniteDimensional ℝ E] (h2 : 1 < Fintype.card ι) (i : ι) :
    C.Pmap h2 ((1 : ℝ), C.B i) = C.wt i • ((1 : ℝ), C.Q i) := by
  haveI : Nonempty ι := ⟨i⟩
  have := (basisOfLinearIndependentOfCardEqFinrank C.hom_indep C.card_eq).equiv_apply i
    (basisOfLinearIndependentOfCardEqFinrank (C.hom_indep' h2) C.card_eq) (Equiv.refl ι)
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Equiv.refl_apply] at this
  exact this

lemma Pmap_U [FiniteDimensional ℝ E] (h2 : 1 < Fintype.card ι)
    (hid : ∀ a b : ι, a ≠ b → ∀ t, 0 < t → C.R a b t = t) {x : E}
    (hx : ∀ k, 0 < C.B.coord k x) :
    C.Pmap h2 ((1 : ℝ), x) = (∑ i, C.B.coord i x * C.wt i) • ((1 : ℝ), C.f x) := by
  have hx1 : ((1 : ℝ), x) = ∑ i, C.B.coord i x • ((1 : ℝ), C.B i) := by
    ext
    · simp [Prod.fst_sum, C.B.sum_coord_apply_eq_one x]
    · simp [Prod.snd_sum, C.B.linear_combination_coord_eq_self x]
  rw [hx1, map_sum]
  simp only [map_smul, C.Pmap_B h2, smul_smul]
  ext
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_sum, Prod.smul_snd]
    conv_rhs => rw [← C.Q.linear_combination_coord_eq_self (C.f x), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, mul_comm _ (C.Q.coord i (C.f x)), C.formula h2 hid hx i]

lemma line_step (P : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) {x y y' : E} (hx : x ∈ C.D) (hy : y ∈ C.D)
    (hxy : x ≠ y) (hy' : y' ∈ openSegment ℝ x y) {a a' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hPy : P ((1 : ℝ), y) = a • ((1 : ℝ), C.f y))
    (hPy' : P ((1 : ℝ), y') = a' • ((1 : ℝ), C.f y')) :
    ∃ c₁ c₂ : ℝ, ((1 : ℝ), C.f x) = P (c₁ • ((1 : ℝ), x) + c₂ • ((1 : ℝ), y)) := by
  obtain ⟨α₀, β₀, hα₀, hβ₀, hαβ₀, hy'e⟩ := hy'
  obtain ⟨α, β, hα, hβ, hαβ, hfe⟩ :=
    C.osg hx hy hxy ⟨α₀, β₀, hα₀, hβ₀, hαβ₀, hy'e⟩
  refine ⟨α⁻¹ * a'⁻¹ * α₀, α⁻¹ * a'⁻¹ * β₀ - α⁻¹ * β * a⁻¹, ?_⟩
  have hv : (α⁻¹ * a'⁻¹ * α₀) • ((1 : ℝ), x) + (α⁻¹ * a'⁻¹ * β₀ - α⁻¹ * β * a⁻¹) • ((1 : ℝ), y)
      = (α⁻¹ * a'⁻¹) • ((1 : ℝ), y') - (α⁻¹ * β * a⁻¹) • ((1 : ℝ), y) := by
    rw [← hy'e]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, mul_one]
      rw [show α₀ = 1 - β₀ by linarith]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
      module
  rw [hv, map_sub, map_smul, map_smul, hPy, hPy', smul_smul, smul_smul, ← hfe]
  have hα' : α ≠ 0 := hα.ne'
  ext
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one]
    field_simp
    linarith
  · simp only [Prod.snd_sub, Prod.smul_snd]
    rw [smul_add, smul_smul, smul_smul]
    have e1 : α⁻¹ * a'⁻¹ * a' * α = 1 := by field_simp
    have e2 : α⁻¹ * a'⁻¹ * a' * β = α⁻¹ * β * a⁻¹ * a := by field_simp
    rw [e1, e2, one_smul, add_sub_cancel_right]

lemma ext_step (P : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) {x y y' z z' : E} (hx : x ∈ C.D) (hy : y ∈ C.D)
    (hz : z ∈ C.D) (hxy : x ≠ y) (hxz : x ≠ z) (hy' : y' ∈ openSegment ℝ x y)
    (hz' : z' ∈ openSegment ℝ x z)
    (hind : ∀ b c : ℝ, b • (y - x) + c • (z - x) = 0 → b = 0 ∧ c = 0)
    {a a' b b' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hPy : P ((1 : ℝ), y) = a • ((1 : ℝ), C.f y))
    (hPy' : P ((1 : ℝ), y') = a' • ((1 : ℝ), C.f y'))
    (hPz : P ((1 : ℝ), z) = b • ((1 : ℝ), C.f z))
    (hPz' : P ((1 : ℝ), z') = b' • ((1 : ℝ), C.f z')) :
    ∃ c : ℝ, c ≠ 0 ∧ P ((1 : ℝ), x) = c • ((1 : ℝ), C.f x) := by
  obtain ⟨c₁, c₂, h1⟩ := C.line_step P hx hy hxy hy' ha ha' hPy hPy'
  obtain ⟨d₁, d₂, h2⟩ := C.line_step P hx hz hxz hz' hb hb' hPz hPz'
  have heq := P.injective (h1.symm.trans h2)
  have hf := congrArg Prod.fst heq
  have hs := congrArg Prod.snd heq
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, Prod.snd_add,
    Prod.smul_snd] at hf hs
  have hlin : c₂ • (y - x) + (-d₂) • (z - x) = 0 := by
    have hc : c₁ - d₁ = d₂ - c₂ := by linarith
    calc c₂ • (y - x) + (-d₂) • (z - x)
        = (c₁ • x + c₂ • y) - (d₁ • x + d₂ • z) - ((c₁ - d₁) - (d₂ - c₂)) • x := by module
      _ = 0 := by rw [hs, sub_self, hc, sub_self, zero_smul, sub_zero]
  obtain ⟨hc2, -⟩ := hind _ _ hlin
  rw [hc2, zero_smul, add_zero, map_smul] at h1
  have hc1 : c₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h1
    have := congrArg Prod.fst h1
    simp at this
  refine ⟨c₁⁻¹, inv_ne_zero hc1, ?_⟩
  rw [h1, smul_smul, inv_mul_cancel₀ hc1, one_smul]

lemma sign_step (P : (ℝ × E) ≃ₗ[ℝ] (ℝ × E))
    (hPD : ∀ x ∈ C.D, ∃ a : ℝ, a ≠ 0 ∧ P ((1 : ℝ), x) = a • ((1 : ℝ), C.f x))
    {c : E} (hc : c ∈ C.D) (hcpos : 0 < (P ((1 : ℝ), c)).1) :
    ∀ x ∈ C.D, 0 < (P ((1 : ℝ), x)).1 := by
  intro x hx
  by_contra hneg
  push_neg at hneg
  obtain ⟨a, ha, hPa⟩ := hPD x hx
  have hlx : (P ((1 : ℝ), x)).1 = a := by rw [hPa]; simp
  have hlt : (P ((1 : ℝ), x)).1 < 0 := lt_of_le_of_ne hneg (by rw [hlx]; exact ha)
  set lc := (P ((1 : ℝ), c)).1
  set lx := (P ((1 : ℝ), x)).1
  set θ := lc / (lc - lx) with hθ
  have hθ0 : 0 < θ := div_pos hcpos (by linarith)
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hmD : (1 - θ) • c + θ • x ∈ C.D :=
    C.convex hc hx (by linarith) hθ0.le (by ring)
  obtain ⟨a', ha', hPa'⟩ := hPD _ hmD
  have hvec : ((1 : ℝ), (1 - θ) • c + θ • x) = (1 - θ) • ((1 : ℝ), c) + θ • ((1 : ℝ), x) := by
    ext
    · simp
    · simp
  have hl : (P ((1 : ℝ), (1 - θ) • c + θ • x)).1 = (1 - θ) * lc + θ * lx := by
    rw [hvec, map_add, map_smul, map_smul]; simp [lc, lx]
  have hd : lc - lx ≠ 0 := (by linarith : (0 : ℝ) < lc - lx).ne'
  have hzero : (1 - θ) * lc + θ * lx = 0 := by
    rw [hθ]; field_simp; ring
  rw [hPa'] at hl
  simp at hl
  exact ha' (hl.trans hzero)

end Cfg

end OMA.S_mo_246936

namespace OMA.S_mo_246936

open Set Finset Module Filter Topology

lemma near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {c : E} (hc : c ∈ U) (v : E) : ∀ᶠ τ in 𝓝 (0 : ℝ), c + τ • v ∈ U := by
  have hcont : Continuous (fun τ : ℝ => c + τ • v) := by fun_prop
  have h : Tendsto (fun τ : ℝ => c + τ • v) (𝓝 0) (𝓝 c) := by
    have := hcont.tendsto 0
    simpa using this
  exact h.eventually_mem (hU.mem_nhds hc)

namespace Cfg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Cfg E ι)

theorem core [FiniteDimensional ℝ E] (hopen : IsOpen C.D) (hrank : 2 ≤ finrank ℝ E) :
    ∃ P : (ℝ × E) ≃ₗ[ℝ] (ℝ × E),
      ∀ x ∈ C.D, ∃ a : ℝ, 0 < a ∧ P ((1 : ℝ), x) = a • ((1 : ℝ), C.f x) := by
  have hcard : Fintype.card ι = finrank ℝ E + 1 := C.Q.card_eq_finrank_add_one
  have h2 : 1 < Fintype.card ι := by omega
  obtain ⟨i0, j0, k0, h01, h02, h12⟩ := (Fintype.two_lt_card_iff (α := ι)).mp (by omega)
  have hid := C.R_id h2 h01 h02 h12
  set P := C.Pmap h2 with hP
  set U := {x : E | ∀ k, 0 < C.B.coord k x} with hU_def
  have hUopen : IsOpen U := by
    have : U = ⋂ k, {x | 0 < C.B.coord k x} := by ext; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite (fun k => isOpen_lt continuous_const
      (C.B.coord k).continuous_of_finiteDimensional)
  have hU : ∀ x ∈ U, P ((1 : ℝ), x) = (∑ i, C.B.coord i x * C.wt i) • ((1 : ℝ), C.f x) :=
    fun x hx => C.Pmap_U h2 hid hx
  have hUD : ∀ x ∈ U, x ∈ C.D := fun x hx => C.mem_D (fun k => (hx k).le)
  have hne : Nonempty ι := ⟨i0⟩
  have hcU : C.cen ∈ U := C.cen_pos hne
  have hPD : ∀ x ∈ C.D, ∃ a : ℝ, a ≠ 0 ∧ P ((1 : ℝ), x) = a • ((1 : ℝ), C.f x) := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact ⟨_, (C.S_pos h2 hxU).ne', hU x hxU⟩
    set c := C.cen with hc_def
    have hxc : x ≠ c := fun h => hxU (h ▸ hcU)
    have hd : c - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxc)
    obtain ⟨v, hv⟩ := exists_notMem_span hrank (c - x)
    obtain ⟨δ, hδU, hδ0⟩ :=
      ((near hUopen hcU v).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    set z := c + δ • v with hz_def
    have hδ : δ ≠ 0 := (show (0 : ℝ) < δ from hδ0).ne'
    obtain ⟨τ, ⟨h2U, h3U⟩, hτ⟩ :=
      (((near hUopen hcU (x - c)).and (near hUopen hδU (x - z))).filter_mono
        nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos))).exists
    have hxz : x ≠ z := fun h => hxU (h ▸ hδU)
    have hy' : c + τ • (x - c) ∈ openSegment ℝ x c :=
      ⟨τ, 1 - τ, hτ.1, by linarith [hτ.2], by ring, by module⟩
    have hz' : z + τ • (x - z) ∈ openSegment ℝ x z :=
      ⟨τ, 1 - τ, hτ.1, by linarith [hτ.2], by ring, by module⟩
    have hind : ∀ b e : ℝ, b • (c - x) + e • (z - x) = 0 → b = 0 ∧ e = 0 := by
      intro b e hbe
      have h1 : (b + e) • (c - x) + (e * δ) • v = 0 := by
        rw [← hbe, hz_def]; module
      by_cases heδ : e * δ = 0
      · have he : e = 0 := by
          rcases mul_eq_zero.mp heδ with h | h
          · exact h
          · exact absurd h hδ
        subst he
        rw [heδ, zero_smul, add_zero, add_zero] at h1
        exact ⟨(smul_eq_zero.mp h1).resolve_right hd, rfl⟩
      · exfalso
        apply hv
        have : v = (-(e * δ)⁻¹ * (b + e)) • (c - x) := by
          have h3 : (e * δ) • v = -((b + e) • (c - x)) := eq_neg_of_add_eq_zero_right h1
          calc v = (e * δ)⁻¹ • ((e * δ) • v) := by rw [smul_smul, inv_mul_cancel₀ heδ, one_smul]
            _ = _ := by rw [h3, smul_neg, smul_smul, neg_mul, neg_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact C.ext_step P hx (hUD c hcU) (hUD z hδU) hxc hxz hy' hz' hind
      (C.S_pos h2 hcU).ne' (C.S_pos h2 h2U).ne' (C.S_pos h2 hδU).ne' (C.S_pos h2 h3U).ne'
      (hU c hcU) (hU _ h2U) (hU z hδU) (hU _ h3U)
  have hsign := C.sign_step P hPD (hUD _ hcU) (by
    rw [hU _ hcU]; simpa using C.S_pos h2 hcU)
  refine ⟨P, fun x hx => ?_⟩
  obtain ⟨a, -, hPa⟩ := hPD x hx
  have hpos := hsign x hx
  rw [hPa] at hpos
  simp at hpos
  exact ⟨a, hpos, hPa⟩

end Cfg

theorem part_one (n : ℕ) (hn : n ≠ 1) (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hopen : IsOpen D) (hconv : Convex ℝ D) (hbij : Set.BijOn f D D)
    (hseg : ∀ x ∈ D, ∀ y ∈ D, ∃ a b : Fin n → ℝ, f '' segment ℝ x y = segment ℝ a b) :
    ∃ P : (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin n → ℝ)),
      ∀ x ∈ D, ∃ a : ℝ, 0 < a ∧ P (1, x) = a • (1, f x) := by
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have h0 : n = 0 := by omega
    subst h0
    refine ⟨LinearEquiv.refl ℝ _, fun x _ => ⟨1, one_pos, ?_⟩⟩
    rw [one_smul, Subsingleton.elim (f x) x]
    rfl
  rcases D.eq_empty_or_nonempty with hD | hD
  · exact ⟨LinearEquiv.refl ℝ _, fun x hx => by simp [hD] at hx⟩
  obtain ⟨s, hsD, hind, hspan⟩ := hopen.exists_subset_affineIndependent_span_eq_top hD
  let Q : AffineBasis s ℝ (Fin n → ℝ) :=
    ⟨((↑) : s → Fin n → ℝ), hind, by rw [Subtype.range_coe]; exact hspan⟩
  haveI : Finite s := Q.finite
  haveI : Fintype s := Fintype.ofFinite s
  classical
  have hsub : ∀ x ∈ D, ∀ y ∈ D, f '' segment ℝ x y ⊆ segment ℝ (f x) (f y) :=
    fun x hx y hy => image_segment_subset hbij.injOn hconv hseg hx hy
  have hpre : ∀ i : s, ∃ p ∈ D, f p = Q i := fun i => hbij.surjOn (hsD i.2)
  choose p hpD hfp using hpre
  have hpind := preimage_indep hconv hsub Q p hpD hfp
  have hcard : Fintype.card s = finrank ℝ (Fin n → ℝ) + 1 := Q.card_eq_finrank_add_one
  let B : AffineBasis s ℝ (Fin n → ℝ) :=
    ⟨p, hpind, hpind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard⟩
  let C : Cfg (Fin n → ℝ) s :=
    { D := D, f := f, convex := hconv, inj := hbij.injOn, sub := hsub, Q := Q, B := B,
      BD := hpD, fB := hfp }
  exact C.core hopen (by rw [Module.finrank_fin_fun]; exact hge)

end OMA.S_mo_246936

namespace OMA.S_mo_246936

open Set Filter Topology

lemma cube_surj : Function.Surjective (fun x : ℝ => x ^ 3) := by
  intro y
  set c := |y| + 1 with hc
  have hc1 : 1 ≤ c := by have := abs_nonneg y; linarith
  have hcc : c ≤ c ^ 3 := by nlinarith [sq_nonneg c]
  have hmem : y ∈ Icc ((-c) ^ 3) (c ^ 3) := by
    constructor
    · have : (-c) ^ 3 = -(c ^ 3) := by ring
      rw [this]; linarith [neg_abs_le y]
    · linarith [le_abs_self y]
  obtain ⟨x, -, hx⟩ :=
    intermediate_value_Icc (by linarith : -c ≤ c) (continuous_pow 3).continuousOn hmem
  exact ⟨x, hx⟩

lemma cube_strictMono : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)

noncomputable def cubeIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) cube_strictMono cube_surj

noncomputable def cubeH : (Fin 1 → ℝ) ≃ₜ (Fin 1 → ℝ) :=
  Homeomorph.piCongrRight (fun _ : Fin 1 => cubeIso.toHomeomorph)

lemma cubeH_apply (x : Fin 1 → ℝ) (i : Fin 1) : cubeH x i = (x i) ^ 3 := rfl

lemma seg1 {x y z : Fin 1 → ℝ} : z ∈ segment ℝ x y ↔ z 0 ∈ segment ℝ (x 0) (y 0) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ha, hb, hab, by simp⟩
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    simpa using h

lemma cube_mem_uIcc {a b t : ℝ} : t ^ 3 ∈ uIcc (a ^ 3) (b ^ 3) ↔ t ∈ uIcc a b := by
  have key : ∀ u v : ℝ, u ^ 3 ≤ v ^ 3 ↔ u ≤ v := fun u v => cube_strictMono.le_iff_le
  simp only [Set.mem_uIcc, key]

lemma cubeH_segment (x y : Fin 1 → ℝ) :
    cubeH '' segment ℝ x y = segment ℝ (cubeH x) (cubeH y) := by
  ext w
  rw [cubeH.image_eq_preimage_symm, Set.mem_preimage, seg1, seg1, segment_eq_uIcc,
    segment_eq_uIcc, cubeH_apply, cubeH_apply]
  have hw : w 0 = (cubeH.symm w 0) ^ 3 := by
    rw [← cubeH_apply, Homeomorph.apply_symm_apply]
  rw [hw, cube_mem_uIcc]

lemma mem_ball1 (x : Fin 1 → ℝ) : x ∈ Metric.ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  constructor
  · intro h
    simpa using h 0
  · intro h i
    rw [Subsingleton.elim i 0]
    simpa using h

lemma cubeH_ball : cubeH '' Metric.ball 0 1 = Metric.ball 0 1 := by
  have key : ∀ x, cubeH x ∈ Metric.ball (0 : Fin 1 → ℝ) 1 ↔
      x ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
    intro x
    rw [mem_ball1, mem_ball1, cubeH_apply, abs_pow]
    exact pow_lt_one_iff_of_nonneg (abs_nonneg _) (by norm_num)
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).mpr hx
  · intro hw
    refine ⟨cubeH.symm w, (key _).mp ?_, by simp⟩
    simpa using hw

lemma cubeH_not_proj : ¬ ∃ P : (ℝ × (Fin 1 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 1 → ℝ)),
    ∀ x ∈ Metric.ball (0 : Fin 1 → ℝ) 1, ∃ a : ℝ, P (1, x) = a • (1, cubeH x) := by
  rintro ⟨P, hP⟩
  have key : ∀ t : ℝ, |t| < 1 →
      (P (1, 0)).2 0 + t * (P (0, fun _ => 1)).2 0 =
        ((P (1, 0)).1 + t * (P (0, fun _ => 1)).1) * t ^ 3 := by
    intro t ht
    have hx : (t • fun _ : Fin 1 => (1 : ℝ)) ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
      rw [mem_ball1]; simpa using ht
    obtain ⟨a, ha⟩ := hP _ hx
    have hsplit : ((1 : ℝ), t • fun _ : Fin 1 => (1 : ℝ)) =
        ((1 : ℝ), (0 : Fin 1 → ℝ)) + t • ((0 : ℝ), fun _ : Fin 1 => (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul] at ha
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg (fun p => p.2 0) ha
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one] at h1
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cubeH_apply, mul_one] at h2
    rw [h2, ← h1]
  have k0 := key 0 (by norm_num)
  have k1 := key (1 / 2) (by norm_num [abs_of_pos])
  have k2 := key (-1 / 2) (by norm_num [abs_of_neg])
  have k3 := key (1 / 4) (by norm_num [abs_of_pos])
  norm_num at k0 k1 k2 k3
  have hα : (P (1, 0)).1 = 0 := by linarith
  have hP10 : P (1, 0) = 0 := by
    ext i
    · exact hα
    · rw [Subsingleton.elim i 0]; simpa using k0
  have h := P.injective (hP10.trans (map_zero P).symm)
  have := congrArg Prod.fst h
  simp at this

theorem main_proof :
    (∀ n : ℕ, n ≠ 1 → ∀ (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ)),
      IsOpen D → Convex ℝ D → Set.BijOn f D D →
      (∀ x ∈ D, ∀ y ∈ D, ∃ a b : Fin n → ℝ, f '' segment ℝ x y = segment ℝ a b) →
      ∃ P : (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin n → ℝ)),
        ∀ x ∈ D, ∃ a : ℝ, 0 < a ∧ P (1, x) = a • (1, f x)) ∧
    (∃ h : (Fin 1 → ℝ) ≃ₜ (Fin 1 → ℝ),
      h '' Metric.ball 0 1 = Metric.ball 0 1 ∧
      (∀ x ∈ Metric.ball (0 : Fin 1 → ℝ) 1, ∀ y ∈ Metric.ball (0 : Fin 1 → ℝ) 1,
        h '' segment ℝ x y = segment ℝ (h x) (h y)) ∧
      ¬ ∃ P : (ℝ × (Fin 1 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 1 → ℝ)),
        ∀ x ∈ Metric.ball (0 : Fin 1 → ℝ) 1, ∃ a : ℝ, P (1, x) = a • (1, h x)) :=
  ⟨fun n hn D f ho hc hb hs => part_one n hn D f ho hc hb hs,
    ⟨cubeH, cubeH_ball, fun x _ y _ => cubeH_segment x y, cubeH_not_proj⟩⟩

end OMA.S_mo_246936

theorem OMA.solution : type_of% @OMA.S_mo_246936.main := OMA.S_mo_246936.main_proof
