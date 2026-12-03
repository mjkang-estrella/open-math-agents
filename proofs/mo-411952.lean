import OMAStatements.S_mo_411952
open Set IntermediateField OMA.S_mo_411952
namespace AbelApprox
variable {k Ω : Type} [NormedField k] [NormedField Ω] [NormedAlgebra k Ω]

private lemma base (a : k) : algebraMap k Ω a ∈ abelianLocus k Ω :=
  ⟨⊥,inferInstance,(⊥ : IntermediateField k Ω).algebraMap_mem a⟩

private lemma bound_nonneg (K : IntermediateField k Ω) {A : Set Ω} {r : ℝ}
    (h : r ∈ radii K A) : 0 ≤ r := by
  obtain ⟨y,_,hy⟩ := h 0 K.zero_mem
  exact (norm_nonneg _).trans hy

private lemma exact_iff {A : Set Ω} {x : Ω} (hx : x ∈ closure A) {y : Ω} :
    closest A x y ↔ y ∈ A ∧ x=y := by
  constructor
  · rintro ⟨hy,h⟩
    refine ⟨hy,?_⟩
    by_contra hne
    obtain ⟨b,hb,he⟩ := Metric.mem_closure_iff.mp hx _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    exact (not_lt_of_ge (h b hb)) (by simpa [dist_eq_norm] using he)
  · rintro ⟨hy,rfl⟩
    exact ⟨hy,by simp⟩

private lemma dense_of_bound (K : IntermediateField k Ω) {r : ℝ}
    (h : r ∈ radii K (abelianLocus k Ω)) {c : k} (hc : 1 < ‖c‖) :
    (K : Set Ω) ⊆ closure (abelianLocus k Ω) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r / ε) hc
  let q := algebraMap k Ω (c^n)
  have hq : ‖q‖=‖c‖^n := by simp [q,norm_algebraMap']
  have hq' : 0<‖q‖ := by rw [hq]; positivity
  have hnq : q ≠ 0 := norm_pos_iff.mp hq'
  obtain ⟨y,⟨A,hA,hy⟩,hxy⟩ := h (q*x) (K.mul_mem (K.algebraMap_mem _) hx)
  refine ⟨y/q,⟨A,hA,A.div_mem hy (A.algebraMap_mem _)⟩,?_⟩
  rw [dist_eq_norm,show x-y/q=(q*x-y)/q by field_simp, norm_div, div_lt_iff₀ hq']
  exact hxy.trans_lt (by rw [hq,mul_comm]; exact (div_lt_iff₀ hε).mp hn)

private lemma trivial_le [IsAlgClosure k Ω] (h : ∀ c : k, ‖c‖≤1) (x : Ω) : ‖x‖ ≤ 1 := by
  classical
  let E := k⟮x⟯
  have : FiniteDimensional k E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let b := Module.finBasis k E
  have bound (z : E) : ‖(z : Ω)‖ ≤ ∑ i, ‖(b i : Ω)‖ := by
    calc
      _ = ‖∑ i, algebraMap k Ω (b.repr z i) * (b i : Ω)‖ := by
        congr 1
        simpa [Algebra.smul_def] using congrArg (fun w : E => (w : Ω)) (b.sum_repr z).symm
      _ ≤ ∑ i, ‖algebraMap k Ω (b.repr z i) * (b i : Ω)‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul,norm_algebraMap']
        exact mul_le_of_le_one_left (norm_nonneg _) (h _)
  by_contra! hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (∑ i, ‖(b i : Ω)‖) hx
  exact (not_lt_of_ge (bound ((AdjoinSimple.gen k x)^n))) (by simpa using hn)

private lemma trivial_eq [IsAlgClosure k Ω] (h : ∀ c : k, ‖c‖≤1) {x : Ω}
    (hx : x ≠ 0) : ‖x‖=1 := by
  apply le_antisymm (trivial_le h x)
  have H := trivial_le h x⁻¹
  rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr hx)] at H
  exact H

private lemma classification [IsAlgClosure k Ω] (K : IntermediateField k Ω) (r : ℝ) :
    r ∈ radii K (abelianLocus k Ω) ↔
      ((K : Set Ω) ⊆ abelianLocus k Ω ∧ 0 ≤ r) ∨
      ((∃ c : k, 1 < ‖c‖) ∧ (K : Set Ω) ⊆ closure (abelianLocus k Ω) ∧ 0 < r) ∨
      ((∀ c : k, ‖c‖ ≤ 1) ∧ 1 ≤ r) := by
  constructor
  · intro H
    have hr := bound_nonneg K H
    by_cases hK : (K : Set Ω) ⊆ abelianLocus k Ω
    · exact Or.inl ⟨hK,hr⟩
    obtain ⟨x,hx,hxa⟩ := Set.not_subset.mp hK
    obtain ⟨y,hy,hd⟩ := H x hx
    have hxy : x-y ≠ 0 := sub_ne_zero.mpr (fun he => hxa (he ▸ hy))
    by_cases hc : ∃ c : k, 1 < ‖c‖
    · obtain ⟨c,hc⟩ := hc
      exact Or.inr (Or.inl ⟨⟨c,hc⟩,dense_of_bound K H hc,(norm_pos_iff.mpr hxy).trans_le hd⟩)
    · push Not at hc
      exact Or.inr (Or.inr ⟨hc, trivial_eq hc hxy ▸ hd⟩)
  · rintro (⟨h,hr⟩|⟨_,h,hr⟩|⟨h,hr⟩) x hx
    · exact ⟨x,h hx,by simpa⟩
    · obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp (h hx) r hr
      exact ⟨y,hy,by simpa [dist_eq_norm] using he.le⟩
    · exact ⟨0,by simpa using (base (Ω := Ω) (0:k)),(trivial_le h _).trans hr⟩

private lemma krasner_closed {F C : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [IsUltrametricDist F] [CharZero F] [NormedField C] [NormedAlgebra F C] [IsAlgClosure F C] :
    IsClosed (abelianLocus F C) := by
  classical
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed F
  apply isClosed_of_closure_subset
  intro x hx
  let S := (minpoly F x).rootSet C \ {x}
  have hS : IsClosed S := ((minpoly F x).rootSet_finite C).subset (Set.sdiff_subset : S ⊆ _) |>.isClosed
  have hxS : x ∈ Sᶜ := fun h => h.2 rfl
  obtain ⟨r,hr,hrS⟩ := Metric.isOpen_iff.mp hS.isOpen_compl x hxS
  obtain ⟨y,⟨B,hB,hy⟩,hxy⟩ := Metric.mem_closure_iff.mp hx r hr
  have H : x ∈ F⟮y⟯ := by
    apply IsKrasner.krasner (Algebra.IsSeparable.isSeparable F x) (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral y)
    intro z hconj hne
    have hz : z ∈ S := ⟨(isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x)).mp hconj,
      fun h => hne h.symm⟩
    have hh : r ≤ dist x z := by
      by_contra! h
      exact hrS (show z ∈ Metric.ball x r by simpa [dist_comm] using h) hz
    simpa [dist_eq_norm] using hxy.trans_le hh
  exact ⟨B,hB,(adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy)) H⟩

private lemma padicCase {F C : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [IsUltrametricDist F] [CharZero F] [NormedField C] [NormedAlgebra F C] [IsAlgClosure F C]
    (K : IntermediateField F C) (r : ℝ) :
    r ∈ radii K (abelianLocus F C) ↔ (K : Set C) ⊆ abelianLocus F C ∧ 0 ≤ r := by
  rw [classification, (krasner_closed (F := F) (C := C)).closure_eq]
  obtain ⟨t,ht⟩ := NontriviallyNormedField.non_trivial (α := F)
  grind

private lemma cousin_le (K A : IntermediateField k Ω) : cousinField K A ≤ A := by
  apply adjoin_le_iff.mpr
  rintro y ⟨_,_,hy⟩
  exact hy.1

private lemma meet_le (K A : IntermediateField k Ω) : K ⊓ A ≤ cousinField K A := by
  intro x hx
  exact subset_adjoin k _ ⟨x,hx.1,hx.2,by simp⟩

private lemma cousins [IsUltrametricDist Ω] [IsAlgClosure k Ω] (K A : IntermediateField k Ω) :
    (cousinField K A = K ⊓ A ∨ cousinField K A = A) ∧
    ((∃ x ∈ K, x ∉ A ∧ ∃ y, closest (A : Set Ω) x y) → cousinField K A = A) := by
  classical
  let E := cousinField K A
  have admits (x y : Ω) (hx : x ∈ K) (hy : closest (A : Set Ω) x y) : y ∈ E :=
    subset_adjoin k _ ⟨x,hx,hy⟩
  have full (H : ∃ x ∈ K, x ∉ A ∧ ∃ y, closest (A : Set Ω) x y) : E=A := by
    obtain ⟨x,hx,hn,y,hy⟩ := H
    apply le_antisymm (cousin_le K A)
    intro b hb
    have hxy : x-y ≠ 0 := sub_ne_zero.mpr (fun he => hn (he ▸ hy.1))
    obtain ⟨q,hq,hsmall⟩ : ∃ q : k, q ≠ 0 ∧ ‖algebraMap k Ω q * b‖ ≤ ‖x-y‖ := by
      by_cases ht : ∃ t : k, 1<‖t‖
      · obtain ⟨t,ht⟩ := ht
        have ht' : t ≠ 0 := by intro he; norm_num [he] at ht
        obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖b‖/‖x-y‖) ht
        refine ⟨(t^n)⁻¹,inv_ne_zero (pow_ne_zero _ ht'),?_⟩
        rw [norm_mul,norm_algebraMap',norm_inv,norm_pow,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
        exact le_of_lt (by simpa [mul_comm] using (div_lt_iff₀ (norm_pos_iff.mpr hxy)).mp hn)
      · push Not at ht
        exact ⟨1,one_ne_zero,by simpa [trivial_eq ht hxy] using trivial_le ht b⟩
    let w := algebraMap k Ω q*b
    have hw : w ∈ A := A.mul_mem (A.algebraMap_mem _) hb
    have hnew : closest (A : Set Ω) x (y+w) := by
      refine ⟨A.add_mem hy.1 hw,fun b' hb' => le_trans ?_ (hy.2 b' hb')⟩
      calc
        ‖x-(y+w)‖ = ‖(x-y)+(-w)‖ := by congr 1; ring
        _ ≤ max ‖x-y‖ ‖-w‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = _ := by rw [norm_neg]; exact max_eq_left hsmall
    have hwE : w ∈ E := by simpa using E.sub_mem (admits x (y+w) hx hnew) (admits x y hx hy)
    have he := E.div_mem hwE (E.algebraMap_mem q)
    have hq' : algebraMap k Ω q ≠ 0 := by simpa using (algebraMap k Ω).injective.ne hq
    simpa only [w,mul_div_cancel_left₀ _ hq'] using he
  refine ⟨?_,full⟩
  by_cases H : ∃ x ∈ K, x ∉ A ∧ ∃ y, closest (A : Set Ω) x y
  · exact Or.inr (full H)
  · apply Or.inl
    apply le_antisymm _ (meet_le K A)
    apply adjoin_le_iff.mpr
    rintro y ⟨x,hx,hy⟩
    have hA : x ∈ A := by by_contra h; exact H ⟨x,hx,h,y,hy⟩
    have he := (exact_iff (subset_closure hA)).mp hy
    exact ⟨he.2 ▸ hx,hy.1⟩

private lemma arch_case {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    (K A : IntermediateField F ℂ) (hA : (A : Set ℂ) = abelianLocus F ℂ) :
    (∀ r : ℝ, r ∈ radii (K : Set ℂ) (A : Set ℂ) ↔ 0<r ∨ (K ≤ A ∧ 0≤r)) ∧ cousinField K A = K ⊓ A := by
  classical
  have hI : Complex.I ∈ A := by
    change Complex.I ∈ (A : Set ℂ)
    rw [hA]
    by_cases hb : Complex.I ∈ (⊥ : IntermediateField F ℂ)
    · exact ⟨⊥,inferInstance,hb⟩
    let P : Polynomial F := Polynomial.X^2-Polynomial.C (-1)
    have hp : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
    have he : Polynomial.aeval Complex.I P = 0 := by simp [P,Complex.I_sq]
    have hi : IsIntegral F Complex.I := ⟨P,hp,he⟩
    let B := F⟮Complex.I⟯
    have : FiniteDimensional F B := adjoin.finiteDimensional hi
    have hn : Module.finrank F B ≤ 2 := by
      rw [show Module.finrank F B = _ from adjoin.finrank hi]
      simpa only [P,Polynomial.natDegree_X_pow_sub_C] using Polynomial.natDegree_le_of_dvd (minpoly.dvd F Complex.I he) hp.ne_zero
    have hpos := Module.finrank_pos (R := F) (M := B)
    have hne : Module.finrank F B ≠ 1 := fun h => hb (finrank_adjoin_simple_eq_one_iff.mp h)
    have : Algebra.IsQuadraticExtension F B := ⟨by omega⟩
    exact ⟨B,IsAbelianGalois.of_isCyclic F B,mem_adjoin_simple_self F _⟩
  have hd (x : ℂ) : x ∈ closure (A : Set ℂ) := by
    let D := A.toSubfield.topologicalClosure
    change x ∈ D
    obtain h|h := Complex.subfield_eq_of_closed A.toSubfield.isClosed_topologicalClosure
    · have hi : Complex.I ∈ D := A.toSubfield.le_topologicalClosure hI
      change Complex.I ∈ A.toSubfield.topologicalClosure at hi
      rw [h] at hi
      obtain ⟨a,ha⟩ := hi
      have hfalse := congrArg Complex.im ha
      norm_num at hfalse
    · change x ∈ A.toSubfield.topologicalClosure
      simp [h]
  constructor
  · intro r
    constructor
    · intro H
      have hr : 0 ≤ r := by obtain ⟨y,_,hy⟩ := H 0 K.zero_mem; exact (norm_nonneg _).trans hy
      rcases hr.eq_or_lt with hr|hr
      · refine Or.inr ⟨?_,hr.le⟩
        intro x hx
        obtain ⟨y,hy,he⟩ := H x hx
        have eq := sub_eq_zero.mp (norm_le_zero_iff.mp (hr ▸ he))
        exact eq ▸ hy
      · exact Or.inl hr
    · rintro (hr|⟨h,hr⟩) x hx
      · obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp (hd x) r hr
        exact ⟨y,hy,by simpa [dist_eq_norm] using he.le⟩
      · exact ⟨x,h hx,by simpa⟩
  · apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro y ⟨x,hx,hy⟩
      have H := (exact_iff (hd x)).mp hy
      exact ⟨H.2 ▸ hx, H.1⟩
    · intro y hy
      exact subset_adjoin F _ ⟨y,hy.1,hy.2,by simp⟩

private lemma real_case :
    let z : ℂ := cubeRoot
    let K := adjoin ℚ {z}
    FiniteDimensional ℚ K ∧ radii K (abelianLocus ℚ ℂ) = Ioi 0 ∧
      ¬ ∃ y, closest (abelianLocus ℚ ℂ) z y := by
  let z : ℂ := cubeRoot
  let K := adjoin ℚ {z}
  let v := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hreal : K ≤ v.fieldRange := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨cubeRoot,rfl⟩)
  have hpow : cubeRoot^3=2 := by
    rw [cubeRoot, ← Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ))]
    norm_num
  have hz : z^3=2 := by dsimp [z]; exact_mod_cast hpow
  have hi : IsIntegral ℚ z := by
    refine ⟨Polynomial.X^3-Polynomial.C 2, Polynomial.monic_X_pow_sub_C _ (by decide),?_⟩
    simp [hz]
  have hfin : FiniteDimensional ℚ K := adjoin.finiteDimensional hi
  have hgen : z ∈ K := mem_adjoin_simple_self ℚ _
  have hnot : z ∉ abelianLocus ℚ ℂ := by
    rintro ⟨B,hB,hzB⟩
    have hKB : K ≤ B := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hzB)
    have : IsAbelianGalois ℚ K := IsAbelianGalois.of_algHom (inclusion hKB)
    let g : K := ⟨z,hgen⟩
    have hg : g^3=2 := Subtype.ext hz
    have hf (f : K ≃ₐ[ℚ] K) : f g = g := by
      obtain ⟨a,ha⟩ := hreal (f g).2
      change (a:ℂ) = (f g : ℂ) at ha
      have he : (f g)^3=2 := by rw [←map_pow,hg]; exact map_natCast f 2
      have he' : ((f g : K) : ℂ)^3=2 := congrArg (fun t : K => (t:ℂ)) he
      rw [←ha] at he'
      have ha3 : a^3=2 := by exact_mod_cast he'
      have Har : a=cubeRoot := (Odd.pow_injective (by decide : Odd 3)) (ha3.trans hpow.symm)
      exact Subtype.ext (ha.symm.trans (by rw [Har]))
    obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed g).mpr hf
    have eqc := congrArg (fun a : K => (a:ℂ)) hq
    change (q:ℂ)=(cubeRoot:ℂ) at eqc
    have hirr : Irrational cubeRoot := by unfold cubeRoot; norm_num
    exact hirr ⟨q,by exact_mod_cast eqc⟩
  have hd : (K : Set ℂ) ⊆ closure (abelianLocus ℚ ℂ) := by
    intro x hx
    obtain ⟨a,ha⟩ := hreal hx
    change (a:ℂ)=x at ha
    rw [←ha,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < a+ε by linarith)
    refine ⟨q,base (Ω := ℂ) q,?_⟩
    rw [← Complex.ofReal_ratCast,dist_eq_norm, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith
  refine ⟨hfin,?_,?_⟩
  · ext r
    constructor
    · intro H
      obtain ⟨y,hy,hh⟩ := H z hgen
      exact (norm_pos_iff.mpr (sub_ne_zero.mpr (fun (he : z=y) => hnot (he ▸ hy)))).trans_le hh
    · intro hr x hx
      obtain ⟨y,hy,hh⟩ := Metric.mem_closure_iff.mp (hd hx) r hr
      exact ⟨y,hy,by simpa [dist_eq_norm] using hh.le⟩
  · rintro ⟨y,hy⟩
    obtain ⟨h,he⟩ := (exact_iff (hd hgen)).mp hy
    exact hnot (he ▸ h)

end AbelApprox

theorem OMA.solution : type_of% @OMA.S_mo_411952.main := by
  exact ⟨fun _ _ _ _ _ _ K _ => AbelApprox.classification K,
    fun _ _ _ _ _ _ _ _ _ K _ => AbelApprox.padicCase K,
    fun _ _ _ _ _ _ _ K A _ _ => AbelApprox.cousins K A,
    fun _ _ _ _ K A _ h => AbelApprox.arch_case K A h, AbelApprox.real_case⟩

