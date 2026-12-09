import OMAStatements.S_mo_211501

namespace OMA.S_mo_211501

open Function Set Topology
open scoped commutatorElement

private def coordinates : ShiftGroup ≃ₜ ShiftBase × ShiftIndex where
  toFun g := (g.left, g.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private abbrev embed : ShiftBase →* ShiftGroup := SemidirectProduct.inl
private abbrev liftIndex : ShiftIndex →* ShiftGroup := SemidirectProduct.inr
private abbrev index : ShiftGroup →* ShiftIndex := SemidirectProduct.rightHom
private abbrev baseSubgroup : Subgroup ShiftGroup := embed.range

private theorem continuous_index : Continuous index :=
  continuous_snd.comp coordinates.continuous

private theorem continuous_embed : Continuous embed :=
  coordinates.symm.continuous.comp (continuous_id.prodMk continuous_const)

private theorem continuous_shift :
    Continuous (fun p : ShiftBase × ShiftIndex => shiftAction p.2 p.1) := by
  apply continuous_prod_of_discrete_right.mpr
  intro m
  exact continuous_pi fun i => continuous_apply (i + m.toAdd)

private theorem shiftTopologicalGroup : IsTopologicalGroup ShiftGroup where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have hleft : Continuous (fun g : ShiftGroup => g.left) := coordinates.continuous.fst
    have hright : Continuous (fun g : ShiftGroup => g.right) := coordinates.continuous.snd
    exact ((hleft.comp continuous_fst).mul
      (continuous_shift.comp
        ((hleft.comp continuous_snd).prodMk (hright.comp continuous_fst)))).prodMk
      ((hright.comp continuous_fst).mul (hright.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    exact (continuous_shift.comp
      ((continuous_fst.comp coordinates.continuous).inv.prodMk
        (continuous_snd.comp coordinates.continuous).inv)).prodMk
      (continuous_snd.comp coordinates.continuous).inv

private theorem base_eq_ker : baseSubgroup = index.ker := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro hg
    refine ⟨g.left, SemidirectProduct.ext rfl ?_⟩
    exact (MonoidHom.mem_ker.mp hg).symm

private theorem compact_generation :
    ∃ S : Set ShiftGroup, IsCompact S ∧ Subgroup.closure S = ⊤ := by
  let step : ShiftGroup := liftIndex (Multiplicative.ofAdd (1 : ℤ))
  let S : Set ShiftGroup := Set.range embed ∪ {step}
  refine ⟨S, (isCompact_range continuous_embed).union isCompact_singleton, ?_⟩
  apply top_unique
  intro g _
  have hleft : embed g.left ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)
  have hstep : step ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Or.inr (Set.mem_singleton _))
  have hright : liftIndex g.right ∈ Subgroup.closure S := by
    have hpow : step ^ g.right.toAdd = liftIndex g.right := by
      rw [show step = liftIndex (Multiplicative.ofAdd (1 : ℤ)) from rfl, ← map_zpow]
      congr 1
      change Multiplicative.ofAdd (g.right.toAdd * 1) = g.right
      simp
    rw [← hpow]
    exact (Subgroup.closure S).zpow_mem hstep _
  simpa using (Subgroup.closure S).mul_mem hleft hright

private abbrev Bit := Multiplicative (ZMod 2)

-- Solve the difference equation on one two-sided integer orbit.
private def integrate (b : ℤ → Bit) : ℤ → Bit
  | .ofNat n => n.rec 1 (fun j x => b (.ofNat j) * x)
  | .negSucc n => n.rec (b (-1))⁻¹ (fun j x => (b (.negSucc (j + 1)))⁻¹ * x)

private theorem integrate_succ (b : ℤ → Bit) (i : ℤ) :
    integrate b (i + 1) = b i * integrate b i := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change 1 = b (-1) * (b (-1))⁻¹
      simp
    | succ n =>
      change integrate b (.negSucc n) =
        b (.negSucc (n + 1)) * ((b (.negSucc (n + 1)))⁻¹ * integrate b (.negSucc n))
      simp

private theorem shift_difference_surjective {m : ShiftIndex} (hm : m ≠ 1) :
    Surjective (fun a : ShiftBase => shiftAction m a * a⁻¹) := by
  intro b
  let d : ℤ := m.toAdd
  have hd : d ≠ 0 := hm
  let a : ShiftBase := fun i => integrate (fun q => b (i % d + d * q)) (i / d)
  refine ⟨a, ?_⟩
  funext i
  change a (i + d) * (a i)⁻¹ = b i
  have hmod : (i + d) % d = i % d := Int.add_emod_right _ _
  have hdiv : (i + d) / d = i / d + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl d), Int.ediv_self hd]
  simp only [a, hmod, hdiv, integrate_succ, Int.emod_add_mul_ediv, mul_inv_cancel_right]

private theorem commutator_shift (g : ShiftGroup) (a : ShiftBase) :
    ⁅g, embed a⁆ = embed (shiftAction g.right a * a⁻¹) := by
  apply SemidirectProduct.ext
  · simp only [commutatorElement_def, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, mul_one, mul_inv_cancel, inv_one, map_one, MulAut.one_apply]
    have hc : shiftAction g.right (shiftAction g.right⁻¹ g.left⁻¹) = g.left⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [hc, mul_comm g.left (shiftAction g.right a),
      mul_assoc (shiftAction g.right a) g.left g.left⁻¹, mul_inv_cancel, mul_one]
  · simp [commutatorElement_def]

private theorem commutators_cover_base {g : ShiftGroup} (hg : index g ≠ 1) (a : ShiftBase) :
    ∃ b : ShiftBase, ⁅g, embed b⁆ = embed a := by
  obtain ⟨b, hb⟩ := shift_difference_surjective hg a
  exact ⟨b, (commutator_shift g b).trans (congrArg embed hb)⟩

private theorem base_le_of_nontrivial_index {N : Subgroup ShiftGroup} [hN : N.Normal]
    {g : ShiftGroup} (hg : g ∈ N) (hg' : index g ≠ 1) : baseSubgroup ≤ N := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := commutators_cover_base hg' a
  rw [← hb, commutatorElement_def]
  simpa only [mul_assoc] using N.mul_mem hg (hN.conj_mem g⁻¹ (N.inv_mem hg) (embed b))

private theorem nilpotentByCompact_quotient_of_base_le (N : Subgroup ShiftGroup) [N.Normal]
    (hN : baseSubgroup ≤ N) : NilpotentByCompact (ShiftGroup ⧸ N) := by
  let f := (QuotientGroup.mk' N).comp liftIndex
  have hf : Surjective f := by
    intro v
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N v
    have hk : QuotientGroup.mk' N (embed g.left) = 1 := by
      exact MonoidHom.mem_ker.mp (by
        rw [QuotientGroup.ker_mk']
        exact hN ⟨_, rfl⟩)
    refine ⟨g.right, ?_⟩
    change QuotientGroup.mk' N (liftIndex g.right) = QuotientGroup.mk' N g
    calc
      _ = 1 * QuotientGroup.mk' N (liftIndex g.right) := (one_mul _).symm
      _ = QuotientGroup.mk' N (embed g.left * liftIndex g.right) := by rw [map_mul, hk]
      _ = _ := congrArg _ (SemidirectProduct.inl_left_mul_inr_right g)
  have : Group.IsNilpotent (ShiftGroup ⧸ N) := Group.nilpotent_of_surjective f hf
  exact ⟨⊤, inferInstance, by simp, inferInstance, inferInstance⟩

private theorem exists_nontrivial_index {H : Type*} [Group H] [TopologicalSpace H]
    (p : H →* ShiftIndex) (hp : Continuous p) (hs : Surjective p)
    (L : Subgroup H) [L.Normal] [CompactSpace (H ⧸ L)] :
    ∃ x ∈ L, p x ≠ 1 := by
  classical
  by_contra! h
  let q := QuotientGroup.lift L p (fun x hx => MonoidHom.mem_ker.mpr (h x hx))
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk L).continuous_iff.mpr hp
  have hqs : Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hc := isCompact_range hq
  rw [hqs.range_eq] at hc
  exact Set.infinite_univ (isCompact_iff_finite.mp hc)

-- A surviving image of the base lies in every term of the lower central series.
private theorem not_nilpotentByCompact_of_surjective
    {H : Type*} [Group H] [TopologicalSpace H]
    (f : ShiftGroup →* H) (hf : Surjective f)
    (p : H →* ShiftIndex) (hp : Continuous p)
    (hpIndex : ∀ g, p (f g) = index g)
    (hbase : ∃ a : ShiftBase, f (embed a) ≠ 1) :
    ¬ NilpotentByCompact H := by
  rintro ⟨L, hL, _, hnL, hcompact⟩
  have hs : Surjective p := by
    intro z
    exact ⟨f (liftIndex z), hpIndex _⟩
  obtain ⟨x, hx, hpx⟩ := exists_nontrivial_index p hp hs L
  obtain ⟨g, rfl⟩ := hf x
  have hg : index g ≠ 1 := hpIndex g ▸ hpx
  have cover (a : ShiftBase) : ∃ b : ShiftBase, ⁅f g, f (embed b)⁆ = f (embed a) := by
    obtain ⟨b, hb⟩ := commutators_cover_base hg a
    exact ⟨b, (map_commutatorElement f _ _).symm.trans (congrArg f hb)⟩
  have hlower (n : ℕ) (a : ShiftBase) : f (embed a) ∈ L.lowerCentralSeries n := by
    induction n generalizing a with
    | zero =>
      obtain ⟨b, hb⟩ := cover a
      rw [Subgroup.lowerCentralSeries_zero, ← hb, commutatorElement_def]
      simpa only [mul_assoc] using
        L.mul_mem hx (hL.conj_mem _ (L.inv_mem hx) (f (embed b)))
    | succ n ih =>
      obtain ⟨b, hb⟩ := cover a
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm, ← hb]
      exact Subgroup.commutator_mem_commutator hx (ih b)
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries L).mp hnL
  obtain ⟨a, ha⟩ := hbase
  exact ha (Subgroup.mem_bot.mp (hn ▸ hlower n a))

private theorem quotient_counterexample (N : Subgroup ShiftGroup) [N.Normal]
    (hN : N < baseSubgroup) : ¬ NilpotentByCompact (ShiftGroup ⧸ N) := by
  let p := QuotientGroup.lift N index (base_eq_ker ▸ hN.le)
  have hp : Continuous p := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr continuous_index
  apply not_nilpotentByCompact_of_surjective (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) p hp (fun _ => rfl)
  by_contra! h
  apply not_le_of_gt hN
  rintro _ ⟨a, rfl⟩
  have hk : embed a ∈ (QuotientGroup.mk' N).ker := MonoidHom.mem_ker.mpr (h a)
  rwa [QuotientGroup.ker_mk'] at hk

private theorem kernel_lt_base (N : Subgroup ShiftGroup) [N.Normal]
    (h : ¬ NilpotentByCompact (ShiftGroup ⧸ N)) : N < baseSubgroup := by
  have hnot : ¬ baseSubgroup ≤ N := fun hN => h (nilpotentByCompact_quotient_of_base_le N hN)
  refine lt_of_le_not_ge ?_ hnot
  intro g hg
  rw [base_eq_ker, MonoidHom.mem_ker]
  exact not_not.mp (fun hidx => hnot (base_le_of_nontrivial_index hg hidx))

private def periodicEmbedding (m : ℕ) : (ZMod m → Bit) →* ShiftGroup where
  toFun a := embed (fun i => a (i : ZMod m))
  map_one' := by
    change embed (1 : ShiftBase) = 1
    exact map_one embed
  map_mul' a b := by
    let a' : ShiftBase := fun i => a (i : ZMod m)
    let b' : ShiftBase := fun i => b (i : ZMod m)
    change embed (a' * b') = embed a' * embed b'
    exact map_mul embed a' b'

private abbrev periodic (m : ℕ) : Subgroup ShiftGroup := (periodicEmbedding m).range

private theorem periodic_le_base (m : ℕ) : periodic m ≤ baseSubgroup := by
  rintro _ ⟨a, rfl⟩
  exact ⟨_, rfl⟩

private theorem conjugate_base (g : ShiftGroup) (a : ShiftBase) :
    g * embed a * g⁻¹ = embed (shiftAction g.right a) := by
  calc
    _ = ⁅g, embed a⁆ * embed a := by simp [commutatorElement_def, mul_assoc]
    _ = _ := by rw [commutator_shift, ← map_mul]; simp

private theorem periodic_normal (m : ℕ) : (periodic m).Normal := by
  constructor
  rintro _ ⟨a, rfl⟩ g
  refine ⟨fun j => a (j + (g.right.toAdd : ZMod m)), ?_⟩
  change embed (fun i => a ((i : ZMod m) + (g.right.toAdd : ZMod m))) =
    g * embed (fun i => a (i : ZMod m)) * g⁻¹
  rw [conjugate_base]
  congr 1
  funext i
  change a ((i : ZMod m) + (g.right.toAdd : ZMod m)) = a ((i + g.right.toAdd : ℤ) : ZMod m)
  rw [Int.cast_add]

private theorem conjugate_periodic (m : ℕ) {x : ShiftGroup} (hx : x ∈ periodic m) :
    liftIndex (Multiplicative.ofAdd (m : ℤ)) * x *
      (liftIndex (Multiplicative.ofAdd (m : ℤ)))⁻¹ = x := by
  obtain ⟨a, rfl⟩ := hx
  change liftIndex (Multiplicative.ofAdd (m : ℤ)) * embed (fun i => a (i : ZMod m)) *
    (liftIndex (Multiplicative.ofAdd (m : ℤ)))⁻¹ = embed (fun i => a (i : ZMod m))
  rw [conjugate_base]
  apply congrArg embed
  funext i
  change a ((i + (m : ℤ) : ℤ) : ZMod m) = a (i : ZMod m)
  simp

-- A sufficiently long period reproduces a sequence on any given finite window.
private theorem exists_periodic_outside (N : Subgroup ShiftGroup)
    (hc : IsClosed (N : Set ShiftGroup)) (hN : N < baseSubgroup) :
    ∃ m : ℕ, 0 < m ∧ ¬ periodic m ≤ N := by
  classical
  by_contra! h
  apply (not_le_of_gt hN)
  rintro _ ⟨a, rfl⟩
  by_contra ha
  let U : Set ShiftBase := embed ⁻¹' (N : Set ShiftGroup)ᶜ
  have hU : IsOpen U := hc.isOpen_compl.preimage continuous_embed
  obtain ⟨I, v, hv, hsub⟩ := isOpen_pi_iff.mp hU a ha
  let d : ℕ := I.sup Int.natAbs
  let m : ℕ := 2 * d + 1
  have hm : 0 < m := by dsimp [m]; omega
  let b : ZMod m → Bit := fun j => a (((j + (d : ZMod m)).val : ℤ) - d)
  let f : ShiftBase := fun i => b (i : ZMod m)
  have hf : f ∈ U := hsub (by
    intro i hi
    have hd : i.natAbs ≤ d := Finset.le_sup hi
    have hd' : - (d : ℤ) ≤ i ∧ i ≤ d := by omega
    have : NeZero m := ⟨hm.ne'⟩
    have hi' : f i = a i := by
      change a ((((i : ZMod m) + (d : ZMod m)).val : ℤ) - d) = a i
      have hcast : ((i + (d : ℤ) : ℤ) : ZMod m) = (i : ZMod m) + (d : ZMod m) := by
        simp
      rw [← hcast, ZMod.val_intCast,
        Int.emod_eq_of_lt (by omega) (by dsimp [m]; omega)]
      congr 1
      omega
    rw [hi']
    exact (hv i hi).2)
  exact hf (h m hm ⟨b, rfl⟩)

private theorem closed_sup_periodic [IsTopologicalGroup ShiftGroup]
    (N : Subgroup ShiftGroup) (hc : IsClosed (N : Set ShiftGroup))
    (m : ℕ) (hm : 0 < m) :
    IsClosed ((N ⊔ periodic m : Subgroup ShiftGroup) : Set ShiftGroup) := by
  have : (periodic m).Normal := periodic_normal m
  have : NeZero m := ⟨hm.ne'⟩
  have hP : (periodic m : Set ShiftGroup).Finite := Set.finite_range (periodicEmbedding m)
  have hset : ((N ⊔ periodic m : Subgroup ShiftGroup) : Set ShiftGroup) =
      ⋃ p ∈ (periodic m : Set ShiftGroup), (fun x => x * p) '' (N : Set ShiftGroup) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, Subgroup.mem_sup_of_normal_right]
    constructor
    · rintro ⟨n, hn, p, hp, rfl⟩
      exact ⟨p, hp, n, hn, rfl⟩
    · rintro ⟨p, hp, n, hn, rfl⟩
      exact ⟨n, hn, p, hp, rfl⟩
  rw [hset]
  exact hP.isClosed_biUnion (fun p _ => (Homeomorph.mulRight p).isClosed_image.mpr hc)

-- Shifting by the chosen period centralizes the finite subgroup.
private theorem sup_periodic_lt_base (N : Subgroup ShiftGroup) [hNormal : N.Normal]
    (hN : N < baseSubgroup) (m : ℕ) (hm : 0 < m) :
    N ⊔ periodic m < baseSubgroup := by
  have : (periodic m).Normal := periodic_normal m
  refine lt_of_le_not_ge (sup_le hN.le (periodic_le_base m)) ?_
  intro he
  apply not_le_of_gt hN
  let t := liftIndex (Multiplicative.ofAdd (m : ℤ))
  have ht : index t ≠ 1 := by
    intro hz
    have : (m : ℤ) = 0 := congrArg Multiplicative.toAdd hz
    omega
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := commutators_cover_base ht a
  obtain ⟨n, hn, p, hp, hnp⟩ := Subgroup.mem_sup_of_normal_right.mp (he ⟨b, rfl⟩)
  have hcomm : ⁅t, n * p⁆ = ⁅t, n⁆ := by
    calc
      _ = (t * n * t⁻¹) * (t * p * t⁻¹) * (n * p)⁻¹ := by
        simp only [commutatorElement_def]
        group
      _ = _ := by
        rw [show t * p * t⁻¹ = p from conjugate_periodic m hp]
        simp only [commutatorElement_def]
        group
  rw [← hb, ← hnp, hcomm, commutatorElement_def]
  exact N.mul_mem (hNormal.conj_mem n hn t) (N.inv_mem hn)

private theorem shift_counterexample : ¬ NilpotentByCompact ShiftGroup := by
  apply not_nilpotentByCompact_of_surjective (MonoidHom.id ShiftGroup)
    surjective_id index continuous_index (fun _ => rfl)
  refine ⟨fun _ => Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
  intro h
  have he := congrArg (fun g : ShiftGroup => (g.left 0).toAdd) h
  change (1 : ZMod 2) = 0 at he
  exact one_ne_zero he

end OMA.S_mo_211501

open OMA.S_mo_211501 in
theorem OMA.solution : type_of% @OMA.S_mo_211501.main := by
  have : IsTopologicalGroup ShiftGroup := shiftTopologicalGroup
  refine ⟨coordinates.symm.t2Space, coordinates.locallyCompactSpace_iff.mpr inferInstance,
    shiftTopologicalGroup, compact_generation, shift_counterexample, ?_⟩
  intro N hnorm hclosed hbad
  have hN := kernel_lt_base N hbad
  obtain ⟨m, hm, hperiod⟩ := exists_periodic_outside N hclosed hN
  have : (periodic m).Normal := periodic_normal m
  have hM : (N ⊔ periodic m).Normal := Subgroup.sup_normal N (periodic m)
  refine ⟨N ⊔ periodic m, hM, closed_sup_periodic N hclosed m hm, ?_,
    quotient_counterexample _ (sup_periodic_lt_base N hN m hm)⟩
  exact lt_of_le_not_ge le_sup_left (fun hle => hperiod (le_sup_right.trans hle))
