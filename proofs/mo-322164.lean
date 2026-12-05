import OMAStatements.S_mo_322164

open OMA.S_mo_322164 IsLocalRing

private def vp {K : Type*} [Field K] (A : ValuationSubring K) : Pair K :=
  ⟨A.toSubring,maximalIdeal A,inferInstance⟩

private lemma chain {K : Type*} [Field K] {x y z : Pair K} (h : x.le y) (k : y.le z) : x.le z := by
  obtain ⟨h,hh⟩ := h
  obtain ⟨k,hk⟩ := k
  refine ⟨h.trans k,?_⟩
  rw [← hh,← hk,Ideal.comap_comap]
  rfl

private lemma extend_pair {K : Type*} [Field K] (x : Pair K) : ∃ A : ValuationSubring K, x.le (vp A) := by
  letI := x.isPrime
  let S := LocalSubring.ofPrime x.R x.p
  obtain ⟨A,h,hl⟩ := S.exists_le_valuationSubring
  have hj := LocalSubring.le_ofPrime x.R x.p
  refine ⟨A,hj.trans h,?_⟩
  letI : IsLocalHom (Subring.inclusion h) := hl
  have h₁ := maximalIdeal_comap (Subring.inclusion h)
  have h₂ := IsLocalization.AtPrime.under_maximalIdeal S.toSubring x.p
  change (maximalIdeal A).comap (Subring.inclusion (hj.trans h)) = x.p
  change ((maximalIdeal A).comap (Subring.inclusion h)).comap (Subring.inclusion hj) = x.p
  exact (congrArg (Ideal.comap (Subring.inclusion hj)) h₁).trans h₂

private lemma vp_compare {K : Type*} [Field K] (A B : ValuationSubring K) :
    (vp A).le (vp B) ↔ A.toLocalSubring ≤ B.toLocalSubring := by
  letI : IsLocalRing A.toSubring := A.toLocalSubring.isLocalRing
  letI : IsLocalRing B.toSubring := B.toLocalSubring.isLocalRing
  change (∃ h : A.toSubring ≤ B.toSubring, (maximalIdeal B).comap (Subring.inclusion h) = maximalIdeal A) ↔
    ∃ h : A.toSubring ≤ B.toSubring, IsLocalHom (Subring.inclusion h)
  constructor <;> rintro ⟨h,hh⟩ <;> refine ⟨h,?_⟩
  · exact ((local_hom_TFAE (Subring.inclusion h)).out 4 0).mp hh
  · letI := hh
    exact maximalIdeal_comap _

theorem OMA.solution : type_of% @OMA.S_mo_322164.main := by
  intro K _ x
  constructor
  · intro h
    obtain ⟨A,hA⟩ := extend_pair x
    obtain ⟨k,_⟩ := h _ hA
    obtain ⟨j,hj⟩ := hA
    refine ⟨A,le_antisymm k j,fun r => ?_⟩
    rw [← hj]
    exact A.coe_mem_nonunits_iff.symm
  · rintro ⟨A,hA,hp⟩
    have he : x = vp A := by
      cases x with
      | mk R p hi =>
        dsimp at hA hp
        subst R
        have hh : p = maximalIdeal A := Ideal.ext fun r => (hp r).trans A.coe_mem_nonunits_iff
        subst p
        rfl
    subst x
    intro y hy
    obtain ⟨B,hB⟩ := extend_pair y
    have hAB := (vp_compare A B).mp (chain hy hB)
    exact chain hB ((vp_compare B A).mpr (A.isMax_toLocalSubring hAB))

