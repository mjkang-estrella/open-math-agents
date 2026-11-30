import OMAStatements.S_mo_156254

namespace OMA.X_mo_156254

open MvPolynomial

theorem key {n : ℕ} (K : Type*) [Field K] [IsAlgClosed K] [Algebra ℚ K] [Algebra K ℂ]
    [IsScalarTower ℚ K ℂ]
    (S : Finset (MvPolynomial (Fin n) ℚ)) (f : MvPolynomial (Fin n) ℂ)
    (hf : ∀ xK : Fin n → K, (∀ p ∈ S, aeval xK p = 0) → eval (algebraMap K ℂ ∘ xK) f = 0)
    (x : Fin n → ℂ) (hx : ∀ p ∈ S, aeval x p = 0) : eval x f = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K ℂ
  let T : Finset _ := f.support.biUnion (fun m => (b.repr (f.coeff m)).support)
  let g : _ → MvPolynomial (Fin n) K := fun j =>
    ∑ m ∈ f.support, monomial m (b.repr (f.coeff m) j)
  have hid : ∀ y : Fin n → ℂ, eval y f = ∑ j ∈ T, aeval y (g j) * b j := by
    intro y
    conv_lhs => rw [f.as_sum]
    simp only [g, map_sum, eval_monomial, aeval_monomial, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hc : f.coeff m = ∑ j ∈ T, b.repr (f.coeff m) j • b j := by
      have := b.linearCombination_repr (f.coeff m)
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (?_ : (b.repr (f.coeff m)).support ⊆ T)] at this
      · exact this.symm
      · intro j _; simp
      · intro j hj; exact Finset.mem_biUnion.mpr ⟨m, hm, hj⟩
    conv_lhs => rw [hc]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def]; ring
  have hvan : ∀ j ∈ T, ∀ xK : Fin n → K, (∀ p ∈ S, aeval xK p = 0) → eval xK (g j) = 0 := by
    intro j hj xK hxK
    have h0 := hf xK hxK
    rw [hid] at h0
    refine (linearIndependent_iff'.mp b.linearIndependent) T (fun j => eval xK (g j)) ?_ j hj
    rw [← h0]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def, aeval_algebraMap_apply]
    rfl
  let I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span ((S.image (map (algebraMap ℚ K)) : Finset _) : Set (MvPolynomial (Fin n) K))
  have hrad : ∀ j ∈ T, g j ∈ I.radical := by
    intro j hj
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    intro xK hxK
    rw [mem_zeroLocus_iff] at hxK
    have hS : ∀ p ∈ S, aeval xK p = 0 := by
      intro p hp
      have := hxK (map (algebraMap ℚ K) p)
        (Ideal.subset_span (by simp only [Finset.coe_image]; exact ⟨p, hp, rfl⟩))
      rwa [aeval_map_algebraMap] at this
    exact hvan j hj xK hS
  have hzero : ∀ j ∈ T, aeval x (g j) = 0 := by
    intro j hj
    obtain ⟨r, hr⟩ := hrad j hj
    have hI : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ).toRingHom := by
      rw [Ideal.span_le]
      intro q hq
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_map_algebraMap, hx p hp]
    have := hI hr
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at this
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp at this
    · exact (pow_eq_zero_iff hr0.ne').mp this
  rw [hid x]
  exact Finset.sum_eq_zero (fun j hj => by rw [hzero j hj, zero_mul])

end OMA.X_mo_156254

open MvPolynomial OMA.X_mo_156254 in
theorem OMA.solution : type_of% @OMA.S_mo_156254.main := by
  intro n S f hf x hx
  have : IsAlgClosed (algebraicClosure ℚ ℂ) :=
    (algebraicClosure.isAlgClosure (F := ℚ) (E := ℂ)).isAlgClosed
  refine key (algebraicClosure ℚ ℂ) S f ?_ x hx
  intro xK hxK
  apply hf
  · intro i
    exact mem_algebraicClosure_iff.mp (xK i).2
  · intro p hp
    rw [aeval_algebraMap_apply, hxK p hp, map_zero]
