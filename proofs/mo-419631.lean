import OMAStatements.S_mo_419631

namespace OMA.S_mo_419631

private theorem finite_growth {G : Type*} [Group G] [Finite G] {r : ℕ} (g : Fin r → G) :
    PolynomialGrowth g := by
  refine ⟨Nat.card G, 0, fun R => ⟨Set.toFinite _, ?_⟩⟩
  simpa using Nat.card_le_card_of_injective
    (Subtype.val : wordBall g R → G) Subtype.val_injective

open Equiv Set
open scoped BigOperators

private def rotateFunctions {I P : Type*} [Group I] [Group P] (u : I) :
    (I → P) ≃* (I → P) where
  toFun f i := f (i * u)
  invFun f i := f (i * u⁻¹)
  left_inv f := funext fun i ↦ by simp [mul_assoc]
  right_inv f := funext fun i ↦ by simp [mul_assoc]
  map_mul' _ _ := rfl

private theorem realization {X : Type} [Fintype X] (x₀ : X) (σ τ : Equiv.Perm X)
    (hτ : ∀ x, ∃ k : ℕ, (τ ^ k) x₀ = x) :
    ∃ (G : Type) (inst : Group G), by
      letI := inst
      exact ∃ (_ : Finite G) (g : Fin 3 → G) (H : Subgroup G) (φ : G ≃* G),
        Subgroup.closure (Set.range g) = ⊤ ∧ H.index = Fintype.card X ∧
        ∀ n : ℕ, H.map (φ ^ n).toMonoidHom = H → σ ^ n = 1 := by
  classical
  let I := Subgroup.zpowers σ
  let u : I := ⟨σ, Subgroup.mem_zpowers σ⟩
  let A := I → Equiv.Perm X
  let s : A := fun _ ↦ σ
  let c : A := fun _ ↦ τ
  let z : A := fun i ↦ i.val
  let gen : Fin 3 → A := ![s, c, z]
  let K := Subgroup.closure (range gen)
  have hgen (i : Fin 3) : gen i ∈ K := Subgroup.subset_closure (mem_range_self i)
  have hs : s ∈ K := hgen 0
  have hc : c ∈ K := hgen 1
  have hz : z ∈ K := hgen 2
  let U := rotateFunctions (P := Equiv.Perm X) u
  have hUs : U s = s := rfl
  have hUc : U c = c := rfl
  have hUz : U z = z * s := rfl
  have hmap : K.map U.toMonoidHom ≤ K := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact hs
    · exact hc
    · exact K.mul_mem hz hs
  have hinv : K.map U.symm.toMonoidHom ≤ K := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact hs
    · exact hc
    · exact K.mul_mem hz (K.inv_mem hs)
  have heq : K.map U.toMonoidHom = K := by
    apply le_antisymm hmap
    intro a ha
    have hua : U.symm a ∈ K := hinv (Subgroup.mem_map_of_mem U.symm.toMonoidHom ha)
    exact ⟨U.symm a, hua, U.apply_symm_apply a⟩
  let φ : K ≃* K :=
    (K.equivMapOfInjective U.toMonoidHom U.injective).trans (MulEquiv.subgroupCongr heq)
  let g (i : Fin 3) : K := ⟨gen i, hgen i⟩
  have hG : Subgroup.closure (range g) = ⊤ := by
    apply top_unique
    intro a _
    have hmapg : (Subgroup.closure (range g)).map K.subtype = K := by
      rw [MonoidHom.map_closure, ← range_comp]
      rfl
    have hmem : (a : A) ∈ (Subgroup.closure (range g)).map K.subtype := by
      rw [hmapg]
      exact a.property
    obtain ⟨b, hb, hab⟩ := Subgroup.mem_map.mp hmem
    exact (Subtype.ext hab : b = a) ▸ hb
  let ev : K →* Equiv.Perm X := (Pi.evalMonoidHom (fun _ : I ↦ Equiv.Perm X) 1).comp K.subtype
  letI : MulAction K X := MulAction.compHom X ev
  let H := MulAction.stabilizer K x₀
  let S : K := ⟨s, hs⟩
  let T : K := ⟨c, hc⟩
  let Z : K := ⟨z, hz⟩
  have hφS : φ S = S := Subtype.ext hUs
  have hφT : φ T = T := Subtype.ext hUc
  have hφZ : φ Z = Z * S := Subtype.ext hUz
  have hevS : ev S = σ := rfl
  have hevT : ev T = τ := rfl
  have hevZ : ev Z = 1 := rfl
  have hindex : H.index = Fintype.card X := by
    rw [MulAction.index_stabilizer]
    have horbit : MulAction.orbit K x₀ = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨k, hk⟩ := hτ x
      refine ⟨T ^ k, ?_⟩
      change (ev (T ^ k)) x₀ = x
      rw [map_pow, hevT]
      exact hk
    rw [horbit, ncard_univ, Nat.card_eq_fintype_card]
  refine ⟨K, inferInstance, inferInstance, g, H, φ, hG, hindex, ?_⟩
  intro n hfix
  have hpowZ (n : ℕ) : (φ ^ n) Z = Z * S ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hφZ, hφS, mul_assoc,
        ← pow_succ']
  have hpowT (n : ℕ) : (φ ^ n) T = T := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, hφT]
  have hpowZeval : ev ((φ ^ n) Z) = σ ^ n := by
    rw [hpowZ n, map_mul, hevZ, map_pow, hevS, one_mul]
  ext x
  obtain ⟨k, hk⟩ := hτ x
  have hg : (T ^ k)⁻¹ * Z * T ^ k ∈ H := by
    change (ev ((T ^ k)⁻¹ * Z * T ^ k)) x₀ = x₀
    rw [map_mul, map_mul, hevZ, mul_one, map_inv, inv_mul_cancel, Perm.one_apply]
  have hmem : (φ ^ n) ((T ^ k)⁻¹ * Z * T ^ k) ∈ H := by
    rw [← hfix]
    exact Subgroup.mem_map_of_mem (φ ^ n).toMonoidHom hg
  change (ev ((φ ^ n) ((T ^ k)⁻¹ * Z * T ^ k))) x₀ = x₀ at hmem
  simp only [map_mul, map_inv, map_pow, hpowT n, hpowZeval, hevT, Perm.mul_apply] at hmem
  have hresult := congrArg (fun y ↦ (τ ^ k) y) hmem
  change (σ ^ n) x = x
  change (τ ^ k) ((τ ^ k).symm ((σ ^ n) ((τ ^ k) x₀))) = (τ ^ k) x₀ at hresult
  rwa [(τ ^ k).apply_symm_apply, hk] at hresult

private def lengths (k t : ℕ) (i : Fin k) : ℕ := t * (i.val + 1) + 1

private lemma lengths_coprime {k t : ℕ} (ht : Nat.factorial k ∣ t) :
    Pairwise (fun i j : Fin k ↦ Nat.Coprime (lengths k t i) (lengths k t j)) := by
  have hordered {i j : Fin k} (hij : i < j) :
      Nat.Coprime (lengths k t i) (lengths k t j) := by
    have hij' : i.val < j.val := hij
    have hdiv : j.val - i.val ∣ t :=
      (Nat.dvd_factorial (by omega) (by have := j.isLt; omega)).trans ht
    have hi : Nat.Coprime (lengths k t i) t := by
      unfold lengths
      rw [Nat.add_comm]
      exact (Nat.coprime_add_mul_left_left 1 t _).mpr (Nat.coprime_one_left _)
    have hle : lengths k t i ≤ lengths k t j :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have hsub : lengths k t j - lengths k t i = t * (j.val - i.val) := by
      unfold lengths
      rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
      congr 1
      omega
    apply (Nat.coprime_sub_self_right hle).mp
    rw [hsub]
    exact hi.mul_right (hi.of_dvd_right hdiv)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hordered h
  · exact (hordered h).symm

private def blockRotate {k : ℕ} (a : Fin k → ℕ) : Equiv.Perm (Σ i, Fin (a i)) :=
  Equiv.sigmaCongrRight (fun i ↦ finRotate (a i))

private lemma blockRotate_pow {k : ℕ} (a : Fin k → ℕ) (n : ℕ) (i : Fin k) (x : Fin (a i)) :
    (blockRotate a ^ n) ⟨i,x⟩ = ⟨i, (finRotate (a i) ^ n) x⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
    rfl

private lemma block_lengths_dvd {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 2 ≤ a i)
    {n : ℕ} (hn : blockRotate a ^ n = 1) (i : Fin k) : a i ∣ n := by
  have hpow : (finRotate (a i) ^ n) = 1 := by
    apply Equiv.ext
    intro x
    change (finRotate (a i) ^ n) x = x
    have h := blockRotate_pow a n i x
    rw [hn, Perm.one_apply] at h
    exact (Sigma.mk.inj_iff.mp h).2.symm.eq
  have hd : orderOf (finRotate (a i)) ∣ n := orderOf_dvd_iff_pow_eq_one.mpr hpow
  rw [(isCycle_finRotate_of_le (ha i)).orderOf,
    support_finRotate_of_le (ha i), Finset.card_univ, Fintype.card_fin] at hd
  exact hd

private lemma cyclic_permutation {X : Type} [Fintype X] (hm : 2 ≤ Fintype.card X) :
    ∃ (x₀ : X) (τ : Equiv.Perm X), ∀ x, ∃ k : ℕ, (τ ^ k) x₀ = x := by
  classical
  let m := Fintype.card X
  let e : X ≃ Fin m := Fintype.equivFin X
  haveI : NeZero m := ⟨by omega⟩
  let x₀ := e.symm 0
  let τ := e.symm.permCongrHom (finRotate m)
  refine ⟨x₀, τ, fun x ↦ ?_⟩
  have hmove (y : Fin m) : finRotate m y ≠ y :=
    Equiv.Perm.mem_support.mp (by rw [support_finRotate_of_le hm]; simp)
  obtain ⟨k, hk⟩ := (isCycle_finRotate_of_le hm).exists_pow_eq (hmove 0) (hmove (e x))
  refine ⟨k, ?_⟩
  change (e.symm.permCongrHom (finRotate m) ^ k) (e.symm 0) = x
  rw [← map_pow]
  change e.symm ((finRotate m ^ k) (e (e.symm 0))) = x
  rw [e.apply_symm_apply, hk, e.symm_apply_apply]

private lemma large_order (C d M : ℕ) :
    ∃ (X : Type) (inst : Fintype X), by
      letI := inst
      exact ∃ σ : Equiv.Perm X, 2 ≤ Fintype.card X ∧ M ≤ Fintype.card X ∧
        ∀ n, 0 < n → σ ^ n = 1 → C * (Fintype.card X) ^ d < n := by
  classical
  let k := d + 1
  let B := C * (k * (k + 1)) ^ d + M + 2
  let t := Nat.factorial k * B
  have hk : 0 < k := Nat.succ_pos _
  have hB : B ≤ t := by
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  have ht₀ : 2 ≤ t := by
    have : 2 ≤ B := by dsimp [B]; omega
    omega
  have hlarge : C * (k * (k + 1)) ^ d < t := by
    have : C * (k * (k + 1)) ^ d < B := by dsimp [B]; omega
    omega
  let a := lengths k t
  let X := Σ i : Fin k, Fin (a i)
  let i₀ : Fin k := ⟨0, hk⟩
  have ha (i : Fin k) : t ≤ a i := by
    unfold a lengths
    simpa using (Nat.mul_le_mul_left t (show 1 ≤ i.val + 1 by omega)).trans (Nat.le_succ _)
  have ha₂ (i : Fin k) : 2 ≤ a i := ht₀.trans (ha i)
  have hcard : Fintype.card X = ∑ i : Fin k, a i := by
    simp [X]
  have hcard_low : t ≤ Fintype.card X := by
    rw [hcard]
    exact (ha i₀).trans (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i)) (Finset.mem_univ i₀))
  have hcard_high : Fintype.card X ≤ (k * (k + 1)) * t := by
    rw [hcard]
    calc
      _ ≤ ∑ _i : Fin k, t * (k+1) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : i.val + 1 ≤ k := i.isLt
        calc
          a i ≤ t * k + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _
          _ ≤ t * (k + 1) := by rw [Nat.mul_succ t k]; omega
      _ = _ := by simp [Nat.mul_assoc, Nat.mul_comm]
  have hM : M ≤ t := by
    have : M ≤ B := by dsimp [B]; omega
    omega
  refine ⟨X, inferInstance, blockRotate a, ht₀.trans hcard_low, hM.trans hcard_low, ?_⟩
  intro n hn hnσ
  have hdiv : (∏ i : Fin k, a i) ∣ n := by
    have hc := lengths_coprime (k := k) (t := t) (dvd_mul_right _ _)
    have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin k))) (Nat.Coprime.onFun a) :=
      fun _ _ _ _ hij ↦ hc hij
    rw [← Finset.lcm_eq_prod hpair]
    exact Finset.lcm_dvd (fun i _ ↦ block_lengths_dvd a ha₂ hnσ i)
  have hprod : t^k ≤ ∏ i : Fin k, a i := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod' (s := Finset.univ) (f := fun _ : Fin k ↦ t)
        (g := a) (fun i _ ↦ ha i))
  have hpow : C * (Fintype.card X)^d ≤ (C * (k*(k+1))^d) * t^d := by
    calc
      _ ≤ C * (((k*(k+1))*t)^d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard_high _)
      _ = _ := by rw [mul_pow, mul_assoc]
  have hstrict : (C * (k*(k+1))^d) * t^d < t^k := by
    change _ < t^(d+1)
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hlarge (pow_pos (by omega) _)
  exact (hpow.trans_lt hstrict).trans_le (hprod.trans (Nat.le_of_dvd hn hdiv))

end OMA.S_mo_419631

open OMA.S_mo_419631 in
theorem OMA.solution : type_of% @OMA.S_mo_419631.main := by
  rintro ⟨C,d,M,h⟩
  obtain ⟨X, inst, σ, h₂, hM, hσ⟩ := large_order C d M
  letI : Fintype X := inst
  obtain ⟨x₀, τ, hτ⟩ := cyclic_permutation h₂
  obtain ⟨G, grp, fin, g, H, φ, hgen, hidx, hfix⟩ := realization x₀ σ τ hτ
  letI : Group G := grp
  letI : Finite G := fin
  obtain ⟨n, hn, hbound, hperiod⟩ :=
    h G g hgen (finite_growth g) H inferInstance (hidx ▸ hM) φ
  exact (not_lt_of_ge (hidx ▸ hbound)) (hσ n hn (hfix n hperiod))
