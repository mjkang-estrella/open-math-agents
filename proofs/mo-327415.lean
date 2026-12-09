import OMAStatements.S_mo_327415
import Mathlib

-- Problem: Dyer–Lashof operations for more than 2 inputs
-- Statement: statements/mo-327415.lean (declaration OMA.S_mo_327415.main)
-- Credit: @mjkang-estrella

/-!
Proof of assertion (5) for every `r` (the result is J. P. May, A general algebraic approach to
Steenrod operations, LNM 168 (1970), Lemma 1.1 (iv); the argument here is different).

* Part A: over `𝔽₂`, the differential `d` of `V = ⨁ n, A_n` has `e, h` with
  `d h + h d + e = 1`, `e d = d e = e h = 0` (projection onto homology representatives and a
  contraction of the complement).
* Part B: on `V^{⊗ r}`, `E = e^{⊗ r}` and `H = ∑_t e^{⊗ t} ⊗ h ⊗ 1` satisfy `D H + H D + E = 1`,
  `E H = E D = D E = 0`.
* Part C: in a free column `F_p ≅ ⨁_α 𝔽₂[𝔖_r]` the coinvariants `(F_p ⊗ X)_{𝔖_r}` have coordinates
  in `α →₀ X`, so a vertical cycle killed by `E` is the vertical boundary of something killed by
  `E`; a descending induction on the column index then shows that every cycle of the balanced
  complex killed by `1 ⊗ E` is a boundary.
* Part D: `z = [u ⊗ (a^{⊗ r} + a'^{⊗ r})]` is such a cycle: `a^{⊗ r} + a'^{⊗ r}` is invariant, a
  cycle, and killed by `E` because `e a = e a'`.
-/

namespace OMA.S_mo_327415

open CategoryTheory TensorProduct DirectSum

universe u v w

/-! ## Part A: splitting a differential over 𝔽₂ -/

theorem two_eq_zero_K : (2 : K) = 0 := by decide

theorem add_self_K {M : Type*} [AddCommGroup M] [Module K M] (x : M) : x + x = 0 := by
  rw [← two_smul K x, two_eq_zero_K, zero_smul]

theorem neg_eq_self_K {M : Type*} [AddCommGroup M] [Module K M] (x : M) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self_K]

theorem exists_pinv {V : Type*} [AddCommGroup V] [Module K V] (d : Module.End K V) :
    ∃ g : Module.End K V, d * g * d = d := by
  obtain ⟨s1, hs1⟩ :=
    LinearMap.exists_rightInverse_of_surjective d.rangeRestrict (LinearMap.range_rangeRestrict d)
  obtain ⟨s2, hs2⟩ :=
    LinearMap.exists_leftInverse_of_injective (LinearMap.range d).subtype (Submodule.ker_subtype _)
  refine ⟨s1 ∘ₗ s2, ?_⟩
  apply LinearMap.ext
  intro x
  have e2 : s2 (d x) = d.rangeRestrict x := by
    have := congr($hs2 (d.rangeRestrict x))
    simpa using this
  have e1 : d (s1 (d.rangeRestrict x)) = d x := by
    have := congr($hs1 (d.rangeRestrict x))
    have := congrArg Subtype.val this
    simpa using this
  simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply, e2, e1]

theorem exists_split {V : Type*} [AddCommGroup V] [Module K V] (d : Module.End K V)
    (hd : d * d = 0) :
    ∃ e h : Module.End K V, d * h + h * d + e = 1 ∧ e * d = 0 ∧ d * e = 0 ∧ e * h = 0 := by
  obtain ⟨g, hg⟩ := exists_pinv d
  set h1 := g * d * g with hh1
  have A1 : d * h1 * d = d := by
    simp only [hh1, ← mul_assoc, hg]
  have A2 : h1 * d * h1 = h1 := by
    calc h1 * d * h1 = g * (d * g * d) * g * d * g := by simp only [hh1, mul_assoc]
      _ = g * d * g * d * g := by rw [hg]
      _ = g * (d * g * d) * g := by simp only [mul_assoc]
      _ = h1 := by rw [hg]
  set h := h1 - h1 * h1 * d with hh
  have hdd : ∀ X : Module.End K V, d * (d * X) = 0 := fun X => by rw [← mul_assoc, hd, zero_mul]
  have B1 : h * d = h1 * d := by
    simp only [hh, sub_mul, mul_assoc, hd, mul_zero, sub_zero]
  have B2 : d * h * d = d := by
    rw [mul_assoc, B1, ← mul_assoc, A1]
  have B3 : h * d * h = h := by
    rw [B1]
    simp only [hh, mul_sub, ← mul_assoc, A2]
  have B4 : h * h = 0 := by
    have : (1 - h1 * d) * h1 = 0 := by
      rw [sub_mul, one_mul, A2, sub_self]
    calc h * h = h1 * ((1 - h1 * d) * h1) * (1 - h1 * d) := by
          simp only [hh, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
      _ = 0 := by rw [this, mul_zero, zero_mul]
  refine ⟨1 - d * h - h * d, h, ?_, ?_, ?_, ?_⟩
  · abel
  · simp only [sub_mul, one_mul, B2, mul_assoc, hd, mul_zero, sub_self]
  · simp only [mul_sub, mul_one, ← mul_assoc, hd, zero_mul, B2, sub_zero, sub_self]
  · simp only [sub_mul, one_mul, mul_assoc, B4, mul_zero, B3, sub_zero, sub_self]

/-! ## Part B: the homotopy on the tensor power -/

section PartB

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- `P j = e ⊗ ⋯ ⊗ e ⊗ 1 ⊗ ⋯ ⊗ 1` with `e` in the positions `< j`. -/
noncomputable def Pj (r : ℕ) (e : Module.End K V) (j : ℕ) : Module.End K (⨂[K] _ : Fin r, V) :=
  PiTensorProduct.map fun i : Fin r => if (i : ℕ) < j then e else 1

/-- `H = ∑_t e^{⊗ t} ⊗ h ⊗ 1^{⊗ (r - t - 1)}`. -/
noncomputable def Hmap (r : ℕ) (e h : Module.End K V) : Module.End K (⨂[K] _ : Fin r, V) :=
  ∑ t : Fin r, PiTensorProduct.map fun i : Fin r => if i < t then e else if i = t then h else 1

theorem map_eq_zero_of_coord {r : ℕ} (f : Fin r → Module.End K V) (t : Fin r) (ht : f t = 0) :
    PiTensorProduct.map f = 0 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  exact MultilinearMap.map_coord_zero _ t (by rw [ht]; rfl)

theorem map_mul_map {r : ℕ} (f g : Fin r → Module.End K V) :
    PiTensorProduct.map f * PiTensorProduct.map g = PiTensorProduct.map fun i => f i * g i := by
  rw [Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
  rfl

theorem map_one' {r : ℕ} : PiTensorProduct.map (fun _ : Fin r => (1 : Module.End K V)) = 1 :=
  PiTensorProduct.map_id

theorem homotopy_tensor (r : ℕ) (d e h : Module.End K V) (hdh : d * h + h * d + e = 1)
    (hed : e * d = 0) (hde : d * e = 0) :
    powDiff r d * Hmap r e h + Hmap r e h * powDiff r d + PiTensorProduct.map (fun _ => e) = 1 := by
  classical
  have hdh' : d * h + h * d = 1 + e := by
    rw [← hdh, add_assoc, add_self_K, add_zero]
  have hDH : powDiff r d * Hmap r e h = ∑ t : Fin r, ∑ s : Fin r, PiTensorProduct.map fun i =>
      Function.update (fun _ => (LinearMap.id : Module.End K V)) s d i *
        (if i < t then e else if i = t then h else 1) := by
    simp only [powDiff, Hmap, Finset.sum_mul, Finset.mul_sum, map_mul_map]
  have hHD : Hmap r e h * powDiff r d = ∑ t : Fin r, ∑ s : Fin r, PiTensorProduct.map fun i =>
      (if i < t then e else if i = t then h else 1) *
        Function.update (fun _ => (LinearMap.id : Module.End K V)) s d i := by
    simp only [powDiff, Hmap, Finset.sum_mul, Finset.mul_sum, map_mul_map]
    exact Finset.sum_comm
  rw [hDH, hHD, ← Finset.sum_add_distrib]
  -- inner sums: only s = t survives
  have key : ∀ t : Fin r,
      (∑ s : Fin r, PiTensorProduct.map fun i =>
          Function.update (fun _ => (LinearMap.id : Module.End K V)) s d i *
            (if i < t then e else if i = t then h else 1)) +
        (∑ s : Fin r, PiTensorProduct.map fun i =>
          (if i < t then e else if i = t then h else 1) *
            Function.update (fun _ => (LinearMap.id : Module.End K V)) s d i) =
        Pj r e t + Pj r e (t + 1) := by
    intro t
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single t]
    · -- the diagonal term
      have hP : ∀ x : Module.End K V,
          PiTensorProduct.map (Function.update
            (fun i : Fin r => if (i : ℕ) < (t : ℕ) then e else 1) t x) =
          PiTensorProduct.map (Function.update
            (fun i : Fin r => if (i : ℕ) < (t : ℕ) then e else 1) t x) := fun _ => rfl
      have h1 : (PiTensorProduct.map fun i =>
          Function.update (fun _ => (LinearMap.id : Module.End K V)) t d i *
            (if i < t then e else if i = t then h else 1)) =
          PiTensorProduct.map (Function.update
            (fun i : Fin r => if (i : ℕ) < (t : ℕ) then e else 1) t (d * h)) := by
        congr 1
        funext i
        by_cases hi : i = t
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          simp only [hi, if_false, Fin.lt_def]
          rw [Module.End.one_eq_id.symm, one_mul]
      have h2 : (PiTensorProduct.map fun i =>
          (if i < t then e else if i = t then h else 1) *
            Function.update (fun _ => (LinearMap.id : Module.End K V)) t d i) =
          PiTensorProduct.map (Function.update
            (fun i : Fin r => if (i : ℕ) < (t : ℕ) then e else 1) t (h * d)) := by
        congr 1
        funext i
        by_cases hi : i = t
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          simp only [hi, if_false, Fin.lt_def]
          rw [Module.End.one_eq_id.symm, mul_one]
      rw [h1, h2, ← PiTensorProduct.map_update_add, hdh', PiTensorProduct.map_update_add]
      congr 1
      · unfold Pj
        congr 1
        funext i
        by_cases hi : i = t
        · subst hi; simp
        · rw [Function.update_of_ne hi]
      · unfold Pj
        congr 1
        funext i
        by_cases hi : i = t
        · subst hi; simp
        · rw [Function.update_of_ne hi]
          have : (i : ℕ) ≠ t := fun h' => hi (Fin.ext h')
          by_cases hlt : (i : ℕ) < t
          · simp [hlt, show (i : ℕ) < t + 1 by omega]
          · simp [hlt, show ¬ (i : ℕ) < t + 1 by omega]
    · -- off-diagonal terms cancel
      intro s _ hst
      have : (fun i => Function.update (fun _ => (LinearMap.id : Module.End K V)) s d i *
            (if i < t then e else if i = t then h else 1)) =
          (fun i => (if i < t then e else if i = t then h else 1) *
            Function.update (fun _ => (LinearMap.id : Module.End K V)) s d i) := by
        funext i
        by_cases his : i = s
        · subst his
          simp only [Function.update_self, hst, if_false]
          by_cases hlt : i < t
          · simp [hlt, hed, hde]
          · simp [hlt, Module.End.one_eq_id.symm]
        · rw [Function.update_of_ne his]
          rw [Module.End.one_eq_id.symm, one_mul, mul_one]
      rw [this, add_self_K]
    · intro h; exact absurd (Finset.mem_univ t) h
  simp only [key]
  -- telescoping
  have tele : ∀ n : ℕ, ∀ P : ℕ → Module.End K (⨂[K] _ : Fin r, V),
      ∑ t ∈ Finset.range n, (P t + P (t + 1)) = P 0 + P n := by
    intro n P
    induction n with
    | zero => simp [add_self_K]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, add_assoc, ← add_assoc (P n), add_self_K, zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun t => Pj r e t + Pj r e (t + 1)) r, tele]
  have p0 : Pj r e 0 = 1 := by
    unfold Pj
    simp only [Nat.not_lt_zero, if_false]
    exact map_one'
  have pr : Pj r e r = PiTensorProduct.map (fun _ => e) := by
    unfold Pj
    congr 1
    funext i
    simp [i.isLt]
  rw [p0, pr, add_assoc, add_self_K, add_zero]

theorem E_mul_H (r : ℕ) (e h : Module.End K V) (heh : e * h = 0) :
    PiTensorProduct.map (fun _ : Fin r => e) * Hmap r e h = 0 := by
  classical
  simp only [Hmap, Finset.mul_sum, map_mul_map]
  apply Finset.sum_eq_zero
  intro t _
  exact map_eq_zero_of_coord _ t (by simp [heh])

theorem E_mul_D (r : ℕ) (d e : Module.End K V) (hed : e * d = 0) :
    PiTensorProduct.map (fun _ : Fin r => e) * powDiff r d = 0 := by
  classical
  simp only [powDiff, Finset.mul_sum, map_mul_map]
  apply Finset.sum_eq_zero
  intro t _
  exact map_eq_zero_of_coord _ t (by simp [hed])

theorem D_mul_E (r : ℕ) (d e : Module.End K V) (hde : d * e = 0) :
    powDiff r d * PiTensorProduct.map (fun _ : Fin r => e) = 0 := by
  classical
  simp only [powDiff, Finset.sum_mul, map_mul_map]
  apply Finset.sum_eq_zero
  intro t _
  exact map_eq_zero_of_coord _ t (by simp [hde])

end PartB


/-! ## Part C1: coinvariants of tensor products, and free columns -/

section PartC1

open Representation

variable {k : Type*} [CommRing k] {G : Type*} [Group G]

/-- Tensor product of two intertwining maps. -/
noncomputable def tmapI {V1 V2 Y1 Y2 : Type*} [AddCommGroup V1] [Module k V1] [AddCommGroup V2]
    [Module k V2] [AddCommGroup Y1] [Module k Y1] [AddCommGroup Y2] [Module k Y2]
    {ρ1 : Representation k G V1} {ρ2 : Representation k G V2}
    {σ1 : Representation k G Y1} {σ2 : Representation k G Y2}
    (f : ρ1.IntertwiningMap ρ2) (φ : σ1.IntertwiningMap σ2) :
    (ρ1.tprod σ1).IntertwiningMap (ρ2.tprod σ2) :=
  ⟨TensorProduct.map f.toLinearMap φ.toLinearMap, fun g => by
    simp only [Representation.tprod_apply, ← TensorProduct.map_comp, f.isIntertwining' g,
      φ.isIntertwining' g]⟩

/-- The map induced on coinvariants by `f ⊗ φ`. -/
noncomputable def cmap {V1 V2 Y1 Y2 : Type*} [AddCommGroup V1] [Module k V1] [AddCommGroup V2]
    [Module k V2] [AddCommGroup Y1] [Module k Y1] [AddCommGroup Y2] [Module k Y2]
    {ρ1 : Representation k G V1} {ρ2 : Representation k G V2}
    {σ1 : Representation k G Y1} {σ2 : Representation k G Y2}
    (f : ρ1.IntertwiningMap ρ2) (φ : σ1.IntertwiningMap σ2) :
    (ρ1.tprod σ1).Coinvariants →ₗ[k] (ρ2.tprod σ2).Coinvariants :=
  Coinvariants.map _ _ (tmapI f φ)

section
variable {V1 V2 V3 Y1 Y2 Y3 : Type*} [AddCommGroup V1] [Module k V1] [AddCommGroup V2]
    [Module k V2] [AddCommGroup V3] [Module k V3] [AddCommGroup Y1] [Module k Y1]
    [AddCommGroup Y2] [Module k Y2] [AddCommGroup Y3] [Module k Y3]
    {ρ1 : Representation k G V1} {ρ2 : Representation k G V2} {ρ3 : Representation k G V3}
    {σ1 : Representation k G Y1} {σ2 : Representation k G Y2} {σ3 : Representation k G Y3}

theorem cmap_mk (f : ρ1.IntertwiningMap ρ2) (φ : σ1.IntertwiningMap σ2) (x : V1) (y : Y1) :
    cmap f φ (Coinvariants.mk _ (x ⊗ₜ[k] y)) = Coinvariants.mk _ (f x ⊗ₜ[k] φ y) := by
  simp only [cmap, Coinvariants.map_mk, tmapI, IntertwiningMap.coe_mk, TensorProduct.map_tmul,
    IntertwiningMap.coe_toLinearMap]

theorem coinv_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : (ρ1.tprod σ1).Coinvariants →ₗ[k] M}
    (h : ∀ x y, f (Coinvariants.mk _ (x ⊗ₜ[k] y)) = g (Coinvariants.mk _ (x ⊗ₜ[k] y))) :
    f = g :=
  Coinvariants.hom_ext (TensorProduct.ext' h)

theorem cmap_comp (f : ρ1.IntertwiningMap ρ2) (φ : σ1.IntertwiningMap σ2)
    (f' : ρ2.IntertwiningMap ρ3) (φ' : σ2.IntertwiningMap σ3) (c : (ρ1.tprod σ1).Coinvariants) :
    cmap f' φ' (cmap f φ c) = cmap (f'.comp f) (φ'.comp φ) c := by
  have : (cmap f' φ').comp (cmap f φ) = cmap (f'.comp f) (φ'.comp φ) := by
    apply coinv_ext
    intro x y
    simp only [LinearMap.comp_apply, cmap_mk]
    rfl
  exact congr($this c)

end

/-! ### The free representation `α →₀ k[G]`: coordinates on coinvariants -/

section Free

variable {X : Type*} [AddCommGroup X] [Module k X] (ρX : Representation k G X) (α : Type*)

/-- `c ↦ ∑_g c(g) ρX(g⁻¹)`. -/
noncomputable def phiL : MonoidAlgebra k G →ₗ[k] Module.End k X :=
  (Finsupp.linearCombination k (fun g => ρX g⁻¹)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem phiL_single (h : G) (c : k) : phiL ρX (MonoidAlgebra.single h c) = c • ρX h⁻¹ := by
  simp [phiL, MonoidAlgebra.coeffLinearEquiv, Finsupp.linearCombination_single]

/-- `θ (single i (single h c) ⊗ x) = single i (c • ρX h⁻¹ x)`. -/
noncomputable def thetaL : (Rep.free k G α).V ⊗[k] X →ₗ[k] (α →₀ X) :=
  TensorProduct.lift (Finsupp.lsum k fun i =>
    (LinearMap.llcomp k X X (α →₀ X) (Finsupp.lsingle i)) ∘ₗ phiL ρX)

theorem thetaL_tmul_single (i : α) (c : MonoidAlgebra k G) (x : X) :
    thetaL ρX α ((Finsupp.single i c : (Rep.free k G α).V) ⊗ₜ[k] x) =
      Finsupp.single i (phiL ρX c x) := by
  simp [thetaL]

theorem free_apply_single (g h : G) (i : α) (c : k) :
    (Rep.free k G α).ρ g (Finsupp.single i (MonoidAlgebra.single h c)) =
      (Finsupp.single i (MonoidAlgebra.single (g * h) c) : (Rep.free k G α).V) :=
  Representation.free_single_single g h i c

theorem thetaL_inv (g : G) (t : (Rep.free k G α).V ⊗[k] X) :
    thetaL ρX α (((Rep.free k G α).ρ.tprod ρX) g t) = thetaL ρX α t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t1 t2 h1 h2 => simp only [map_add, h1, h2]
  | tmul f x =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f1 f2 h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
    | single i c =>
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add c1 c2 h1 h2 =>
        simp only [Finsupp.single_add, TensorProduct.add_tmul, map_add, h1, h2]
      | single h c =>
        rw [Representation.tprod_apply, TensorProduct.map_tmul, free_apply_single,
          thetaL_tmul_single, thetaL_tmul_single, phiL_single, phiL_single]
        congr 1
        simp only [LinearMap.smul_apply]
        congr 1
        rw [mul_inv_rev, map_mul, Module.End.mul_apply, ← Module.End.mul_apply (ρX g⁻¹), ← map_mul,
          inv_mul_cancel, map_one, Module.End.one_apply]

/-- The coordinates `Θ : (k[G]^{(α)} ⊗ X)_G → (α →₀ X)`. -/
noncomputable def Theta0 : ((Rep.free k G α).ρ.tprod ρX).Coinvariants →ₗ[k] (α →₀ X) :=
  Coinvariants.lift _ (thetaL ρX α) fun g => LinearMap.ext fun t => thetaL_inv ρX α g t

/-- `Ψ (single i x) = [single i (single 1 1) ⊗ x]`. -/
noncomputable def Psi0 : (α →₀ X) →ₗ[k] ((Rep.free k G α).ρ.tprod ρX).Coinvariants :=
  Finsupp.lsum k fun i => Coinvariants.mk _ ∘ₗ
    (TensorProduct.mk k (Rep.free k G α).V X
      (Finsupp.single i (MonoidAlgebra.single 1 1) : (Rep.free k G α).V))

theorem Psi0_single (i : α) (x : X) :
    Psi0 ρX α (Finsupp.single i x) =
      Coinvariants.mk _ ((Finsupp.single i (MonoidAlgebra.single (1 : G) (1 : k)) :
        (Rep.free k G α).V) ⊗ₜ[k] x) := by
  simp [Psi0]

theorem Psi0_Theta0 (c : ((Rep.free k G α).ρ.tprod ρX).Coinvariants) :
    Psi0 ρX α (Theta0 ρX α c) = c := by
  have : (Psi0 ρX α) ∘ₗ (Theta0 ρX α) = LinearMap.id := by
    apply coinv_ext
    intro f x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Theta0, Coinvariants.lift_mk]
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f1 f2 h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
    | single i c =>
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add c1 c2 h1 h2 =>
        simp only [Finsupp.single_add, TensorProduct.add_tmul, map_add, h1, h2]
      | single h c =>
        rw [thetaL_tmul_single, phiL_single, Psi0_single, LinearMap.smul_apply,
          TensorProduct.tmul_smul, map_smul, Coinvariants.mk_tmul_inv,
          free_apply_single, mul_one, ← map_smul, TensorProduct.smul_tmul',
          Finsupp.smul_single, MonoidAlgebra.smul_single', mul_one]
  exact congr($this c)

/-- Naturality of `Θ`. -/
theorem Theta0_cmap (φ : ρX.IntertwiningMap ρX) (c) :
    Theta0 ρX α (cmap (IntertwiningMap.id _) φ c) = Finsupp.mapRange.linearMap φ.toLinearMap (Theta0 ρX α c) := by
  have : (Theta0 ρX α) ∘ₗ (cmap (IntertwiningMap.id _) φ) =
      (Finsupp.mapRange.linearMap φ.toLinearMap) ∘ₗ (Theta0 ρX α) := by
    apply coinv_ext
    intro f x
    simp only [LinearMap.comp_apply, cmap_mk, Theta0, Coinvariants.lift_mk, IntertwiningMap.id_apply]
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f1 f2 h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
    | single i c =>
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add c1 c2 h1 h2 =>
        simp only [Finsupp.single_add, TensorProduct.add_tmul, map_add, h1, h2]
      | single h c =>
        rw [thetaL_tmul_single, thetaL_tmul_single, phiL_single, Finsupp.mapRange.linearMap_apply,
          Finsupp.mapRange_single]
        congr 1
        simp only [LinearMap.smul_apply, IntertwiningMap.coe_toLinearMap, map_smul,
          IntertwiningMap.isIntertwining]
  exact congr($this c)

/-- Naturality of `Ψ`. -/
theorem Psi0_cmap (φ : ρX.IntertwiningMap ρX) (y : α →₀ X) :
    cmap (IntertwiningMap.id _) φ (Psi0 ρX α y) = Psi0 ρX α (Finsupp.mapRange.linearMap φ.toLinearMap y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => simp only [map_add, h1, h2]
  | single i x =>
    rw [Psi0_single, cmap_mk, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      Psi0_single]
    rfl

end Free

/-- Abstract lifting lemma. -/
theorem lift_abstract {Q Y : Type*} [AddCommGroup Q] [Module k Q] [AddCommGroup Y] [Module k Y]
    (vert Et : Q →ₗ[k] Q) (Θ : Q →ₗ[k] Y) (Ψ : Y →ₗ[k] Q) (DY EY HY : Y →ₗ[k] Y)
    (hΨΘ : ∀ c, Ψ (Θ c) = c) (hΘv : ∀ c, Θ (vert c) = DY (Θ c)) (hΘE : ∀ c, Θ (Et c) = EY (Θ c))
    (hvΨ : ∀ y, vert (Ψ y) = Ψ (DY y)) (hEΨ : ∀ y, Et (Ψ y) = Ψ (EY y))
    (hDH : ∀ y, DY (HY y) + HY (DY y) + EY y = y) (hEH : ∀ y, EY (HY y) = 0)
    (c : Q) (hc : vert c = 0) (hcE : Et c = 0) : ∃ η, vert η = c ∧ Et η = 0 := by
  refine ⟨Ψ (HY (Θ c)), ?_, ?_⟩
  · rw [hvΨ]
    have h1 : DY (Θ c) = 0 := by rw [← hΘv, hc, map_zero]
    have h2 : EY (Θ c) = 0 := by rw [← hΘE, hcE, map_zero]
    have := hDH (Θ c)
    rw [h1, h2, map_zero, add_zero, add_zero] at this
    rw [this, hΨΘ]
  · rw [hEΨ, hEH, map_zero]

end PartC1


/-! ## Part C2: columns of the balanced complex and the column induction -/

section PartC2

open Representation

variable {r : ℕ} (F : ChainComplex (Rep.{v} K (Equiv.Perm (Fin r))) ℕ)

/-- The representation on `⨁ p, F_p`. -/
noncomputable abbrev repW := Representation.directSum fun p => (F.X p).ρ

/-- The differential of `⨁ p, F_p`. -/
noncomputable def dWlin : (⨁ p, F.X p) →ₗ[K] ⨁ p, F.X p :=
  sumDiff (fun p => F.X p) fun m => (F.d (m + 1) m).hom.toLinearMap

theorem dWlin_lof_zero (x : F.X 0) :
    dWlin F (DirectSum.lof K ℕ (fun i => F.X i) 0 x) = 0 := by
  simp [dWlin, sumDiff]

theorem dWlin_lof_succ (m : ℕ) (x : F.X (m + 1)) :
    dWlin F (DirectSum.lof K ℕ (fun i => F.X i) (m + 1) x) =
      DirectSum.lof K ℕ (fun i => F.X i) m ((F.d (m + 1) m).hom x) := by
  simp [dWlin, sumDiff]

theorem dWlin_comm (g : Equiv.Perm (Fin r)) : dWlin F ∘ₗ repW F g = repW F g ∘ₗ dWlin F := by
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  rcases p with _ | m
  · simp [dWlin, sumDiff]
  · simp [dWlin, sumDiff, Rep.hom_comm_apply]

theorem dWlin_sq (w : ⨁ p, F.X p) : dWlin F (dWlin F w) = 0 := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of p x =>
    rw [← DirectSum.lof_eq_of K]
    rcases p with _ | m
    · rw [dWlin_lof_zero, map_zero]
    · rcases m with _ | m
      · rw [dWlin_lof_succ, dWlin_lof_zero]
      · rw [dWlin_lof_succ, dWlin_lof_succ]
        have : (F.d (m + 1) m).hom ((F.d (m + 1 + 1) (m + 1)).hom x) = 0 := by
          rw [← Rep.comp_apply, F.d_comp_d]
          first | rfl | simp
        rw [this, map_zero]
  | add w1 w2 h1 h2 => rw [map_add, map_add, h1, h2, add_zero]

noncomputable def dWI : (repW F).IntertwiningMap (repW F) := ⟨dWlin F, dWlin_comm F⟩

noncomputable def lofI (p : ℕ) : (F.X p).ρ.IntertwiningMap (repW F) :=
  ⟨DirectSum.lof K ℕ (fun i => F.X i) p, fun g => by
    apply LinearMap.ext
    intro x
    simp [Representation.directSum_apply]⟩

noncomputable def compI (p : ℕ) : (repW F).IntertwiningMap (F.X p).ρ :=
  ⟨DirectSum.component K ℕ (fun i => F.X i) p, fun g => by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof]
    by_cases hq : q = p
    · subst hq
      simp only [DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of, dif_neg hq, dif_neg hq, map_zero]⟩

variable {X : Type u} [AddCommGroup X] [Module K X] (ρX : Representation K (Equiv.Perm (Fin r)) X)

/-- The balanced complex, all degrees together. -/
abbrev TT := ((repW F).tprod ρX).Coinvariants

/-- Column `p`. -/
abbrev Col (p : ℕ) := ((F.X p).ρ.tprod ρX).Coinvariants

variable (DI EI : ρX.IntertwiningMap ρX)

noncomputable def dT : TT F ρX →ₗ[K] TT F ρX :=
  cmap (dWI F) (IntertwiningMap.id ρX) + cmap (IntertwiningMap.id (repW F)) DI

noncomputable def ET : TT F ρX →ₗ[K] TT F ρX := cmap (IntertwiningMap.id (repW F)) EI

noncomputable def ιc (p : ℕ) : Col F ρX p →ₗ[K] TT F ρX := cmap (lofI F p) (IntertwiningMap.id ρX)

noncomputable def πc (p : ℕ) : TT F ρX →ₗ[K] Col F ρX p := cmap (compI F p) (IntertwiningMap.id ρX)

noncomputable def vertc (p : ℕ) : Col F ρX p →ₗ[K] Col F ρX p :=
  cmap (IntertwiningMap.id (F.X p).ρ) DI

noncomputable def horizc (m : ℕ) : Col F ρX (m + 1) →ₗ[K] Col F ρX m :=
  cmap (F.d (m + 1) m).hom (IntertwiningMap.id ρX)

theorem πc_ιc_self (p : ℕ) (c : Col F ρX p) : πc F ρX p (ιc F ρX p c) = c := by
  have : (πc F ρX p) ∘ₗ (ιc F ρX p) = LinearMap.id := by
    apply coinv_ext
    intro x y
    simp [πc, ιc, cmap_mk, lofI, compI, DirectSum.component.lof_self]
  exact congr($this c)

theorem πc_ιc_ne (p q : ℕ) (h : p ≠ q) (c : Col F ρX p) : πc F ρX q (ιc F ρX p c) = 0 := by
  have : (πc F ρX q) ∘ₗ (ιc F ρX p) = 0 := by
    apply coinv_ext
    intro x y
    simp only [LinearMap.comp_apply, πc, ιc, cmap_mk, lofI, compI, IntertwiningMap.coe_mk,
      IntertwiningMap.id_apply, LinearMap.zero_apply]
    rw [DirectSum.component.of, dif_neg h, TensorProduct.zero_tmul, map_zero]
  exact congr($this c)

theorem dT_ιc_zero (c : Col F ρX 0) : dT F ρX DI (ιc F ρX 0 c) = ιc F ρX 0 (vertc F ρX DI 0 c) := by
  have : (dT F ρX DI) ∘ₗ (ιc F ρX 0) = (ιc F ρX 0) ∘ₗ (vertc F ρX DI 0) := by
    apply coinv_ext
    intro x y
    simp only [LinearMap.comp_apply, dT, ιc, vertc, LinearMap.add_apply, cmap_mk, lofI, dWI,
      IntertwiningMap.coe_mk, IntertwiningMap.id_apply]
    rw [dWlin_lof_zero, TensorProduct.zero_tmul, map_zero, zero_add]
  exact congr($this c)

theorem dT_ιc_succ (m : ℕ) (c : Col F ρX (m + 1)) :
    dT F ρX DI (ιc F ρX (m + 1) c) =
      ιc F ρX (m + 1) (vertc F ρX DI (m + 1) c) + ιc F ρX m (horizc F ρX m c) := by
  have : (dT F ρX DI) ∘ₗ (ιc F ρX (m + 1)) =
      (ιc F ρX (m + 1)) ∘ₗ (vertc F ρX DI (m + 1)) + (ιc F ρX m) ∘ₗ (horizc F ρX m) := by
    apply coinv_ext
    intro x y
    simp only [LinearMap.comp_apply, dT, ιc, vertc, horizc, LinearMap.add_apply, cmap_mk, lofI,
      dWI, IntertwiningMap.coe_mk, IntertwiningMap.id_apply]
    rw [dWlin_lof_succ, add_comm]
    try rfl
  exact congr($this c)

theorem ET_ιc (p : ℕ) (c : Col F ρX p) :
    ET F ρX EI (ιc F ρX p c) = ιc F ρX p (vertc F ρX EI p c) := by
  have : (ET F ρX EI) ∘ₗ (ιc F ρX p) = (ιc F ρX p) ∘ₗ (vertc F ρX EI p) := by
    apply coinv_ext
    intro x y
    simp only [LinearMap.comp_apply, ET, ιc, vertc, cmap_mk, IntertwiningMap.id_apply]
  exact congr($this c)

theorem πc_ET (p : ℕ) (z : TT F ρX) :
    πc F ρX p (ET F ρX EI z) = vertc F ρX EI p (πc F ρX p z) := by
  have : (πc F ρX p) ∘ₗ (ET F ρX EI) = (vertc F ρX EI p) ∘ₗ (πc F ρX p) := by
    apply coinv_ext
    intro x y
    simp only [LinearMap.comp_apply, ET, πc, vertc, cmap_mk, IntertwiningMap.id_apply]
  exact congr($this z)

theorem ET_dT (hDE : ∀ y, DI (EI y) = EI (DI y)) (z : TT F ρX) :
    ET F ρX EI (dT F ρX DI z) = dT F ρX DI (ET F ρX EI z) := by
  have : (ET F ρX EI) ∘ₗ (dT F ρX DI) = (dT F ρX DI) ∘ₗ (ET F ρX EI) := by
    apply coinv_ext
    intro x y
    simp only [LinearMap.comp_apply, ET, dT, LinearMap.add_apply, cmap_mk, map_add,
      IntertwiningMap.id_apply, hDE]
  exact congr($this z)

theorem dT_sq (hD2 : ∀ y, DI (DI y) = 0) (z : TT F ρX) : dT F ρX DI (dT F ρX DI z) = 0 := by
  have : (dT F ρX DI) ∘ₗ (dT F ρX DI) = 0 := by
    apply coinv_ext
    intro x y
    simp only [LinearMap.comp_apply, dT, LinearMap.add_apply, cmap_mk, map_add,
      IntertwiningMap.id_apply, LinearMap.zero_apply, dWI, IntertwiningMap.coe_mk, dWlin_sq, hD2,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, zero_add, add_zero]
    exact add_self_K _
  exact congr($this z)

/-- The submodule of elements supported in columns `< m`. -/
noncomputable def Sc (m : ℕ) : Submodule K (TT F ρX) := ⨆ (p : ℕ) (_ : p < m), LinearMap.range (ιc F ρX p)

theorem ιc_mem_Sc {p m : ℕ} (h : p < m) (c : Col F ρX p) : ιc F ρX p c ∈ Sc F ρX m :=
  (le_iSup₂ (f := fun (p : ℕ) (_ : p < m) => LinearMap.range (ιc F ρX p)) p h)
    (LinearMap.mem_range_self _ c)

theorem Sc_mono {m m' : ℕ} (h : m ≤ m') : Sc F ρX m ≤ Sc F ρX m' :=
  iSup₂_le fun p hp => le_iSup₂ (f := fun (p : ℕ) (_ : p < m') => LinearMap.range (ιc F ρX p)) p
    (lt_of_lt_of_le hp h)

theorem Sc_zero : Sc F ρX 0 = ⊥ :=
  le_bot_iff.mp (iSup₂_le fun p hp => absurd hp (Nat.not_lt_zero p))

theorem Sc_succ (m : ℕ) : Sc F ρX (m + 1) ≤ Sc F ρX m ⊔ LinearMap.range (ιc F ρX m) := by
  apply iSup₂_le
  intro p hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
  · exact le_sup_of_le_left (le_iSup₂ (f := fun (p : ℕ) (_ : p < m) =>
      LinearMap.range (ιc F ρX p)) p h)
  · subst h; exact le_sup_right

theorem πc_Sc (m : ℕ) (z : TT F ρX) (hz : z ∈ Sc F ρX m) : πc F ρX m z = 0 := by
  have : Sc F ρX m ≤ LinearMap.ker (πc F ρX m) := by
    apply iSup₂_le
    intro p hp
    rintro _ ⟨c, rfl⟩
    exact πc_ιc_ne F ρX p m (Nat.ne_of_lt hp) c
  exact this hz

theorem dT_Sc (m : ℕ) (z : TT F ρX) (hz : z ∈ Sc F ρX m) : dT F ρX DI z ∈ Sc F ρX m := by
  have : Sc F ρX m ≤ (Sc F ρX m).comap (dT F ρX DI) := by
    apply iSup₂_le
    intro p hp
    rintro _ ⟨c, rfl⟩
    show dT F ρX DI (ιc F ρX p c) ∈ Sc F ρX m
    rcases p with _ | q
    · rw [dT_ιc_zero]; exact ιc_mem_Sc F ρX hp _
    · rw [dT_ιc_succ]
      exact Submodule.add_mem _ (ιc_mem_Sc F ρX hp _) (ιc_mem_Sc F ρX (by omega) _)
  exact this hz

theorem exists_Sc (z : TT F ρX) : ∃ m, z ∈ Sc F ρX m := by
  obtain ⟨t, rfl⟩ := Coinvariants.mk_surjective _ z
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero]; exact Submodule.zero_mem _⟩
  | add t1 t2 h1 h2 =>
    obtain ⟨m1, hm1⟩ := h1
    obtain ⟨m2, hm2⟩ := h2
    refine ⟨max m1 m2, ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (Sc_mono F ρX (le_max_left _ _) hm1)
      (Sc_mono F ρX (le_max_right _ _) hm2)
  | tmul w y =>
    induction w using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [TensorProduct.zero_tmul, map_zero]; exact Submodule.zero_mem _⟩
    | of p x =>
      refine ⟨p + 1, ?_⟩
      have : Coinvariants.mk ((repW F).tprod ρX) (DirectSum.of (fun i => F.X i) p x ⊗ₜ[K] y) =
          ιc F ρX p (Coinvariants.mk _ (x ⊗ₜ[K] y)) := by
        rw [ιc, cmap_mk]
        rfl
      rw [this]
      exact ιc_mem_Sc F ρX (Nat.lt_succ_self p) _
    | add w1 w2 h1 h2 =>
      obtain ⟨m1, hm1⟩ := h1
      obtain ⟨m2, hm2⟩ := h2
      refine ⟨max m1 m2, ?_⟩
      rw [TensorProduct.add_tmul, map_add]
      exact Submodule.add_mem _ (Sc_mono F ρX (le_max_left _ _) hm1)
        (Sc_mono F ρX (le_max_right _ _) hm2)

/-- The free-column lifting lemma. -/
theorem column_lift (H : X →ₗ[K] X)
    (hDH : ∀ y, DI (H y) + H (DI y) + EI y = y) (hEH : ∀ y, EI (H y) = 0)
    (p : ℕ) (hp : ∃ α : Type v, Nonempty (F.X p ≅ Rep.free K (Equiv.Perm (Fin r)) α))
    (c : Col F ρX p) (hc : vertc F ρX DI p c = 0) (hcE : vertc F ρX EI p c = 0) :
    ∃ η, vertc F ρX DI p η = c ∧ vertc F ρX EI p η = 0 := by
  obtain ⟨α, ⟨iso⟩⟩ := hp
  have hcomp : (iso.inv.hom).comp (iso.hom.hom) = IntertwiningMap.id (F.X p).ρ := by
    apply DFunLike.coe_injective
    funext x
    show iso.inv.hom (iso.hom.hom x) = x
    rw [← Rep.comp_apply, iso.hom_inv_id]
    first | rfl | simp
  have cmap_id : ∀ c' : Col F ρX p,
      cmap (IntertwiningMap.id (F.X p).ρ) (IntertwiningMap.id ρX) c' = c' := by
    intro c'
    have : cmap (IntertwiningMap.id (F.X p).ρ) (IntertwiningMap.id ρX) = LinearMap.id := by
      apply coinv_ext
      intro x y
      simp [cmap_mk]
    exact congr($this c')
  -- commuting the iso past `1 ⊗ φ`
  have comm1 : ∀ (φ : ρX.IntertwiningMap ρX) (c' : Col F ρX p),
      cmap iso.hom.hom (IntertwiningMap.id ρX) (cmap (IntertwiningMap.id (F.X p).ρ) φ c') =
        cmap (IntertwiningMap.id _) φ (cmap iso.hom.hom (IntertwiningMap.id ρX) c') := by
    intro φ c'
    rw [cmap_comp, cmap_comp]
    rfl
  have comm2 : ∀ (φ : ρX.IntertwiningMap ρX) c',
      cmap (IntertwiningMap.id (F.X p).ρ) φ (cmap iso.inv.hom (IntertwiningMap.id ρX) c') =
        cmap iso.inv.hom (IntertwiningMap.id ρX) (cmap (IntertwiningMap.id _) φ c') := by
    intro φ c'
    rw [cmap_comp, cmap_comp]
    rfl
  refine lift_abstract (vertc F ρX DI p) (vertc F ρX EI p)
    ((Theta0 ρX α) ∘ₗ cmap iso.hom.hom (IntertwiningMap.id ρX))
    ((cmap iso.inv.hom (IntertwiningMap.id ρX)) ∘ₗ Psi0 ρX α)
    (Finsupp.mapRange.linearMap DI.toLinearMap) (Finsupp.mapRange.linearMap EI.toLinearMap)
    (Finsupp.mapRange.linearMap H) ?_ ?_ ?_ ?_ ?_ ?_ ?_ c hc hcE
  · intro c'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Psi0_Theta0, cmap_comp, hcomp]
    exact cmap_id c'
  · intro c'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, vertc, comm1, Theta0_cmap]
  · intro c'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, vertc, comm1, Theta0_cmap]
  · intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, vertc, comm2, Psi0_cmap]
  · intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, vertc, comm2, Psi0_cmap]
  · intro y
    ext i
    simp [hDH]
  · intro y
    ext i
    simp [hEH]

/-- The column induction. -/
theorem column_induction (H : X →ₗ[K] X)
    (hDH : ∀ y, DI (H y) + H (DI y) + EI y = y) (hEH : ∀ y, EI (H y) = 0)
    (hDE : ∀ y, DI (EI y) = EI (DI y)) (hD2 : ∀ y, DI (DI y) = 0)
    (hF : ∀ p, ∃ α : Type v, Nonempty (F.X p ≅ Rep.free K (Equiv.Perm (Fin r)) α)) :
    ∀ m, ∀ z ∈ Sc F ρX m, dT F ρX DI z = 0 → ET F ρX EI z = 0 → ∃ w, dT F ρX DI w = z := by
  intro m
  induction m with
  | zero =>
    intro z hz _ _
    rw [Sc_zero, Submodule.mem_bot] at hz
    exact ⟨0, by rw [hz, map_zero]⟩
  | succ m ih =>
    intro z hz hdz hEz
    obtain ⟨s, hs, t, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (Sc_succ F ρX m hz)
    have hπz : πc F ρX m (s + ιc F ρX m c) = c := by
      rw [map_add, πc_Sc F ρX m s hs, πc_ιc_self, zero_add]
    -- the top column is a vertical cycle
    have hvc : vertc F ρX DI m c = 0 := by
      have h0 := congrArg (πc F ρX m) hdz
      rw [map_zero, map_add, map_add, πc_Sc F ρX m _ (dT_Sc F ρX DI m s hs), zero_add] at h0
      rcases m with _ | m'
      · rw [dT_ιc_zero, πc_ιc_self] at h0; exact h0
      · rw [dT_ιc_succ, map_add, πc_ιc_self, πc_ιc_ne F ρX m' (m' + 1) (by omega), add_zero] at h0
        exact h0
    have hEc : vertc F ρX EI m c = 0 := by
      have h0 := congrArg (πc F ρX m) hEz
      rw [map_zero, πc_ET, hπz] at h0
      exact h0
    obtain ⟨η, hη, hηE⟩ := column_lift F ρX DI EI H hDH hEH m (hF m) c hvc hEc
    -- subtract the boundary of `η`
    set z' := s + ιc F ρX m c - dT F ρX DI (ιc F ρX m η) with hz'
    have hz'S : z' ∈ Sc F ρX m := by
      rcases m with _ | m'
      · rw [hz', dT_ιc_zero, hη, add_sub_cancel_right]; exact hs
      · rw [hz', dT_ιc_succ, hη]
        have e : ∀ a b : TT F ρX, s + a - (a + b) = s - b := fun a b => by abel
        rw [e]
        exact Submodule.sub_mem _ hs (ιc_mem_Sc F ρX (Nat.lt_succ_self m') _)
    have hdz' : dT F ρX DI z' = 0 := by
      rw [hz', map_sub, hdz, dT_sq F ρX DI hD2, sub_zero]
    have hEz' : ET F ρX EI z' = 0 := by
      rw [hz', map_sub, hEz, ET_dT F ρX DI EI hDE, ET_ιc, hηE, map_zero, map_zero, sub_zero]
    obtain ⟨w', hw'⟩ := ih z' hz'S hdz' hEz'
    refine ⟨w' + ιc F ρX m η, ?_⟩
    rw [map_add, hw', hz', sub_add_cancel]

end PartC2


/-! ## Part D: the tensor power of `A`, and the proof of `main` -/

section PartD

open Representation

theorem sumDiff_sq (X : ℕ → Type w) [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    (d : ∀ m, X (m + 1) →ₗ[K] X m) (hd : ∀ m x, d m (d (m + 1) x) = 0) (w : ⨁ n, X n) :
    sumDiff X d (sumDiff X d w) = 0 := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of p x =>
    rw [← DirectSum.lof_eq_of K]
    rcases p with _ | m
    · simp [sumDiff]
    · rcases m with _ | m
      · simp [sumDiff]
      · simp [sumDiff, hd]
  | add w1 w2 h1 h2 => rw [map_add, map_add, h1, h2, add_zero]

theorem sumDiff_lof_succ (X : ℕ → Type w) [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    (d : ∀ m, X (m + 1) →ₗ[K] X m) (m : ℕ) (x : X (m + 1)) :
    sumDiff X d (DirectSum.lof K ℕ X (m + 1) x) = DirectSum.lof K ℕ X m (d m x) := by
  simp [sumDiff]

variable {V : Type w} [AddCommGroup V] [Module K V]

theorem powDiff_comm' (r : ℕ) (d : V →ₗ[K] V) (g : Equiv.Perm (Fin r)) :
    powDiff r d ∘ₗ permRep r V g = permRep r V g ∘ₗ powDiff r d := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  simp only [powDiff, permRep, LinearMap.compMultilinearMap_apply, LinearMap.coe_comp,
    Function.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, LinearMap.sum_apply, PiTensorProduct.map_tprod, map_sum]
  refine Fintype.sum_equiv g.symm _ _ ?_
  intro t
  congr 1
  funext i
  by_cases h : i = t
  · subst h; simp
  · have h' : g.symm i ≠ g.symm t := fun e => h (g.symm.injective e)
    simp only [Function.update_of_ne h, Function.update_of_ne h']

theorem Emap_comm (r : ℕ) (e : V →ₗ[K] V) (g : Equiv.Perm (Fin r)) :
    PiTensorProduct.map (fun _ : Fin r => e) ∘ₗ permRep r V g =
      permRep r V g ∘ₗ PiTensorProduct.map (fun _ : Fin r => e) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  simp only [permRep, LinearMap.compMultilinearMap_apply, LinearMap.coe_comp,
    Function.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]

theorem powDiff_sq (r : ℕ) (d : Module.End K V) (hd : d * d = 0) :
    powDiff r d * powDiff r d = 0 := by
  classical
  simp only [powDiff, Finset.sum_mul, Finset.mul_sum, map_mul_map]
  rw [← Fintype.sum_prod_type']
  have hsymm : ∀ s t : Fin r, (fun i => Function.update (fun _ => (LinearMap.id : Module.End K V)) s d i *
        Function.update (fun _ => (LinearMap.id : Module.End K V)) t d i) =
      (fun i => Function.update (fun _ => (LinearMap.id : Module.End K V)) t d i *
        Function.update (fun _ => (LinearMap.id : Module.End K V)) s d i) := by
    intro s t
    funext i
    by_cases his : i = s <;> by_cases hit : i = t
    · subst his; subst hit; rfl
    · subst his; rw [Function.update_self, Function.update_of_ne hit, Module.End.one_eq_id.symm,
        mul_one, one_mul]
    · subst hit; rw [Function.update_self, Function.update_of_ne his, Module.End.one_eq_id.symm,
        mul_one, one_mul]
    · rw [Function.update_of_ne his, Function.update_of_ne hit]
  refine Finset.sum_ninvolution Prod.swap ?_ ?_ (fun _ => Finset.mem_univ _) (fun _ => Prod.swap_swap _)
  · intro x
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hsymm, add_self_K]
  · intro x hx hswap
    apply hx
    have : x.1 = x.2 := by
      have := congrArg Prod.fst hswap
      simpa using this.symm
    apply map_eq_zero_of_coord _ x.1
    rw [← this]
    simp [hd]

theorem powDiff_tprod_const (r : ℕ) (d : V →ₗ[K] V) (x : V) (hx : d x = 0) :
    powDiff r d (PiTensorProduct.tprod K fun _ : Fin r => x) = 0 := by
  classical
  simp only [powDiff, LinearMap.sum_apply, PiTensorProduct.map_tprod]
  apply Finset.sum_eq_zero
  intro t _
  apply MultilinearMap.map_coord_zero _ t
  simp [hx]

theorem permRep_tprod_const (r : ℕ) (g : Equiv.Perm (Fin r)) (x : V) :
    permRep r V g (PiTensorProduct.tprod K fun _ : Fin r => x) =
      PiTensorProduct.tprod K fun _ : Fin r => x := by
  simp only [permRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod]

end PartD

section MainProof

open Representation

variable {r : ℕ} (F : ChainComplex (Rep.{v} K (Equiv.Perm (Fin r))) ℕ)
  (A : ChainComplex (ModuleCat.{u} K) ℕ)

/-- The total differential of `A` on `⨁ n, A_n`. -/
noncomputable abbrev dA : (⨁ n, A.X n) →ₗ[K] ⨁ n, A.X n :=
  sumDiff (fun n => A.X n) fun m => (A.d (m + 1) m).hom

theorem dA_lof_cycle (n : ℕ) (x : A.X n) (hx : ∀ q, (A.d n q).hom x = 0) :
    dA A (DirectSum.lof K ℕ (fun i => A.X i) n x) = 0 := by
  cases n with
  | zero => simp [sumDiff]
  | succ m => rw [dA, sumDiff_lof_succ, hx m, map_zero]

theorem dA_sq (w : ⨁ n, A.X n) : dA A (dA A w) = 0 := by
  apply sumDiff_sq
  intro m x
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, A.d_comp_d]
  rfl

/-- `D` as an intertwining map. -/
noncomputable def DIA : (permRep r (⨁ n, A.X n)).IntertwiningMap (permRep r (⨁ n, A.X n)) :=
  ⟨powDiff r (dA A), powDiff_comm' r (dA A)⟩

noncomputable def EIA (e : Module.End K (⨁ n, A.X n)) :
    (permRep r (⨁ n, A.X n)).IntertwiningMap (permRep r (⨁ n, A.X n)) :=
  ⟨PiTensorProduct.map (fun _ : Fin r => e), Emap_comm r e⟩

theorem balancedDiff_eq : balancedDiff F A = dT F (permRep r (⨁ n, A.X n)) (DIA A) := by
  apply coinv_ext
  intro x y
  simp only [balancedDiff, dT, LinearMap.add_apply, cmap_mk, Coinvariants.map_mk, preDiff, DIA,
    dWI, IntertwiningMap.coe_mk, IntertwiningMap.id_apply, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add]
  rfl

theorem Φ_eq {p n : ℕ} (u : F.X p) (a : A.X n) :
    Φ F A u a = ιc F (permRep r (⨁ n, A.X n)) p
      (Coinvariants.mk _ (u ⊗ₜ[K] PiTensorProduct.tprod K fun _ : Fin r =>
        DirectSum.lof K ℕ (fun i => A.X i) n a)) := by
  rw [ιc, cmap_mk]
  rfl

theorem mk_ker_tmul_invariant {V Y : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Y]
    [Module K Y] (ρ : Representation K (Equiv.Perm (Fin r)) V)
    (σ : Representation K (Equiv.Perm (Fin r)) Y) (y : Y) (hy : ∀ g, σ g y = y) (x : V)
    (hx : Coinvariants.mk ρ x = 0) : Coinvariants.mk (ρ.tprod σ) (x ⊗ₜ[K] y) = 0 := by
  rw [Coinvariants.mk_eq_zero] at hx
  let L : V →ₗ[K] (ρ.tprod σ).Coinvariants :=
    Coinvariants.mk _ ∘ₗ (TensorProduct.mk K V Y).flip y
  have hL : Coinvariants.ker ρ ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, v⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, L, LinearMap.comp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    have : Coinvariants.mk (ρ.tprod σ) (ρ g v ⊗ₜ[K] y) = Coinvariants.mk (ρ.tprod σ) (v ⊗ₜ[K] y) := by
      conv_lhs => rw [← hy g]
      rw [← TensorProduct.map_tmul, ← Representation.tprod_apply, Coinvariants.mk_self_apply]
    rw [this, sub_self]
  exact hL hx

theorem main_proof : ∀ (r : ℕ) (F : ChainComplex (Rep.{v} K (Equiv.Perm (Fin r))) ℕ),
      (∀ p, ∃ α : Type v, Nonempty (F.X p ≅ Rep.free K (Equiv.Perm (Fin r)) α)) →
      ∀ (A : ChainComplex (ModuleCat.{u} K) ℕ) (p n : ℕ) (u : F.X p),
      (∀ q, Representation.Coinvariants.mk (F.X q).ρ ((F.d p q).hom u) = 0) →
      ∀ (a a' : A.X n), (∀ q, (A.d n q).hom a = 0) → (∀ q, (A.d n q).hom a' = 0) →
      (∃ b : A.X (n + 1), (A.d (n + 1) n).hom b = a + a') →
      ∃ w : balanced F A, balancedDiff F A w = Φ F A u a + Φ F A u a' := by
  intro r F hF A p n u hu a a' ha ha' hb
  obtain ⟨b, hb⟩ := hb
  -- the splitting of `⨁ n, A_n`
  have hdd : dA A * dA A = 0 := LinearMap.ext fun w => dA_sq A w
  obtain ⟨e, h, hdh, hed, hde, heh⟩ := exists_split (dA A) hdd
  set ρX := permRep r (⨁ n, A.X n) with hρX
  set DI := DIA (r := r) A with hDI
  set EI := EIA (r := r) A e with hEI
  set H := Hmap r e h with hH
  have hDH : ∀ y, DI (H y) + H (DI y) + EI y = y := by
    intro y
    have := congr($(homotopy_tensor r (dA A) e h hdh hed hde) y)
    simpa [DIA, EIA, hDI, hEI, hH, Module.End.mul_apply] using this
  have hEH : ∀ y, EI (H y) = 0 := by
    intro y
    have := congr($(E_mul_H r e h heh) y)
    simpa [EIA, hEI, hH, Module.End.mul_apply] using this
  have hDE : ∀ y, DI (EI y) = EI (DI y) := by
    intro y
    have h1 := congr($(D_mul_E r (dA A) e hde) y)
    have h2 := congr($(E_mul_D r (dA A) e hed) y)
    simp only [Module.End.mul_apply, LinearMap.zero_apply] at h1 h2
    simp only [DIA, EIA, hDI, hEI, IntertwiningMap.coe_mk]
    rw [h1, h2]
  have hD2 : ∀ y, DI (DI y) = 0 := by
    intro y
    have := congr($(powDiff_sq r (dA A) hdd) y)
    simpa [DIA, hDI, Module.End.mul_apply] using this
  -- the vectors `ā = [a]` and `ā' = [a']` in `⨁ n, A_n`
  set ā := DirectSum.lof K ℕ (fun i => A.X i) n a with hā
  set ā' := DirectSum.lof K ℕ (fun i => A.X i) n a' with hā'
  have hdā : dA A ā = 0 := dA_lof_cycle A n a ha
  have hdā' : dA A ā' = 0 := dA_lof_cycle A n a' ha'
  have heā : e ā' = e ā := by
    have : ā' = dA A (DirectSum.lof K ℕ (fun i => A.X i) (n + 1) b) - ā := by
      rw [sumDiff_lof_succ, hb, map_add, add_sub_cancel_left]
    rw [this, map_sub]
    have h0 : e (dA A (DirectSum.lof K ℕ (fun i => A.X i) (n + 1) b)) = 0 := by
      rw [← Module.End.mul_apply, hed, LinearMap.zero_apply]
    rw [h0, zero_sub, neg_eq_self_K]
  set y := (PiTensorProduct.tprod K fun _ : Fin r => ā) +
    (PiTensorProduct.tprod K fun _ : Fin r => ā') with hy
  have hDy : DI y = 0 := by
    simp only [hy, map_add, DIA, hDI, IntertwiningMap.coe_mk]
    rw [powDiff_tprod_const r _ ā hdā, powDiff_tprod_const r _ ā' hdā', add_zero]
  have hEy : EI y = 0 := by
    simp only [hy, map_add, EIA, hEI, IntertwiningMap.coe_mk, PiTensorProduct.map_tprod]
    rw [heā, add_self_K]
  have hinv : ∀ g, ρX g y = y := by
    intro g
    simp only [hy, map_add, hρX, permRep_tprod_const]
  -- the cycle `z`
  set c0 : Col F ρX p := Coinvariants.mk _ (u ⊗ₜ[K] y) with hc0
  have hz : Φ F A u a + Φ F A u a' = ιc F ρX p c0 := by
    rw [Φ_eq, Φ_eq, ← map_add, ← map_add, ← TensorProduct.tmul_add]
  have hvert : ∀ φ : ρX.IntertwiningMap ρX, φ y = 0 → vertc F ρX φ p c0 = 0 := by
    intro φ hφ
    rw [hc0, vertc, cmap_mk, IntertwiningMap.id_apply, hφ, TensorProduct.tmul_zero, map_zero]
  have hdz : dT F ρX DI (ιc F ρX p c0) = 0 := by
    rcases p with _ | m
    · rw [dT_ιc_zero, hvert DI hDy, map_zero]
    · rw [dT_ιc_succ, hvert DI hDy, map_zero, zero_add]
      have : horizc F ρX m c0 = 0 := by
        rw [hc0, horizc, cmap_mk, IntertwiningMap.id_apply]
        exact mk_ker_tmul_invariant _ ρX y hinv _ (hu m)
      rw [this, map_zero]
  have hEz : ET F ρX EI (ιc F ρX p c0) = 0 := by
    rw [ET_ιc, hvert EI hEy, map_zero]
  obtain ⟨w, hw⟩ := column_induction F ρX DI EI H hDH hEH hDE hD2 hF (p + 1) (ιc F ρX p c0)
    (ιc_mem_Sc F ρX (Nat.lt_succ_self p) c0) hdz hEz
  refine ⟨w, ?_⟩
  rw [balancedDiff_eq, hz]
  exact hw

end MainProof

end OMA.S_mo_327415

theorem OMA.solution : type_of% @OMA.S_mo_327415.main := OMA.S_mo_327415.main_proof
