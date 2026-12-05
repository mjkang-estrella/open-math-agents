import OMAStatements.S_mo_162804

noncomputable section

namespace OMA.Lamps

open LaurentPolynomial Multiplicative

abbrev A := LaurentPolynomial (ZMod 4)

structure G where
  lamp : A
  pos : ℤ

theorem extG {g h : G} (a : g.lamp = h.lamp) (b : g.pos = h.pos) : g = h := by
  cases g
  cases h
  congr

noncomputable instance : Group G where
  one := ⟨0, 0⟩
  mul g h := ⟨g.lamp + T g.pos * h.lamp, g.pos + h.pos⟩
  inv g := ⟨-(T (-g.pos) * g.lamp), -g.pos⟩
  mul_assoc g h k := by
    apply extG
    · change (g.lamp + T g.pos * h.lamp) + T (g.pos + h.pos) * k.lamp =
        g.lamp + T g.pos * (h.lamp + T h.pos * k.lamp)
      rw [T_add]
      ring
    · exact add_assoc _ _ _
  one_mul g := by
    apply extG
    · change 0 + T 0 * g.lamp = g.lamp
      simp
    · exact zero_add _
  mul_one g := by
    apply extG
    · change g.lamp + T g.pos * 0 = g.lamp
      simp
    · exact add_zero _
  inv_mul_cancel g := by
    apply extG
    · exact neg_add_cancel _
    · exact neg_add_cancel _

def b (x : A) : G := ⟨x, 0⟩
def s (n : ℤ) : G := ⟨0, n⟩

theorem b_add (x y : A) : b (x+y) = b x * b y := by
  apply extG
  · change x+y = x+T 0*y
    simp
  · rfl

theorem s_add (n m : ℤ) : s (n+m) = s n * s m := by
  apply extG
  · change 0 = 0 + T n * 0
    simp
  · rfl

noncomputable def shift : Multiplicative ℤ →* G where
  toFun n := s n.toAdd
  map_one' := rfl
  map_mul' _ _ := s_add _ _

noncomputable def singleLamp : Multiplicative A →* G where
  toFun x := b x.toAdd
  map_one' := rfl
  map_mul' _ _ := b_add _ _

def proj : G →* Multiplicative ℤ where
  toFun g := ofAdd g.pos
  map_one' := rfl
  map_mul' _ _ := rfl

theorem shift_pow (n : ℤ) : s n = (s 1)^n := by
  have h := map_zpow shift (ofAdd (1:ℤ)) n
  change s (n • (1:ℤ)) = s 1 ^ n at h
  simpa [zsmul_eq_mul] using h

theorem base_pow (x : A) (n : ℕ) : b (n • x) = (b x)^n := by
  exact map_pow singleLamp (ofAdd x) n

theorem conjugate (g : G) (x : A) : g * b x * g⁻¹ = b (T g.pos * x) := by
  apply extG
  · change g.lamp + T g.pos * x + T (g.pos + 0) * (-(T (-g.pos) * g.lamp)) =
        T g.pos * x
    simp only [add_zero, mul_neg, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
    abel
  · change g.pos + 0 + -g.pos = 0
    simp

theorem split (g : G) : g = b g.lamp * s g.pos := by
  apply extG
  · change g.lamp = g.lamp + T 0 * 0
    simp
  · change g.pos = 0 + g.pos
    simp

theorem fgG : Group.FG G := by
  classical
  let S : Finset G := {b 1, s 1}
  let H := Subgroup.closure (S : Set G)
  have hb : b 1 ∈ H := Subgroup.subset_closure (by simp [S])
  have hs : s 1 ∈ H := Subgroup.subset_closure (by simp [S])
  have hshift (n : ℤ) : s n ∈ H := shift_pow n ▸ H.zpow_mem hs n
  have hbase (x : A) : b x ∈ H := by
    induction x using LaurentPolynomial.induction_on' with
    | add x y hx hy => exact b_add x y ▸ H.mul_mem hx hy
    | C_mul_T n a =>
      have ht : b (T n) ∈ H := by
        simpa [conjugate, s] using H.mul_mem (H.mul_mem (hshift n) hb) (H.inv_mem (hshift n))
      have hval : (C a : A) = (a.val : A) := by
        rw [← map_natCast (C : ZMod 4 →+* A), ZMod.natCast_zmod_val]
      rw [hval, ← nsmul_eq_mul, base_pow]
      exact H.pow_mem ht _
  refine ⟨⟨S, top_unique fun g _ => ?_⟩⟩
  rw [split g]
  exact H.mul_mem (hbase _) (hshift _)

theorem four_zero : (4 : A) = 0 := by
  rw [← map_ofNat (C : ZMod 4 →+* A) 4]
  rw [show (4 : ZMod 4) = 0 by decide, map_zero]

theorem pos_base_image (F : MulAut G) (x : A) : (F (b x)).pos = 0 := by
  have h := congrArg (fun g => (proj (F g)).toAdd) (base_pow x 4)
  have hz : 4 • x = 0 := by simp [nsmul_eq_mul, four_zero]
  rw [hz] at h
  change (proj (F 1)).toAdd = (proj (F (b x ^ 4))).toAdd at h
  simp only [map_one, map_pow, toAdd_one, toAdd_pow, nsmul_eq_mul] at h
  change 0 = 4 * (F (b x)).pos at h
  omega

def k (F : MulAut G) : ℤ := (F (s 1)).pos

theorem pos_image (F : MulAut G) (g : G) : (F g).pos = k F * g.pos := by
  have h : proj (F g) = proj (F (b g.lamp)) * proj (F (s 1)) ^ g.pos := by
    conv_lhs => rw [split g, shift_pow]
    simp only [map_mul, map_zpow]
  have hh := congrArg toAdd h
  simp only [toAdd_mul, toAdd_zpow, zsmul_eq_mul, Int.cast_id] at hh
  change (F g).pos = (F (b g.lamp)).pos + g.pos * (F (s 1)).pos at hh
  rw [pos_base_image, zero_add, mul_comm] at hh
  exact hh

theorem k_mul (F E : MulAut G) : k (F*E) = k F * k E := pos_image F (E (s 1))

noncomputable def signHom : MulAut G →* ℤˣ where
  toFun F := ⟨k F, k F⁻¹, by rw [← k_mul, mul_inv_cancel]; rfl,
    by rw [← k_mul, inv_mul_cancel]; rfl⟩
  map_one' := Units.ext rfl
  map_mul' F E := Units.ext (k_mul F E)

abbrev K := signHom.ker

theorem pos_pres (F : K) (g : G) : (F.1 g).pos = g.pos := by
  have h : k F.1 = 1 := congrArg Units.val F.property
  rw [pos_image, h, one_mul]

def effect (F : K) (x : A) : A := (F.1 (b x)).lamp

theorem on_base (F : K) (x : A) : F.1 (b x) = b (effect F x) :=
  extG rfl (pos_base_image _ _)

theorem effect_add (F : K) (x y : A) : effect F (x+y) = effect F x + effect F y := by
  unfold effect
  rw [b_add, map_mul, on_base F x, on_base F y, ← b_add]
  rfl

theorem effect_T (F : K) (n : ℤ) : effect F (T n) = T n * effect F 1 := by
  have hcon := conjugate (s n) (1 : A)
  change _ = b (T n * 1) at hcon
  rw [mul_one] at hcon
  have h := congrArg F.1 hcon
  change F.1 (s n * b 1 * (s n)⁻¹) = F.1 (b (T n)) at h
  rw [map_mul, map_mul, map_inv, on_base F 1, conjugate, pos_pres, on_base F (T n)] at h
  exact (congrArg G.lamp h).symm

theorem effect_scale (F : K) (x : A) : effect F x = x * effect F 1 := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [effect_add, hx, hy, add_mul]
  | C_mul_T n a =>
    have hval : (C a : A) = (a.val : A) := by
      rw [← map_natCast (C : ZMod 4 →+* A), ZMod.natCast_zmod_val]
    have hn (m : ℕ) : effect F (m • (T n : A)) = m • effect F (T n) := by
      induction m with
      | zero =>
        have h := effect_add F 0 0
        simp at h
        simpa using h
      | succ m ih => simp only [succ_nsmul, effect_add, ih]
    rw [hval, ← nsmul_eq_mul, hn, effect_T, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]

theorem effect_mul (F E : K) : effect (F * E) 1 = effect F 1 * effect E 1 := by
  change (F.1 (E.1 (b 1))).lamp = _
  rw [on_base E, on_base F, effect_scale F (effect E 1), mul_comm]
  rfl

noncomputable def unitHom : K →* Aˣ where
  toFun F := ⟨effect F 1, effect F⁻¹ 1, by rw [← effect_mul, mul_inv_cancel]; rfl,
    by rw [← effect_mul, inv_mul_cancel]; rfl⟩
  map_one' := Units.ext rfl
  map_mul' F E := Units.ext (effect_mul F E)

def scaled (u : Aˣ) (g : G) : G := ⟨u.val * g.lamp, g.pos⟩

noncomputable def scaleAut (u : Aˣ) : MulAut G where
  toFun := scaled u
  invFun := scaled u⁻¹
  left_inv g := by
    apply extG
    · change ↑u⁻¹ * (↑u * g.lamp) = _
      simp
    · rfl
  right_inv g := by
    apply extG
    · change ↑u * (↑u⁻¹ * g.lamp) = _
      simp
    · rfl
  map_mul' g h := by
    apply extG
    · change u.val * (g.lamp + T g.pos * h.lamp) = u.val * g.lamp + T g.pos * (u.val * h.lamp)
      ring
    · rfl

theorem unitHom_surj : Function.Surjective unitHom := by
  intro u
  have hu : scaleAut u ∈ K := Units.ext rfl
  refine ⟨⟨scaleAut u, hu⟩, Units.ext ?_⟩
  change ↑u * (1 : A) = ↑u
  exact mul_one _

theorem nilUnit_sq (n : ℕ) :
    (1 + (2 : A) * T n) * (1 + 2 * T n) = 1 := by
  calc
    _ = 1 + (4:A) * T n + (4:A) * T n ^ 2 := by ring
    _ = 1 := by simp [four_zero]

def nilUnit (n : ℕ) : Aˣ :=
  ⟨1 + 2 * T n, 1 + 2 * T n, nilUnit_sq n, nilUnit_sq n⟩

theorem nilUnit_inj : Function.Injective nilUnit := by
  intro n m he
  by_contra h
  have h' : (m : ℤ) ≠ n := by omega
  have e : (2 : A) * T n = 2 * T m := add_left_cancel (congrArg Units.val he)
  have c : (2 : A) = C (2 : ZMod 4) := (map_ofNat C 2).symm
  rw [c, ← single_eq_C_mul_T, ← single_eq_C_mul_T] at e
  have hh := congrArg (fun f : A => f.coeff (n : ℤ)) e
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg h'] at hh
  exact (by decide : (2 : ZMod 4) ≠ 0) hh

theorem notfgUnits : ¬ Group.FG Aˣ := by
  intro H
  obtain ⟨ι, j, _, _, p, hp, d, ⟨e⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod Aˣ
  let (i : ι) : NeZero (p i ^ d i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hfst (n : ℕ) (i : j) : ((e (nilUnit n)).1 i).toAdd = 0 := by
    have hsq : nilUnit n * nilUnit n = 1 := Units.ext (nilUnit_sq n)
    have h := congrArg (fun x : Aˣ => ((e x).1 i).toAdd) hsq
    simp only [map_mul, map_one, Prod.fst_mul, Prod.fst_one, Pi.mul_apply, Pi.one_apply,
      toAdd_mul, toAdd_one] at h
    omega
  obtain ⟨a, b', hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (e (nilUnit n)).2)
  apply hab (nilUnit_inj (e.injective (Prod.ext ?_ he)))
  funext i
  apply toAdd.injective
  rw [hfst, hfst]

theorem notfgAut : ¬ Group.FG (MulAut G) := by
  intro H
  exact notfgUnits (Group.fg_of_surjective unitHom_surj)

end OMA.Lamps

end

theorem OMA.solution : type_of% @OMA.S_mo_162804.main := by
  exact ⟨OMA.Lamps.G, inferInstance, OMA.Lamps.fgG, OMA.Lamps.notfgAut⟩
