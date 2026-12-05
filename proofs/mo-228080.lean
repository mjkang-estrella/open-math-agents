import OMAStatements.S_mo_228080

namespace OMA.X_mo_228080

/-- Seven coordinates over the field with two elements. -/
abbrev P : Type := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

/-- The bracket of a seven-dimensional nilpotent Lie algebra over the field with two elements, with
basis `e0, …, e6` and `[e0,e1] = e3`, `[e0,e2] = e4`, `[e1,e4] = [e2,e3] = e5`,
`[e0,e5] = [e1,e2] = [e3,e4] = e6`. -/
def brP (x y : P) : P :=
  (0, 0, 0, x.1 * y.2.1 - x.2.1 * y.1, x.1 * y.2.2.1 - x.2.2.1 * y.1,
    x.2.1 * y.2.2.2.2.1 - x.2.2.2.2.1 * y.2.1 + (x.2.2.1 * y.2.2.2.1 - x.2.2.2.1 * y.2.2.1),
    x.1 * y.2.2.2.2.2.1 - x.2.2.2.2.2.1 * y.1 + (x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1)
      + (x.2.2.2.1 * y.2.2.2.2.1 - x.2.2.2.2.1 * y.2.2.2.1))

theorem two_eq_zero : (2 : ZMod 2) = 0 := by decide

theorem brP_add_left (x y z : P) : brP (x + y) z = brP x z + brP y z := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6⟩ := y
  obtain ⟨z0, z1, z2, z3, z4, z5, z6⟩ := z
  simp only [brP, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem brP_add_right (x y z : P) : brP x (y + z) = brP x y + brP x z := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6⟩ := y
  obtain ⟨z0, z1, z2, z3, z4, z5, z6⟩ := z
  simp only [brP, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem brP_self (x : P) : brP x x = 0 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := x
  simp only [brP, Prod.zero_eq_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

/-- The Jacobi identity. It holds only because `2 = 0`: over the integers the last coordinate is
off by twice a cubic form. -/
theorem brP_leibniz (x y z : P) : brP x (brP y z) = brP (brP x y) z + brP y (brP x z) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6⟩ := y
  obtain ⟨z0, z1, z2, z3, z4, z5, z6⟩ := z
  simp only [brP, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination
      (x0 * y2 * z3 - x0 * y3 * z2 + x3 * y0 * z2 - x3 * y2 * z0 + x2 * y3 * z0 - x2 * y0 * z3)
        * two_eq_zero

theorem brP_four (x y : P) : brP x (brP x (brP x (brP x y))) = 0 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6⟩ := y
  simp [brP]

/-- The Lie ring: the type `P` with the bracket `brP`. -/
def L : Type := P

instance : AddCommGroup L := inferInstanceAs (AddCommGroup P)
instance : Fintype L := inferInstanceAs (Fintype P)
set_option synthInstance.maxSize 4096 in
instance : DecidableEq L := inferInstanceAs (DecidableEq P)
instance : Bracket L L := ⟨brP⟩

instance : LieRing L where
  add_lie := brP_add_left
  lie_add := brP_add_right
  lie_self := brP_self
  leibniz_lie := brP_leibniz

theorem nilp : LieRing.IsNilpotent L := by
  refine (LieModule.isNilpotent_iff_forall (R := ℤ) (L := L) (M := L)).mpr (fun x => ⟨4, ?_⟩)
  ext y
  exact brP_four x y

theorem card_L : Nat.card L = 128 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem card_pairs : Nat.card {xy : L × L // ⁅xy.1, xy.2⁆ = 0} = 2368 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

end OMA.X_mo_228080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228080.main) := by
  intro H
  have h := H OMA.X_mo_228080.L OMA.X_mo_228080.nilp
  rw [OMA.X_mo_228080.card_L, OMA.X_mo_228080.card_pairs] at h
  omega
