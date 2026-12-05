import OMAStatements.S_mo_207096

open Set Finset OMA.S_mo_207096
open scoped Pointwise

namespace OMA.X_mo_207096

private def liftNat (n : ℕ) : (Fin n → ℕ) ↪ (Fin n → ℚ) :=
  ⟨fun x i => (x i : ℚ), fun x y h => funext fun i => by
    have he := congrFun h i
    change (x i : ℚ) = (y i : ℚ) at he
    exact_mod_cast he⟩

private lemma liftNat_add {n : ℕ} (x y : Fin n → ℕ) :
    liftNat n (x + y) = liftNat n x + liftNat n y := by
  funext i
  exact Nat.cast_add _ _

private lemma hull_eq {n : ℕ} (A : Finset (Fin n → ℕ)) :
    NP A = convexHull ℚ (↑(A.map (liftNat n)) : Set (Fin n → ℚ)) + Set.Ici 0 := by
  classical
  let e := liftNat n
  change NP A = convexHull ℚ (↑(A.map e) : Set (Fin n → ℚ)) + Set.Ici 0
  have hcast (w : (Fin n → ℕ) → ℚ) (j : Fin n) :
      (∑ a ∈ A, w a • e a) j = ∑ a ∈ A, w a * (a j : ℚ) := by
    rw [Finset.sum_apply]
    rfl
  ext v
  constructor
  · rintro ⟨hv, c, hc, hsum, hle⟩
    let x := ∑ a ∈ A, c a • e a
    refine ⟨x, Finset.mem_convexHull'.mpr ?_, v - x, ?_, add_sub_cancel _ _⟩
    · let w := Function.extend e c (fun _ => 0)
      have he (a : Fin n → ℕ) : w (e a) = c a := e.injective.extend_apply _ _ _
      refine ⟨w, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
        rw [he]
        exact hc a ha
      · rw [sum_map]
        simpa only [he] using hsum
      · rw [sum_map]
        simp only [he, x]
    · change 0 ≤ v - x
      intro j
      change 0 ≤ v j - x j
      rw [sub_nonneg]
      change (∑ a ∈ A, c a • e a) j ≤ v j
      rw [hcast]
      exact hle j
  · rintro ⟨x, hx, u, hu, rfl⟩
    change 0 ≤ u at hu
    obtain ⟨w, hw, hsum, he⟩ := Finset.mem_convexHull'.mp hx
    rw [sum_map] at hsum he
    have hweights (a : Fin n → ℕ) (ha : a ∈ A) : 0 ≤ w (e a) :=
      hw _ (mem_map.mpr ⟨a, ha, rfl⟩)
    have hnonneg (j : Fin n) : 0 ≤ x j := by
      rw [← he, hcast]
      exact sum_nonneg fun a ha => mul_nonneg (hweights a ha) (Nat.cast_nonneg _)
    refine ⟨fun j => add_nonneg (hnonneg j) (hu j), w ∘ e, hweights, hsum, fun j => ?_⟩
    rw [← hcast]
    change (∑ a ∈ A, w (e a) • e a) j ≤ x j + u j
    rw [he]
    exact le_add_of_nonneg_right (hu j)

private lemma generators_add {n : ℕ} (A B : Finset (Fin n → ℕ)) :
    (↑((A + B).map (liftNat n)) : Set (Fin n → ℚ)) =
      (↑(A.map (liftNat n)) : Set (Fin n → ℚ)) + ↑(B.map (liftNat n)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hu
    exact ⟨_, Finset.mem_map.mpr ⟨a, ha, rfl⟩, _, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
      (liftNat_add a b).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_map.mpr ⟨a + b, Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩, liftNat_add a b⟩

private lemma polyhedron_add {n : ℕ} (A B : Finset (Fin n → ℕ)) :
    NP (A + B) = NP A + NP B := by
  have hc : (Set.Ici 0 : Set (Fin n → ℚ)) + Set.Ici 0 = Set.Ici 0 := by
    ext v
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      change 0 ≤ a at ha
      change 0 ≤ b at hb
      change 0 ≤ a + b
      exact add_nonneg ha hb
    · intro hv
      exact ⟨v, hv, 0, by simp, add_zero v⟩
  simp only [hull_eq, generators_add, convexHull_add]
  rw [add_add_add_comm (convexHull ℚ _) (Set.Ici 0), hc]

end OMA.X_mo_207096

open OMA.X_mo_207096

theorem OMA.solution : type_of% @OMA.S_mo_207096.main := by
  intro n A B
  have cv (D : Finset (Fin n → ℕ)) : Convex ℚ (NP D) := by
    rw [hull_eq]
    exact (convex_convexHull _ _).add (convex_Ici _)
  have htwo (D : Finset (Fin n → ℕ)) : NP D + NP D = (2 : ℚ) • NP D := by
    simpa only [one_smul, one_add_one_eq_two] using ((cv D).add_smul (p := 1) (q := 1) zero_le_one zero_le_one).symm
  have hthree : NP B + NP B + NP B = (3 : ℚ) • NP B := by
    rw [htwo]
    simpa only [one_smul, show (2 : ℚ) + 1 = 3 by norm_num] using ((cv B).add_smul (p := 2) (q := 1) (by norm_num) zero_le_one).symm
  simp only [polyhedron_add]
  rw [hthree, htwo]
  ext v
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ => ⟨x, hx, y, hy, h.symm⟩,
    fun ⟨x, hx, y, hy, h⟩ => ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h.symm⟩⟩
