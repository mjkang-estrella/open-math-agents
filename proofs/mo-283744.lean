import OMAStatements.S_mo_283744

open Finset

namespace OMA.S_mo_283744

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `Mx W y i` is the maximum of `y` over the allowed columns `W i` of row `i`, and `0`
if row `i` has no allowed column. -/
noncomputable def Mx (W : ι → Finset κ) (y : κ → ℝ) (i : ι) : ℝ :=
  if h : (W i).Nonempty then (W i).sup' h y else 0

lemma Mx_of_nonempty {W : ι → Finset κ} {y : κ → ℝ} {i : ι} (h : (W i).Nonempty) :
    Mx W y i = (W i).sup' h y := by
  unfold Mx; rw [dif_pos h]

lemma le_Mx {W : ι → Finset κ} {y : κ → ℝ} {i : ι} {j : κ} (hj : j ∈ W i) : y j ≤ Mx W y i := by
  have h : (W i).Nonempty := ⟨j, hj⟩
  rw [Mx_of_nonempty h]
  exact Finset.le_sup' (s := W i) (f := y) hj

lemma Mx_nonneg {W : ι → Finset κ} {y : κ → ℝ} (hy : ∀ j, 0 ≤ y j) (i : ι) : 0 ≤ Mx W y i := by
  by_cases h : (W i).Nonempty
  · rw [Mx_of_nonempty h]
    exact (hy _).trans (Finset.le_sup' (s := W i) (f := y) h.choose_spec)
  · unfold Mx; rw [dif_neg h]

lemma sum_option {α : Type*} [Fintype α] (f : Option α → ℝ) :
    ∑ i, f i = f none + ∑ i, f (some i) := by
  classical
  have h : (Finset.univ : Finset (Option α)) = insert none (Finset.univ.image some) := by
    ext i; cases i <;> simp
  rw [h, Finset.sum_insert (by simp), Finset.sum_image]
  intro x _ y _ hxy
  exact Option.some.inj hxy

/-- The dual inequality: if the support condition holds and `∑ r = ∑ s`, then for every
`y ≥ 0`, `∑ s_j * y_j ≤ ∑ r_i * max_{j ∈ W i} y_j`.  Induction on the number of columns,
splitting off a column attaining the maximum of `y` (and absorbing the possible surplus of
column mass in an extra dummy row). -/
private lemma dual_aux (N : ℕ) :
    ∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (r : ι → ℝ) (s : κ → ℝ) (W : ι → Finset κ),
      Fintype.card κ ≤ N →
      (∀ i, 0 ≤ r i) → (∀ j, 0 ≤ s j) → ∑ i, r i = ∑ j, s j →
      (∀ (K : Finset ι) (L : Finset κ), (∀ i ∈ K, W i ⊆ L) → ∑ i ∈ K, r i ≤ ∑ j ∈ L, s j) →
      ∀ (y : κ → ℝ), (∀ j, 0 ≤ y j) →
      ∑ j, s j * y j ≤ ∑ i, r i * Mx W y i := by
  induction N with
  | zero =>
      intro ι κ _ _ _ _ r s W hN hr hs hsum H y hy
      have hcard : Fintype.card κ = 0 := Nat.le_zero.mp hN
      haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
      have hW : ∀ i, Mx W y i = 0 := by
        intro i
        have h : ¬ (W i).Nonempty := by
          rintro ⟨j, -⟩; exact isEmptyElim j
        unfold Mx; rw [dif_neg h]
      simp only [hW, mul_zero]
      simp
  | succ N ih =>
      intro ι κ _ _ _ _ r s W hN hr hs hsum H y hy
      by_cases hκ : Nonempty κ
      · haveI := hκ
        obtain ⟨j0, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset κ) y Finset.univ_nonempty
        set K0 : Finset ι := Finset.univ.filter (fun i => j0 ∈ W i) with hK0def
        set κ' : Finset κ := Finset.univ.erase j0 with hκ'def
        set ι' : Finset ι := Finset.univ \ K0 with hι'def
        set y' : κ' → ℝ := fun j => y j.1 with hy'def
        set s' : κ' → ℝ := fun j => s j.1 with hs'def
        set r' : ι' → ℝ := fun i => r i.1 with hr'def
        set W' : ι' → Finset κ' := fun i => (W i.1).subtype (fun j => j ∈ κ') with hW'def
        have hcard' : Fintype.card κ' ≤ N := by
          have h1 : Fintype.card κ' = κ'.card := Fintype.card_coe κ'
          have h2 : κ'.card = Fintype.card κ - 1 := by
            rw [hκ'def]; exact Finset.card_erase_of_mem (Finset.mem_univ j0)
          have h3 : 0 < Fintype.card κ := Fintype.card_pos
          omega
        have H' : ∀ (K : Finset ι') (L : Finset κ'), (∀ i ∈ K, W' i ⊆ L) →
            ∑ i ∈ K, r' i ≤ ∑ j ∈ L, s' j := by
          intro K L hsub
          have hKsum : ∑ i ∈ K, r' i = ∑ i ∈ K.image (Subtype.val : ι' → ι), r i := by
            have h := Finset.sum_image (f := r) (g := (Subtype.val : ι' → ι)) (s := K)
              (fun x _ y _ hxy => Subtype.ext hxy)
            rw [h]
          have hLsum : ∑ j ∈ L, s' j = ∑ j ∈ L.image (Subtype.val : κ' → κ), s j := by
            have h := Finset.sum_image (f := s) (g := (Subtype.val : κ' → κ)) (s := L)
              (fun x _ y _ hxy => Subtype.ext hxy)
            rw [h]
          have hsubm : ∀ i ∈ K.image (Subtype.val : ι' → ι),
              W i ⊆ L.image (Subtype.val : κ' → κ) := by
            intro i hi
            obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
            intro j hj
            have hji : j ≠ j0 := by
              intro h
              have : j0 ∈ W i'.1 := h ▸ hj
              exact (Finset.mem_sdiff.mp i'.2).2 (by simpa [hK0def] using this)
            have hj' : (⟨j, by simp [hκ'def, hji]⟩ : κ') ∈ W' i' := by
              rw [hW'def, Finset.mem_subtype]
              exact hj
            exact Finset.mem_image.mpr ⟨⟨j, by simp [hκ'def, hji]⟩, hsub i' hi' hj', rfl⟩
          have := H _ _ hsubm
          rw [hKsum, hLsum]
          exact this
        have hr' : ∀ i, 0 ≤ r' i := fun i => hr i.1
        have hs' : ∀ j, 0 ≤ s' j := fun j => hs j.1
        have hy' : ∀ j, 0 ≤ y' j := fun j => hy j.1
        -- total identities
        have hsumK0 : ∑ i ∈ K0, r i + ∑ i : ι', r' i = ∑ i, r i := by
          have h1 : ∑ i ∈ K0, r i + ∑ i ∈ (Finset.univ \ K0 : Finset ι), r i = ∑ i, r i := by
            have hmain := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
              (fun i => j0 ∈ W i) (fun i => r i)
            have hEq : (Finset.univ : Finset ι).filter (fun i => ¬ (j0 ∈ W i))
                = (Finset.univ \ K0 : Finset ι) := by
              ext i; simp [hK0def]
            rw [hEq] at hmain
            linarith [hmain]
          have h2 : ∑ i : ι', r' i = ∑ i ∈ (Finset.univ \ K0 : Finset ι), r i := by
            rw [Finset.sum_coe_sort (s := (Finset.univ \ K0 : Finset ι)) (f := fun i : ι => r i)]
          linarith [h1, h2]
        have hsumk : s j0 + ∑ j : κ', s' j = ∑ j, s j := by
          have h1 : s j0 + ∑ j ∈ (Finset.univ.erase j0 : Finset κ), s j = ∑ j, s j :=
            Finset.add_sum_erase (Finset.univ : Finset κ) (fun j => s j) (Finset.mem_univ j0)
          have h2 : ∑ j : κ', s' j = ∑ j ∈ (Finset.univ.erase j0 : Finset κ), s j := by
            rw [Finset.sum_coe_sort (s := κ') (f := fun j : κ => s j)]
          linarith [h1, h2]
        have hj0le : s j0 ≤ ∑ i ∈ K0, r i := by
          have hsub : ∀ i ∈ (Finset.univ \ K0 : Finset ι), W i ⊆ (Finset.univ.erase j0 : Finset κ) := by
            intro i hi j hj
            have hj0 : j0 ∉ W i := by
              have hig : i ∉ K0 := (Finset.mem_sdiff.mp hi).2
              intro hc; exact hig (by simp [hK0def, hc])
            rw [Finset.mem_erase]
            exact ⟨by rintro rfl; exact hj0 hj, Finset.mem_univ j⟩
          have hres := H _ _ hsub
          have hcomp : ∑ i ∈ (Finset.univ \ K0 : Finset ι), r i = ∑ i, r i - ∑ i ∈ K0, r i := by
            have h := Finset.sum_sdiff (s₁ := K0) (s₂ := (Finset.univ : Finset ι))
              (f := fun i => r i) (Finset.subset_univ K0)
            linarith
          have herase : ∑ j ∈ (Finset.univ.erase j0 : Finset κ), s j = ∑ j, s j - s j0 := by
            have h := Finset.add_sum_erase (s := (Finset.univ : Finset κ)) (f := fun j => s j)
              (a := j0) (Finset.mem_univ j0)
            linarith
          rw [hcomp, herase] at hres
          linarith
        have hslack : 0 ≤ ∑ j : κ', s' j - ∑ i : ι', r' i := by
          linarith [hsumK0, hsumk, hsum, hj0le]
        have hsj0eq : s j0 = (∑ i ∈ K0, r i) - (∑ j : κ', s' j - ∑ i : ι', r' i) := by
          linarith
        -- augmented residual problem, with a dummy row carrying the surplus
        let Waug : Option ι' → Finset κ' := fun i => Option.rec Finset.univ W' i
        let raug : Option ι' → ℝ := fun i => Option.rec (∑ j : κ', s' j - ∑ i : ι', r' i) r' i
        have hraug : ∀ i, 0 ≤ raug i := by
          intro i; cases i with
          | none => exact hslack
          | some i => exact hr' i
        have hsumaug : ∑ i : Option ι', raug i = ∑ j : κ', s' j := by
          rw [sum_option]
          simp only [raug]
          ring
        have Haug : ∀ (K : Finset (Option ι')) (L : Finset κ'),
            (∀ i ∈ K, Waug i ⊆ L) → ∑ i ∈ K, raug i ≤ ∑ j ∈ L, s' j := by
          intro K L hsub
          by_cases hnone : none ∈ K
          · have hL : L = Finset.univ := by
              have h1 := hsub none hnone
              simp only [Waug, Finset.univ_subset_iff] at h1
              exact h1
            subst hL
            calc ∑ i ∈ K, raug i ≤ ∑ i : Option ι', raug i :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
                    (fun i _ _ => hraug i)
              _ = ∑ j : κ', s' j := hsumaug
          · set K' : Finset ι' := Finset.univ.filter (fun a => some a ∈ K) with hK'def
            have hbij : ∑ a ∈ K', r' a = ∑ o ∈ K, raug o := by
              refine Finset.sum_bij (fun (a : ι') (_ : a ∈ K') => (some a : Option ι')) ?_ ?_ ?_ ?_
              · intro a ha; exact (Finset.mem_filter.mp ha).2
              · intro a _ b _ h; exact Option.some.inj h
              · intro o ho
                cases o with
                | none => exact absurd ho hnone
                | some a => exact ⟨a, by simp [hK'def, ho], rfl⟩
              · intro a _; simp [raug]
            have hsub' : ∀ a ∈ K', W' a ⊆ L := by
              intro a ha
              have h1 := hsub (some a) (Finset.mem_filter.mp ha).2
              simpa [Waug] using h1
            have := H' K' L hsub'
            linarith [this, hbij]
        have IHaug := ih raug s' Waug hcard' hraug hs' hsumaug Haug y' hy'
        have hAugsplit : ∑ i : Option ι', raug i * Mx Waug y' i
            = (∑ i : ι', r' i * Mx W' y' i)
              + (∑ j : κ', s' j - ∑ i : ι', r' i) * Mx Waug y' none := by
          rw [sum_option]
          simp only [raug]
          have h1 : (∑ i : ι', raug (some i) * Mx Waug y' (some i))
              = ∑ i : ι', r' i * Mx W' y' i := rfl
          rw [h1]
          ring
        have hMnone_le : Mx Waug y' none ≤ y j0 := by
          by_cases hne : (Waug none).Nonempty
          · rw [Mx_of_nonempty (W := Waug) (y := y') (i := none) hne]
            exact Finset.sup'_le _ _ (fun j _ => hmax j.1 (Finset.mem_univ j.1))
          · unfold Mx
            rw [dif_neg hne]
            exact hy j0
        -- (1) Mx W y = y j0 on K0
        have hMxK0 : ∀ i ∈ K0, Mx W y i = y j0 := by
          intro i hi
          have hmem : j0 ∈ W i := by
            have := (Finset.mem_filter.mp hi).2
            simpa using this
          have hne : (W i).Nonempty := ⟨j0, hmem⟩
          rw [Mx_of_nonempty hne]
          refine le_antisymm ?_ ?_
          · exact Finset.sup'_le _ _ (fun j _ => hmax j (Finset.mem_univ j))
          · exact Finset.le_sup' (s := W i) (f := y) hmem
        -- (2) Mx W y agrees with Mx W' y' on the complement
        have hMxnot : ∀ (i' : ι'), Mx W y i'.1 = Mx W' y' i' := by
          intro i'
          have hi : i'.1 ∉ K0 := by
            have hh : i'.1 ∈ (Finset.univ \ K0 : Finset ι) := by
              simpa only [hι'def] using i'.2
            exact (Finset.mem_sdiff.mp hh).2
          have hj0 : j0 ∉ W i'.1 := by
            intro hc; exact hi (by simp [hK0def, hc])
          by_cases hne : (W i'.1).Nonempty
          · have hne' : (W' i').Nonempty := by
              obtain ⟨j, hj⟩ := hne
              have hji : j ≠ j0 := by rintro rfl; exact hj0 hj
              exact ⟨⟨j, by simp [hκ'def, hji]⟩, by rw [hW'def, Finset.mem_subtype]; exact hj⟩
            rw [Mx_of_nonempty hne, Mx_of_nonempty hne']
            refine le_antisymm ?_ ?_
            · exact Finset.sup'_le _ _ (fun j hj => by
                have hji : j ≠ j0 := by rintro rfl; exact hj0 hj
                have hj' : (⟨j, by simp [hκ'def, hji]⟩ : κ') ∈ W' i' := by
                  rw [hW'def, Finset.mem_subtype]; exact hj
                exact Finset.le_sup' (s := W' i') (f := y') hj')
            · exact Finset.sup'_le _ _ (fun j' hj' => by
                rw [hW'def, Finset.mem_subtype] at hj'
                exact Finset.le_sup' (s := W i'.1) (f := y) hj')
          · have hne' : ¬ (W' i').Nonempty := by
              rintro ⟨j', hj'⟩
              rw [hW'def, Finset.mem_subtype] at hj'
              exact hne ⟨j'.1, hj'⟩
            unfold Mx
            rw [dif_neg hne, dif_neg hne']

        -- sum decompositions
        have hLHS : ∑ j, s j * y j = s j0 * y j0 + ∑ j : κ', s' j * y' j := by
          have h1 := Finset.add_sum_erase (Finset.univ : Finset κ) (fun j => s j * y j) (Finset.mem_univ j0)
          have h2 : ∑ j : κ', s' j * y' j
              = ∑ j ∈ (Finset.univ.erase j0 : Finset κ), s j * y j := by
            rw [Finset.sum_coe_sort (s := κ') (f := fun j : κ => s j * y j)]
          linarith [h1, h2]
        have hRHS : ∑ i, r i * Mx W y i
            = (∑ i ∈ K0, r i) * y j0 + ∑ i : ι', r' i * Mx W' y' i := by
          have hsplit : ∑ i, r i * Mx W y i
              = ∑ i ∈ K0, r i * Mx W y i
                + ∑ i ∈ (Finset.univ \ K0 : Finset ι), r i * Mx W y i := by
            have hmain := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
              (fun i => j0 ∈ W i) (fun i => r i * Mx W y i)
            have hEq : (Finset.univ : Finset ι).filter (fun i => ¬ (j0 ∈ W i))
                = (Finset.univ \ K0 : Finset ι) := by
              ext i; simp [hK0def]
            rw [hEq] at hmain
            linarith [hmain]
          have hK0eq : ∑ i ∈ K0, r i * Mx W y i = (∑ i ∈ K0, r i) * y j0 := by
            rw [Finset.sum_congr rfl (fun i hi => by rw [hMxK0 i hi]), Finset.sum_mul]
          have hcompeq : ∑ i ∈ (Finset.univ \ K0 : Finset ι), r i * Mx W y i
              = ∑ i : ι', r' i * Mx W' y' i := by
            have hR : ∑ i : ι', r' i * Mx W' y' i = ∑ i ∈ ι', r i * Mx W y i := by
              have h1 : ∑ i : ι', r' i * Mx W' y' i = ∑ i : ι', r i.1 * Mx W y i.1 := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                show r' i * Mx W' y' i = r i.1 * Mx W y i.1
                rw [← hMxnot i]
              rw [h1, Finset.sum_coe_sort (s := ι') (f := fun i : ι => r i * Mx W y i)]
            have hL : ∑ i ∈ (Finset.univ \ K0 : Finset ι), r i * Mx W y i
                = ∑ i ∈ ι', r i * Mx W y i := by
              rw [hι'def]
            rw [hR, hL]
          calc ∑ i, r i * Mx W y i
              = ∑ i ∈ K0, r i * Mx W y i
                + ∑ i ∈ (Finset.univ \ K0 : Finset ι), r i * Mx W y i := hsplit
            _ = (∑ i ∈ K0, r i) * y j0
                + ∑ i ∈ (Finset.univ \ K0 : Finset ι), r i * Mx W y i := by rw [hK0eq]
            _ = (∑ i ∈ K0, r i) * y j0 + ∑ i : ι', r' i * Mx W' y' i := by rw [hcompeq]
        rw [hLHS, hRHS]
        -- final arithmetic
        have hIH' : ∑ j : κ', s' j * y' j
            ≤ ∑ i : ι', r' i * Mx W' y' i + (∑ j : κ', s' j - ∑ i : ι', r' i) * y j0 := by
          have h4 : (∑ j : κ', s' j - ∑ i : ι', r' i) * Mx Waug y' none
              ≤ (∑ j : κ', s' j - ∑ i : ι', r' i) * y j0 :=
            mul_le_mul_of_nonneg_left hMnone_le hslack
          linarith [IHaug, hAugsplit, h4]
        have hsj0y : s j0 * y j0
            = ((∑ i ∈ K0, r i) - (∑ j : κ', s' j - ∑ i : ι', r' i)) * y j0 := by
          rw [hsj0eq]
        nlinarith [hIH', hsj0y]
      · haveI : IsEmpty κ := not_nonempty_iff.mp hκ
        have hW : ∀ i, Mx W y i = 0 := by
          intro i
          have h : ¬ (W i).Nonempty := by
            rintro ⟨j, -⟩; exact isEmptyElim j
          unfold Mx; rw [dif_neg h]
        have hempty : (Finset.univ : Finset κ) = ∅ := Finset.univ_eq_empty
        simp [hW, hempty]

/-- Finite transportation theorem with forbidden positions (the "pattern contained in `W`"
form of Brualdi's Theorem 8.1.7), proved by LP duality (Hahn-Banach separation + `dual_aux`). -/
theorem finite_exists {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (r : ι → ℝ) (s : κ → ℝ) (W : ι → Finset κ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j) (hsum : ∑ i, r i = ∑ j, s j)
    (H : ∀ (K : Finset ι) (L : Finset κ), (∀ i ∈ K, W i ⊆ L) → ∑ i ∈ K, r i ≤ ∑ j ∈ L, s j) :
    ∃ a : ι → κ → ℝ, (∀ i j, 0 ≤ a i j) ∧ (∀ i, ∑ j, a i j = r i) ∧
      (∀ j, ∑ i, a i j = s j) ∧ (∀ i j, a i j ≠ 0 → j ∈ W i) := by
  classical
  rcases isEmpty_or_nonempty κ with hκe | hκ
  · have hr0 : ∀ i, r i = 0 := by
      have hsum0 : ∑ i, r i = 0 := by simpa using hsum
      intro i
      have hle : r i ≤ ∑ i, r i :=
        Finset.single_le_sum (f := r) (fun i _ => hr i) (Finset.mem_univ i)
      exact le_antisymm (hle.trans_eq hsum0) (hr i)
    exact ⟨fun i j => isEmptyElim j, fun i j => isEmptyElim j, fun i => by simp [hr0 i],
      fun j => isEmptyElim j, fun i j => isEmptyElim j⟩
  · have hzero : ∀ i, W i = ∅ → r i = 0 := by
      intro i hi
      have h := H {i} ∅ (by
        intro k hk
        rw [Finset.mem_singleton] at hk
        subst hk
        simp [hi])
      exact le_antisymm (by simpa using h) (hr i)
    -- the dual inequality for arbitrary y, by shifting to y ≥ 0
    have dualall : ∀ y : κ → ℝ, ∑ j, s j * y j ≤ ∑ i, r i * Mx W y i := by
      intro y
      obtain ⟨jmax, -, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset κ)
        (fun j => -y j) Finset.univ_nonempty
      set c : ℝ := -y jmax with hc
      have hyc : ∀ j, 0 ≤ y j + c := by
        intro j
        have := hjmax j (Finset.mem_univ j)
        rw [hc]; linarith
      have hd := dual_aux (Fintype.card κ) r s W (le_refl _) hr hs hsum H
        (fun j => y j + c) hyc
      have hsup : ∀ i, Mx W (fun j => y j + c) i
          = Mx W y i + (if (W i).Nonempty then c else 0) := by
        intro i
        by_cases hWi : (W i).Nonempty
        · rw [Mx_of_nonempty hWi, Mx_of_nonempty hWi, if_pos hWi]
          refine le_antisymm ?_ ?_
          · exact Finset.sup'_le _ _ (fun j hj => by
              have := Finset.le_sup' (s := W i) (f := y) hj; linarith)
          · obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' hWi y
            rw [heq]
            exact Finset.le_sup' (s := W i) (f := fun j => y j + c) hj
        · simp [Mx, hWi]
      simp_rw [hsup] at hd
      have hL : ∑ j, s j * (y j + c) = ∑ j, s j * y j + c * ∑ j, s j := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      have hR : ∑ i, r i * (Mx W y i + (if (W i).Nonempty then c else 0))
          = ∑ i, r i * Mx W y i + ∑ i, r i * (if (W i).Nonempty then c else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hL, hR] at hd
      have h0 : ∑ i, r i * (if (W i).Nonempty then c else 0) = c * ∑ i, r i := by
        have hz : ∀ i, ¬ (W i).Nonempty → r i = 0 := by
          intro i hi
          exact hzero i (Finset.not_nonempty_iff_eq_empty.mp hi)
        have h1 : ∀ i, r i * (if (W i).Nonempty then c else 0) = r i * c := by
          intro i; split_ifs with h
          · ring
          · rw [hz i h]; ring
        simp only [h1, ← Finset.sum_mul]
        ring
      rw [h0, hsum] at hd
      linarith only [hd]
    -- the feasible set and the column-sum map
    let P : Set (ι → κ → ℝ) :=
      {a | (∀ i j, 0 ≤ a i j) ∧ (∀ i, ∑ j, a i j = r i) ∧ (∀ i j, a i j ≠ 0 → j ∈ W i)}
    let F : (ι → κ → ℝ) → (κ → ℝ) := fun a j => ∑ i, a i j
    -- a distinguished allowed column for each row (arbitrary if the row has none)
    let pick : ι → κ := fun i => if h : (W i).Nonempty then h.choose else Classical.choice hκ
    have hpick : ∀ i, (W i).Nonempty → pick i ∈ W i := by
      intro i h; simp only [pick, dif_pos h]; exact h.choose_spec
    have hrow : ∀ i, W i = ∅ → r i = 0 := hzero
    have hPconv : Convex ℝ P := by
      rintro a ⟨ha1, ha2, ha3⟩ b ⟨hb1, hb2, hb3⟩ t u ht hu htu
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        exact add_nonneg (mul_nonneg ht (ha1 i j)) (mul_nonneg hu (hb1 i j))
      · intro i
        have hpt : ∀ j, (t • a + u • b) i j = t * a i j + u * b i j := by
          intro j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ha2 i, hb2 i]
        rw [← add_mul, htu, one_mul]
      · intro i j hne
        by_contra hcon
        apply hne
        have h1 : a i j = 0 := by
          by_contra hc; exact hcon (ha3 i j hc)
        have h2 : b i j = 0 := by
          by_contra hc; exact hcon (hb3 i j hc)
        simp [h1, h2]
    have hPclosed : IsClosed P := by
      have h1 : IsClosed {a : ι → κ → ℝ | ∀ i j, 0 ≤ a i j} := by
        rw [show {a : ι → κ → ℝ | ∀ i j, 0 ≤ a i j}
            = ⋂ i, ⋂ j, {a : ι → κ → ℝ | 0 ≤ a i j} by ext a; simp]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const (by continuity)
      have h2 : IsClosed {a : ι → κ → ℝ | ∀ i, ∑ j, a i j = r i} := by
        rw [show {a : ι → κ → ℝ | ∀ i, ∑ j, a i j = r i}
            = ⋂ i, {a : ι → κ → ℝ | ∑ j, a i j = r i} by ext a; simp]
        exact isClosed_iInter fun i => isClosed_eq (by continuity) continuous_const
      have h3 : IsClosed {a : ι → κ → ℝ | ∀ i j, a i j ≠ 0 → j ∈ W i} := by
        have hset : {a : ι → κ → ℝ | ∀ i j, a i j ≠ 0 → j ∈ W i}
            = ⋂ (p : {p : ι × κ // p.2 ∉ W p.1}), {a : ι → κ → ℝ | a p.1.1 p.1.2 = 0} := by
          ext a
          simp only [Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall, Prod.forall]
          constructor
          · intro h i j hj
            by_contra hc
            exact hj (h i j hc)
          · intro h i j hne
            by_contra hc
            exact hne (h i j hc)
        rw [hset]
        exact isClosed_iInter fun p => isClosed_eq (by continuity) continuous_const
      have hP : P = {a : ι → κ → ℝ | ∀ i j, 0 ≤ a i j}
          ∩ {a : ι → κ → ℝ | ∀ i, ∑ j, a i j = r i}
          ∩ {a : ι → κ → ℝ | ∀ i j, a i j ≠ 0 → j ∈ W i} := by
        ext a; simp only [P, Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]
      rw [hP, Set.inter_assoc]
      exact h1.inter (h2.inter h3)
    have hPcomp : IsCompact P := by
      have hbox : IsCompact (Set.Icc (0 : ι → κ → ℝ) (fun i _ => r i)) := isCompact_Icc
      refine hbox.of_isClosed_subset hPclosed ?_
      intro a ha
      obtain ⟨h1, h2, h3⟩ := ha
      refine Set.mem_Icc.mpr ⟨?_, ?_⟩
      · exact fun i j => h1 i j
      · intro i j
        have := Finset.single_le_sum (f := fun j => a i j) (fun j _ => h1 i j) (Finset.mem_univ j)
        rw [h2 i] at this
        exact this
    have hFcont : Continuous F := by
      rw [continuous_pi_iff]
      intro j
      exact continuous_finset_sum _ (fun i _ => by continuity)
    have hCconv : Convex ℝ (F '' P) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t u ht hu htu
      refine ⟨t • a + u • b, hPconv ha hb ht hu htu, ?_⟩
      ext j
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
    have hCclosed : IsClosed (F '' P) := (hPcomp.image hFcont).isClosed
    have hsC : s ∈ F '' P := by
      -- separation
      by_contra hmem
      obtain ⟨f, u, hlt, hlt2⟩ := geometric_hahn_banach_closed_point hCconv hCclosed hmem
      set y : κ → ℝ := fun j => f (Pi.single j (1 : ℝ)) with hy
      have hrepr : ∀ c : κ → ℝ, c = ∑ j, c j • (Pi.single j (1 : ℝ) : κ → ℝ) := by
        intro c; ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hcon; exact absurd (Finset.mem_univ k) hcon
      have hfc : ∀ c : κ → ℝ, f c = ∑ j, c j * y j := by
        intro c
        conv_lhs => rw [hrepr c]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul]
        simp [y, smul_eq_mul]
      have hfs : f s = ∑ j, s j * y j := hfc s
      have hfin : ∀ a, a ∈ P → f (F a) = ∑ i, ∑ j, a i j * y j := by
        intro a ha
        rw [hfc]
        simp only [F]
        rw [show ∑ j, (∑ i, a i j) * y j = ∑ j, ∑ i, a i j * y j by
          exact Finset.sum_congr rfl
            (fun j _ => Finset.sum_mul Finset.univ (fun i => a i j) (y j))]
        rw [Finset.sum_comm]
      -- attainment
      let jstar : ι → κ := fun i =>
        if h : (W i).Nonempty then (Finset.exists_mem_eq_sup' h y).choose else pick i
      have hjs : ∀ i, (W i).Nonempty → jstar i ∈ W i ∧ y (jstar i) = Mx W y i := by
        intro i h
        have hmem : jstar i ∈ W i := by
          simp only [jstar, dif_pos h]
          exact ((Finset.exists_mem_eq_sup' h y).choose_spec).1
        have heq : (W i).sup' h y = y (jstar i) := by
          simp only [jstar, dif_pos h]
          exact ((Finset.exists_mem_eq_sup' h y).choose_spec).2
        exact ⟨hmem, by rw [← heq, Mx_of_nonempty h]⟩
      have hmemP : (fun i j => if j = jstar i then r i else 0) ∈ P := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j; by_cases h : j = jstar i <;> simp [h, hr i]
        · intro i
          rw [Finset.sum_eq_single (jstar i)]
          · simp
          · intro b _ hb; simp [hb]
          · intro hcon; exact absurd (Finset.mem_univ (jstar i)) hcon
        · intro i j hne
          by_cases hW : (W i).Nonempty
          · have h1 : j = jstar i := by by_contra hc; simp [hc] at hne
            rw [h1]; exact (hjs i hW).1
          · have hri : r i = 0 := hrow i (Finset.not_nonempty_iff_eq_empty.mp hW)
            by_contra hc
            apply hne
            by_cases hji : j = jstar i
            · simp [if_pos hji, hri]
            · simp [if_neg hji]
      have hval : f (F (fun i j => if j = jstar i then r i else 0)) = ∑ i, r i * Mx W y i := by
        rw [hfin _ hmemP]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hW : (W i).Nonempty
        · rw [Finset.sum_eq_single (jstar i)]
          · simp [(hjs i hW).2]
          · intro b _ hb; simp [hb]
          · intro hcon; exact absurd (Finset.mem_univ (jstar i)) hcon
        · have hri : r i = 0 := hrow i (Finset.not_nonempty_iff_eq_empty.mp hW)
          have hMx0 : Mx W y i = 0 := by unfold Mx; rw [dif_neg hW]
          have hsum0 : ∑ j, (if j = jstar i then r i else 0) * y j = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            by_cases hji : j = jstar i
            · rw [if_pos hji, hri]; ring
            · rw [if_neg hji]; ring
          rw [hsum0, hri, hMx0]; ring
      have hatt : ∃ a, a ∈ P ∧ f (F a) = ∑ i, r i * Mx W y i :=
        ⟨(fun i j => if j = jstar i then r i else 0), hmemP, hval⟩

      -- contradiction
      obtain ⟨a0, ha0, hval⟩ := hatt
      have h1 : f (F a0) < u := hlt _ ⟨a0, ha0, rfl⟩
      have h3 : ∑ j, s j * y j ≤ ∑ i, r i * Mx W y i := dualall y
      linarith [h1, hlt2, hval, hfs, h3]
    obtain ⟨a, ha, hFa⟩ := hsC
    exact ⟨a, ha.1, ha.2.1, fun j => congrFun hFa j, ha.2.2⟩

private theorem small_multiplier {α : Type*} [Fintype α] (a b : α → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, a i = 0 → b i ≤ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, 0 ≤ t → t ≤ d → ∀ i, t * b i ≤ a i := by
  classical
  let bound : α → ℝ := fun i => if 0 < a i then a i / (|b i| + 1) else 1
  have hbound (i : α) : 0 < bound i := by
    unfold bound
    split_ifs <;> positivity
  have hsmall : ∀ S : Finset α, ∃ d : ℝ, 0 < d ∧ ∀ i ∈ S, d ≤ bound i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i S hi ih =>
        obtain ⟨d, hd, hle⟩ := ih
        refine ⟨min d (bound i), lt_min hd (hbound i), ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hle _ hj)
  obtain ⟨d, hd, hle⟩ := hsmall Finset.univ
  refine ⟨d, hd, ?_⟩
  intro t ht htd i
  by_cases hp : 0 < a i
  · have ht' := htd.trans (hle i (Finset.mem_univ i))
    rw [show bound i = a i / (|b i| + 1) by simp [bound, hp]] at ht'
    have hm := (le_div_iff₀ (by positivity : 0 < |b i| + 1)).mp ht'
    exact (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (b i)]) ht).trans hm
  · have hzero := le_antisymm (le_of_not_gt hp) (ha i)
    rw [hzero]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hz i hzero)

private theorem finite_exact {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (r : ι → ℝ) (s : κ → ℝ) (W : ι → Finset κ)
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j) (htotal : ∑ i, r i = ∑ j, s j)
    (H : ∀ (K : Finset ι) (L : Finset κ), (∀ i ∈ K, W i ⊆ L) →
      (∑ i ∈ K, r i) ≤ ∑ j ∈ L, s j ∧
      ((∑ i ∈ K, r i) = ∑ j ∈ L, s j → ∀ i ∉ K, ∀ j ∈ L, j ∉ W i)) :
    ∃ a : ι → κ → ℝ, (∀ i j, 0 ≤ a i j) ∧ (∀ i, ∑ j, a i j = r i) ∧
      (∀ j, ∑ i, a i j = s j) ∧ (∀ i j, 0 < a i j ↔ j ∈ W i) := by
  classical
  let B : ι → κ → ℝ := fun i j => if j ∈ W i then 1 else 0
  let R : ι → ℝ := fun i => ∑ j, B i j
  let C : κ → ℝ := fun j => ∑ i, B i j
  let Gap : Finset ι × Finset κ → Prop := fun p => ∀ i ∈ p.1, W i ⊆ p.2
  let slack : Finset ι × Finset κ → ℝ := fun p =>
    if Gap p then (∑ j ∈ p.2, s j) - ∑ i ∈ p.1, r i else 0
  let reserve : Finset ι × Finset κ → ℝ := fun p =>
    if Gap p then (∑ j ∈ p.2, C j) - ∑ i ∈ p.1, R i else 0
  have hslack (p) : 0 ≤ slack p := by
    unfold slack
    split_ifs with h
    · exact sub_nonneg.mpr (H p.1 p.2 h).1
    · exact le_rfl
  have hreserve (p) (hz : slack p = 0) : reserve p ≤ 0 := by
    by_cases h : Gap p
    · have heq : (∑ i ∈ p.1, r i) = ∑ j ∈ p.2, s j := by
        simp only [slack, if_pos h] at hz
        linarith
      have hoff := (H p.1 p.2 h).2 heq
      have hRC : (∑ i ∈ p.1, R i) = ∑ j ∈ p.2, C j := by
        calc
          (∑ i ∈ p.1, R i) = ∑ i ∈ p.1, ∑ j ∈ p.2, B i j := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            exact (Finset.sum_subset (Finset.subset_univ p.2)
              (fun j _ hj => if_neg (fun hw => hj (h i hi hw)))).symm
          _ = ∑ j ∈ p.2, ∑ i ∈ p.1, B i j := Finset.sum_comm
          _ = ∑ j ∈ p.2, C j := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            exact Finset.sum_subset (Finset.subset_univ p.1)
              (fun i _ hi => if_neg (hoff i hi j hj))
      simp [reserve, h, hRC]
    · simp [reserve, h]
  obtain ⟨dr, hdr, hlr⟩ := small_multiplier r R (fun i => (hr i).le)
    (fun i h => ((hr i).ne' h).elim)
  obtain ⟨dc, hdc, hlc⟩ := small_multiplier s C (fun j => (hs j).le)
    (fun j h => ((hs j).ne' h).elim)
  obtain ⟨dt, hdt, hlt⟩ := small_multiplier slack reserve hslack hreserve
  let e := min dr (min dc dt)
  have he : 0 < e := lt_min hdr (lt_min hdc hdt)
  let r' : ι → ℝ := fun i => r i - e * R i
  let s' : κ → ℝ := fun j => s j - e * C j
  have hr' (i) : 0 ≤ r' i := sub_nonneg.mpr (hlr e he.le (min_le_left _ _) i)
  have hs' (j) : 0 ≤ s' j :=
    sub_nonneg.mpr (hlc e he.le ((min_le_right _ _).trans (min_le_left _ _)) j)
  have ht' : ∑ i, r' i = ∑ j, s' j := by
    have hBC : (∑ i, R i) = ∑ j, C j := Finset.sum_comm
    simp only [r', s', Finset.sum_sub_distrib, ← Finset.mul_sum, htotal, hBC]
  have hH (K : Finset ι) (L : Finset κ) (h : ∀ i ∈ K, W i ⊆ L) :
      (∑ i ∈ K, r' i) ≤ ∑ j ∈ L, s' j := by
    have hh := hlt e he.le ((min_le_right _ _).trans (min_le_right _ _)) (K, L)
    have hgap : Gap (K, L) := h
    simp only [slack, reserve, if_pos hgap] at hh
    simp only [r', s', Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  obtain ⟨a, ha, har, hac, haw⟩ := finite_exists r' s' W hr' hs' ht' hH
  refine ⟨fun i j => a i j + e * B i j, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact add_nonneg (ha i j) (mul_nonneg he.le (by unfold B; split_ifs <;> norm_num))
  · intro i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, har, r', R]
    ring
  · intro j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hac, s', C]
    ring
  · intro i j
    by_cases hj : j ∈ W i
    · simp [B, hj, add_pos_of_nonneg_of_pos (ha i j) he]
    · have hz : a i j = 0 := not_not.mp (fun hn => hj (haw i j hn))
      simp [B, hj, hz]

private theorem sum_fibers {ι τ : Type*} [Fintype τ] (q : ι → τ) {f : ι → ℝ}
    (hf : Summable f) :
    (∑ t : τ, ∑' i : {i // q i = t}, f i) = ∑' i, f i := by
  let e := Equiv.sigmaFiberEquiv q
  have hs : Summable (f ∘ e) := e.summable_iff.mpr hf
  calc
    (∑ t : τ, ∑' i : {i // q i = t}, f i) =
        ∑' t : τ, ∑' i : {i // q i = t}, f i := (tsum_fintype _).symm
    _ = ∑' p, f (e p) := hs.tsum_sigma.symm
    _ = ∑' i, f i := e.tsum_eq f

private theorem cuts_necessary {n : ℕ} (r : ℕ → ℝ) (s : Fin n → ℝ)
    (W : ℕ → Finset (Fin n)) (a : ℕ → Fin n → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (har : ∀ i, ∑ j, a i j = r i)
    (hac : ∀ j, Summable (fun i => a i j) ∧ (∑' i, a i j) = s j)
    (haw : ∀ i j, 0 < a i j ↔ j ∈ W i) : CutCondition r s W := by
  classical
  intro K L hKL
  let Kc : Set ℕ := Kᶜ
  have hin (i : K) : (∑ j ∈ L, a i j) = r i := by
    rw [← har]
    refine Finset.sum_subset (Finset.subset_univ L) (fun j _ hj => ?_)
    exact le_antisymm (le_of_not_gt (fun h => hj (hKL i i.2 ((haw i j).mp h)))) (ha i j)
  have hrow : (∑' i : K, r i) = ∑ j ∈ L, ∑' i : K, a i j := by
    simp_rw [← hin]
    exact Summable.tsum_finsetSum (fun j _ => (hac j).1.subtype (· ∈ K))
  have hmass : (∑' i : K, r i) + (∑ j ∈ L, ∑' i : Kc, a i j) = ∑ j ∈ L, s j := by
    rw [hrow, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ =>
      ((hac j).1.tsum_subtype_add_tsum_subtype_compl K).trans (hac j).2)
  have hout (j : Fin n) : 0 ≤ ∑' i : Kc, a i j := tsum_nonneg (fun i => ha i j)
  have hnonneg : 0 ≤ ∑ j ∈ L, ∑' i : Kc, a i j := Finset.sum_nonneg (fun j _ => hout j)
  refine ⟨by linarith, ?_, ?_⟩
  · intro heq i hi j hj hw
    have htotal : (∑ j ∈ L, ∑' i : Kc, a i j) = 0 := by linarith
    have hjzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ L) => hout j)).mp
      htotal j hj
    have hle := ((hac j).1.subtype (· ∈ Kc)).le_tsum (⟨i, hi⟩ : Kc)
      (fun (b : Kc) _ => ha b j)
    have hpos := (haw i j).mpr hw
    change a i j ≤ ∑' i : Kc, a i j at hle
    linarith
  · intro hoff
    have hz (j : Fin n) (hj : j ∈ L) : (∑' i : Kc, a i j) = 0 := by
      have hterm (i : Kc) : a i j = 0 :=
        le_antisymm (le_of_not_gt (fun h => hoff i i.2 j hj ((haw i j).mp h))) (ha i j)
      simp [hterm]
    have hsum : (∑ j ∈ L, ∑' i : Kc, a i j) = 0 := Finset.sum_eq_zero hz
    linarith

private theorem cuts_sufficient {n : ℕ} (r : ℕ → ℝ) (s : Fin n → ℝ)
    (W : ℕ → Finset (Fin n)) (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j)
    (hsr : Summable r) (htotal : (∑' i, r i) = ∑ j, s j) (H : CutCondition r s W) :
    ∃ a : ℕ → Fin n → ℝ, (∀ i j, 0 ≤ a i j) ∧ (∀ i, ∑ j, a i j = r i) ∧
      (∀ j, Summable (fun i => a i j) ∧ (∑' i, a i j) = s j) ∧
      (∀ i j, 0 < a i j ↔ j ∈ W i) := by
  classical
  let T := Set.range W
  letI : Fintype T := Fintype.ofFinite T
  let q : ℕ → T := fun i => ⟨W i, i, rfl⟩
  let P : T → Finset (Fin n) := Subtype.val
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨i, hi⟩ := t.2
    exact ⟨i, Subtype.ext hi⟩
  let R : T → ℝ := fun t => ∑' i : {i // q i = t}, r i
  have hRpos (t : T) : 0 < R t := by
    obtain ⟨i, hi⟩ := hq t
    exact (hr i).trans_le
      ((hsr.subtype (fun i => q i = t)).le_tsum ⟨i, hi⟩ (fun j _ => (hr j).le))
  have hRT : (∑ t, R t) = ∑ j, s j := (sum_fibers q hsr).trans htotal
  have hfinite (K : Finset T) (L : Finset (Fin n)) (hKL : ∀ t ∈ K, P t ⊆ L) :
      (∑ t ∈ K, R t) ≤ ∑ j ∈ L, s j ∧
      ((∑ t ∈ K, R t) = ∑ j ∈ L, s j → ∀ t ∉ K, ∀ j ∈ L, j ∉ P t) := by
    let U : Set ℕ := {i | q i ∈ K}
    have hsumU : (∑' i : U, r i) = ∑ t ∈ K, R t := by
      calc
        (∑' i : U, r i) = ∑' i, U.indicator r i := tsum_subtype U r
        _ = ∑ t : T, ∑' i : {i // q i = t}, U.indicator r i :=
          (sum_fibers q (hsr.indicator U)).symm
        _ = ∑ t : T, if t ∈ K then R t else 0 := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          by_cases ht : t ∈ K
          · rw [if_pos ht]
            apply tsum_congr
            intro i
            have hi : i.val ∈ U := by
              change q i.val ∈ K
              rwa [i.2]
            exact Set.indicator_of_mem hi r
          · rw [if_neg ht]
            have hz (i : {i // q i = t}) : U.indicator r i = 0 :=
              Set.indicator_of_notMem (s := U) (a := i.val) (fun hi => by
                change q i.val ∈ K at hi
                exact ht (i.2 ▸ hi)) r
            simp [hz]
        _ = ∑ t ∈ K, R t := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hU (i : ℕ) (hi : i ∈ U) : W i ⊆ L := hKL (q i) hi
    obtain ⟨hle, heq⟩ := H U L hU
    rw [hsumU] at hle heq
    refine ⟨hle, fun h t ht j hj => ?_⟩
    obtain ⟨i, hi⟩ := hq t
    have hni : i ∉ U := fun hmem => ht (hi ▸ hmem)
    have hout := (heq.mp h) i hni j hj
    rw [← hi]
    exact hout
  obtain ⟨b, hb, hbr, hbc, hbw⟩ := finite_exact R s P hRpos hs hRT hfinite
  let a : ℕ → Fin n → ℝ := fun i j => (b (q i) j / R (q i)) * r i
  have ha (i j) : 0 ≤ a i j :=
    mul_nonneg (div_nonneg (hb _ _) (hRpos _).le) (hr _).le
  have har (i) : ∑ j, a i j = r i := by
    simp only [a, ← Finset.sum_mul, ← Finset.sum_div, hbr,
      div_self (hRpos (q i)).ne', one_mul]
  refine ⟨a, ha, har, ?_, ?_⟩
  · intro j
    have hsa : Summable (fun i => a i j) := Summable.of_nonneg_of_le (fun i => ha i j)
      (fun i => (Finset.single_le_sum
        (f := a i) (fun k _ => ha i k) (Finset.mem_univ j)).trans_eq (har i)) hsr
    refine ⟨hsa, ?_⟩
    rw [← sum_fibers q hsa, ← hbc j]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hf (i : {i // q i = t}) : a i j = (b t j / R t) * r i := by
      change (b (q i) j / R (q i)) * r i = (b t j / R t) * r i
      rw [i.2]
    simp only [hf, tsum_mul_left]
    change (b t j / R t) * R t = b t j
    exact div_mul_cancel₀ _ (hRpos t).ne'
  · intro i j
    change 0 < b (q i) j / R (q i) * r i ↔ j ∈ P (q i)
    rw [mul_pos_iff_of_pos_right (hr i), div_pos_iff_of_pos_right (hRpos (q i))]
    exact hbw (q i) j

end OMA.S_mo_283744

open OMA.S_mo_283744 in
theorem OMA.solution : type_of% @OMA.S_mo_283744.main := by
  intro n r s W hr hs hsr hrt hst
  constructor
  · rintro ⟨a, ha, har, hac, haw⟩
    exact cuts_necessary r s W a ha har hac haw
  · exact cuts_sufficient r s W hr hs hsr (hrt.trans hst.symm)
