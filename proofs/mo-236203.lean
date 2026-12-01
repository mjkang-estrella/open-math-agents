import OMAStatements.S_mo_236203

namespace OMA.X_mo_236203

open OMA.S_mo_236203

def cnt (P : ℕ → Prop) [DecidablePred P] (t : ℕ) : ℕ := ((Finset.Icc 1 t).filter P).card

theorem Icc_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

theorem cnt_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    cnt P (n + 1) = cnt P n + if P (n + 1) then 1 else 0 := by
  unfold cnt
  rw [Icc_succ, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

theorem cnt_mono (P : ℕ → Prop) [DecidablePred P] {s t : ℕ} (h : s ≤ t) : cnt P s ≤ cnt P t := by
  unfold cnt
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro x hx
  simp only [Finset.mem_Icc] at hx ⊢
  omega

theorem cnt_strict (P : ℕ → Prop) [DecidablePred P] {x y : ℕ} (h : x < y) (hy : P y) :
    cnt P x < cnt P y := by
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  rw [cnt_succ, if_pos hy]
  have := cnt_mono P (show x ≤ z by omega)
  omega

theorem cnt_self (P : ℕ → Prop) [DecidablePred P] {x : ℕ} (h : 1 ≤ x) (hx : P x) : 1 ≤ cnt P x := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  rw [cnt_succ, if_pos hx]
  omega

theorem cnt_ivt (P : ℕ → Prop) [DecidablePred P] (m : ℕ) (hm : 1 ≤ m) :
    ∀ n, m ≤ cnt P n → ∃ x, 1 ≤ x ∧ x ≤ n ∧ P x ∧ cnt P x = m := by
  intro n
  induction n with
  | zero =>
    intro h
    have : cnt P 0 = 0 := by unfold cnt; simp
    omega
  | succ n ih =>
    intro h
    by_cases h1 : m ≤ cnt P n
    · obtain ⟨x, h1x, h2x, h3x, h4x⟩ := ih h1
      exact ⟨x, h1x, by omega, h3x, h4x⟩
    · rw [cnt_succ] at h
      split_ifs at h with hp
      · refine ⟨n + 1, by omega, le_refl _, hp, ?_⟩
        rw [cnt_succ, if_pos hp]
        omega
      · omega

theorem pos_eq (f : ℕ → ℕ) (n : ℕ) : Pos f n = cnt (fun x => f x = f n) n := rfl

theorem pos_ge (f : ℕ → ℕ) {x : ℕ} (hx : 1 ≤ x) : 1 ≤ Pos f x := by
  rw [pos_eq]
  exact cnt_self _ hx rfl

theorem pos_strict (f : ℕ → ℕ) {x y : ℕ} (h : x < y) (hf : f x = f y) : Pos f x < Pos f y := by
  rw [pos_eq, pos_eq]
  have e : (fun z => f z = f x) = (fun z => f z = f y) := by
    funext z; rw [hf]
  have := cnt_strict (fun z => f z = f y) h rfl
  simp only [e] at *
  convert this using 2

theorem pos_mono (f : ℕ → ℕ) {x y : ℕ} (h : x ≤ y) (hf : f x = f y) : Pos f x ≤ Pos f y := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact le_refl _
  · exact (pos_strict f h hf).le

def S (f : ℕ → ℕ) (j n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun x => Pos f x = j)

theorem card_S (f : ℕ → ℕ) (j n : ℕ) : (S f j n).card = cnt (fun x => Pos f x = j) n := rfl

theorem step (f : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    (S f (j + 1) n).card ≤ ((S f j n).erase n).card := by
  have hex : ∀ x ∈ S f (j + 1) n, ∃ y, 1 ≤ y ∧ y ≤ x ∧ f y = f x ∧ Pos f y = j := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hx
    have hc : j ≤ cnt (fun z => f z = f x) x := by
      rw [← pos_eq, hx.2]; omega
    obtain ⟨y, h1, h2, h3, h4⟩ := cnt_ivt (fun z => f z = f x) j hj x hc
    refine ⟨y, h1, h2, h3, ?_⟩
    rw [pos_eq]
    have e : (fun z => f z = f y) = (fun z => f z = f x) := by
      funext z; rw [h3]
    simp only [e]
    exact h4
  choose! φ hφ using hex
  apply Finset.card_le_card_of_injOn φ
  · intro x hx
    have hx' := hx
    simp only [S, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hx'
    obtain ⟨h1, h2, h3, h4⟩ := hφ x hx
    have hne : φ x ≠ x := by
      intro e
      rw [e] at h4
      omega
    simp only [S, Finset.coe_erase, Finset.coe_filter, Set.mem_diff, Set.mem_setOf_eq,
      Finset.mem_Icc, Set.mem_singleton_iff]
    refine ⟨⟨⟨h1, by omega⟩, h4⟩, by omega⟩
  · intro x1 hx1 x2 hx2 he
    obtain ⟨_, _, a3, _⟩ := hφ x1 hx1
    obtain ⟨_, _, b3, _⟩ := hφ x2 hx2
    have hf : f x1 = f x2 := by rw [← a3, ← b3, he]
    simp only [S, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hx1 hx2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := pos_strict f h hf; omega
    · have := pos_strict f h hf.symm; omega

theorem anti (f : ℕ → ℕ) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∀ d, (S f (j + d) n).card ≤ (S f j n).card := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have := step f (show 1 ≤ j + d by omega) n
    have := Finset.card_erase_le (s := S f (j + d) n) (a := n)
    rw [← add_assoc]
    omega

theorem strict_top (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (S f (Pos f n + 1) n).card < (S f (Pos f n) n).card := by
  have h := step f (pos_ge f hn) n
  have hmem : n ∈ S f (Pos f n) n := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_refl _⟩, rfl⟩
  rw [Finset.card_erase_of_mem hmem] at h
  have := Finset.card_pos.mpr ⟨n, hmem⟩
  omega

end OMA.X_mo_236203

open OMA.X_mo_236203 in
theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  set g := OMA.S_mo_236203.Pos f with hg
  set k := g n with hk
  have hk1 : 1 ≤ k := pos_ge f hn
  set m := (S f k n).card with hm
  have hhn : OMA.S_mo_236203.Pos g n = m := rfl
  show ((Finset.Icc 1 n).filter (fun x => OMA.S_mo_236203.Pos g x = OMA.S_mo_236203.Pos g n)).card = k
  rw [hhn]
  have hm1 : 1 ≤ m := by
    rw [hm, card_S]
    exact cnt_self _ hn rfl
  have hfin : (Finset.Icc 1 k).card = k := by simp
  rw [← hfin]
  apply Finset.card_bij (fun x _ => g x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [Finset.mem_Icc]
    refine ⟨pos_ge f hx.1.1, ?_⟩
    by_contra hgt
    push Not at hgt
    have e1 : OMA.S_mo_236203.Pos g x = (S f (g x) x).card := rfl
    have e2 : (S f (g x) x).card ≤ (S f (g x) n).card := by
      rw [card_S, card_S]; exact cnt_mono _ hx.1.2
    have e3 := anti f n (j := k + 1) (by omega) (g x - (k + 1))
    rw [show k + 1 + (g x - (k + 1)) = g x by omega] at e3
    have e4 : (S f (k + 1) n).card < (S f k n).card := strict_top f hn
    omega
  · intro x1 hx1 x2 hx2 he
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := pos_strict g h he; omega
    · have := pos_strict g h he.symm; omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have e3 := anti f n (j := j) hj.1 (k - j)
    rw [show j + (k - j) = k by omega] at e3
    rw [card_S] at e3
    obtain ⟨x, h1, h2, h3, h4⟩ := cnt_ivt (fun z => g z = j) m hm1 n e3
    refine ⟨x, ?_, h3⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [pos_eq]
    have e : (fun z => g z = g x) = (fun z => g z = j) := by
      funext z; rw [h3]
    simp only [e]
    exact h4
