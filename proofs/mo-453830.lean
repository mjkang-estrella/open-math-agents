import OMAStatements.S_mo_453830

open Cardinal OMA.S_mo_453830

private def ratCosets : Setoid ℝ where
  r x y := ∃ q : ℚ, x = y + (q : ℝ)
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by simp⟩
    · rintro x y ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      push_cast
      linarith
    · rintro x y z ⟨p, hp⟩ ⟨q, hq⟩
      refine ⟨q + p, ?_⟩
      push_cast
      linarith

private theorem realCosets : Nonempty (Quotient ratCosets ≃ ℝ) := by
  let Q := Quotient ratCosets
  let represent (p : Q) : ℝ := Quotient.out p
  let covering (p : Q × ℚ) : ℝ := represent p.1 + (p.2 : ℝ)
  have hcovering : Function.Surjective covering := by
    intro x
    let p : Q := Quotient.mk ratCosets x
    have same : Quotient.mk ratCosets x = Quotient.mk ratCosets (represent p) :=
      (Quotient.out_eq p).symm
    obtain ⟨q, hq⟩ := Quotient.exact same
    exact ⟨(p, q), hq.symm⟩
  have prodBound : #ℝ ≤ #Q * #ℚ := by
    simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mk_le_of_surjective hcovering
  have qNonempty : Nonempty Q := ⟨Quotient.mk ratCosets 0⟩
  have qNonzero : #Q ≠ 0 := Cardinal.mk_ne_zero_iff.mpr qNonempty
  rw [Cardinal.mk_real, Cardinal.mkRat,
    Cardinal.mul_eq_max_of_aleph0_le_right qNonzero le_rfl] at prodBound
  have lower : #ℝ ≤ #Q := by
    rw [Cardinal.mk_real]
    by_contra! h
    exact (not_lt_of_ge prodBound) (max_lt_iff.mpr ⟨h, Cardinal.aleph0_lt_continuum⟩)
  obtain ⟨forward⟩ := (Cardinal.le_def Q ℝ).mp Cardinal.mk_quotient_le
  obtain ⟨backward⟩ := (Cardinal.le_def ℝ Q).mp lower
  exact forward.antisymm backward

private theorem denseValues :
    ∃ g : ℝ → ℝ, ∀ a b : ℝ, a < b → ∀ y : ℝ,
      ∃ z : ℝ, a < z ∧ z < b ∧ g z = y := by
  obtain ⟨e⟩ := realCosets
  refine ⟨fun x => e (Quotient.mk ratCosets x), ?_⟩
  intro a b hab y
  let p := e.symm y
  let x := Quotient.out p
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_sub_right hab x)
  let z := x + (q : ℝ)
  have hz : Quotient.mk ratCosets z = p :=
    (Quotient.sound (show ratCosets.r z x from ⟨q, rfl⟩)).trans (Quotient.out_eq p)
  refine ⟨z, ?_, ?_, ?_⟩
  · dsimp [z]
    linarith
  · dsimp [z]
    linarith
  · change e (Quotient.mk ratCosets z) = y
    rw [hz]
    exact e.apply_symm_apply y

private theorem denseValuesNoFixedPoints :
    ∃ f : ℝ → ℝ, (∀ z, f z ≠ z) ∧
      ∀ a b : ℝ, a < b → ∀ y : ℝ, ∃ z : ℝ, a < z ∧ z < b ∧ f z = y := by
  obtain ⟨g, hdense⟩ := denseValues
  let f (z : ℝ) := if g z = z then z + 1 else g z
  refine ⟨f, ?_, ?_⟩
  · intro z
    by_cases h : g z = z
    · dsimp only [f]
      rw [if_pos h]
      linarith
    · simp [f, h]
  · intro a b hab y
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    by_cases h : y ≤ m
    · obtain ⟨z, hmz, hzb, hg⟩ := hdense m b hmb y
      have ne : g z ≠ z := hg ▸ ne_of_lt (h.trans_lt hmz)
      exact ⟨z, ham.trans hmz, hzb, by dsimp only [f]; rw [if_neg ne, hg]⟩
    · obtain ⟨z, haz, hzm, hg⟩ := hdense a m ham y
      have ne : g z ≠ z := hg ▸ ne_of_gt (hzm.trans (lt_of_not_ge h))
      exact ⟨z, haz, hzm.trans hmb, by dsimp only [f]; rw [if_neg ne, hg]⟩

theorem OMA.solution : type_of% @OMA.S_mo_453830.main := by
  constructor
  · intro g hg a b
    by_cases h : max a (g a) = g a ∧ max (g b) b = b
    · have ha : a ≤ g a := h.1 ▸ le_max_left a (g a)
      have hb : g b ≤ b := calc
        g b ≤ max (g b) b := le_max_left (g b) b
        _ = b := h.2
      obtain ⟨z, hz⟩ := intermediate_value_univ₂ continuous_id hg ha hb
      exact ⟨z, fun _ => hz.symm⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  · obtain ⟨f, hno, hfull⟩ := denseValuesNoFixedPoints
    refine ⟨f, ?_, ?_⟩
    · intro a b hab y hy
      rcases lt_or_eq_of_le hab with h | rfl
      · obtain ⟨z, haz, hzb, hzy⟩ := hfull a b h y
        exact ⟨z, ⟨haz.le, hzb.le⟩, hzy⟩
      · have h : y = f a := by simpa using hy
        exact ⟨a, ⟨le_rfl, le_rfl⟩, h.symm⟩
    · intro hs
      obtain ⟨a, ha₀, ha₁, ha₂⟩ := hfull 0 1 (by norm_num) 2
      obtain ⟨b, hb₂, hb₃, hb₀⟩ := hfull 2 3 (by norm_num) 0
      have ha : a ≤ f a := by linarith
      have hb : f b ≤ b := by linarith
      obtain ⟨z, hz⟩ := hs a b
      exact hno z (hz ⟨max_eq_right ha, max_eq_right hb⟩)
