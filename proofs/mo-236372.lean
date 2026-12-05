import OMAStatements.S_mo_236372

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_236372.main := by
  intro G _ _ a b k hk ha hb hgen
  let A := zpowers a
  let B := zpowers b
  let π : G →* Abelianization G := Abelianization.of
  let φ : A × B →* Abelianization G := {
    toFun := fun v => π v.1 * π v.2
    map_one' := by simp
    map_mul' := by
      intro x y
      change π ((x.1 : G) * y.1) * π ((x.2 : G) * y.2) =
        (π x.1 * π x.2) * (π y.1 * π y.2)
      simp only [map_mul]
      ac_rfl }
  have htop : φ.range.comap π = ⊤ := by
    rw [eq_top_iff, ← hgen]
    rw [closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨(⟨g, mem_zpowers _⟩, 1), by simp [φ]⟩
    · exact ⟨(1, ⟨g, mem_zpowers _⟩), by simp [φ]⟩
  have hs : Function.Surjective φ := by
    intro x
    have hπ : Function.Surjective π := QuotientGroup.mk_surjective
    obtain ⟨g, rfl⟩ := hπ x
    have hg : g ∈ φ.range.comap π := by rw [htop]; exact mem_top _
    exact hg
  have hA : Nat.card A = 2 := (Nat.card_zpowers a).trans ha
  have hB : Nat.card B = 2 ^ k := (Nat.card_zpowers b).trans hb
  constructor
  · have hd := card_dvd_of_surjective φ hs
    rwa [Nat.card_prod, hA, hB, mul_comm, ← pow_succ] at hd
  · intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := hs x
    have hk0 : k ≠ 0 := by intro h; simp [h] at hk
    have hi : i ^ (2 ^ k) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one]
      have ha' : Nat.card A ∣ 2^k := by rw [hA]; exact dvd_pow_self 2 hk0
      exact (orderOf_dvd_natCard i).trans ha'
    have hj : j ^ (2 ^ k) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one]
      exact hB ▸ orderOf_dvd_natCard j
    rw [← map_pow]
    simp [Prod.pow_def, hi, hj, φ]
