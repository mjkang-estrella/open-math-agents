import OMAStatements.S_mo_485479

namespace OMA.X_mo_485479

open SimpleGraph OMA.S_mo_485479

abbrev Plane := ℝ × ℝ

noncomputable def longitudinal (d s : Plane) : ℝ := (d.1 * s.1 + d.2 * s.2) / normSq d

lemma normSq_ne {d : Plane} (hd : d ≠ 0) : normSq d ≠ 0 := by
  intro hz
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg d.1) (sq_nonneg d.2)).mp hz
  apply hd
  exact Prod.ext (sq_eq_zero_iff.mp h₁) (sq_eq_zero_iff.mp h₂)

lemma decompose (d s : Plane) (hd : d ≠ 0) :
    s = longitudinal d s • d + (cross d s / normSq d) • J d := by
  have hn := normSq_ne hd
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, J, longitudinal, cross] <;>
    field_simp [hn] <;> unfold normSq <;> ring

lemma transverse (d : Plane) (hd : d ≠ 0) (a b : ℝ) :
    cross d (a • d + b • J d) / normSq d = b := by
  apply (div_eq_iff (normSq_ne hd)).2
  simp [cross, normSq, J]
  ring

lemma rot_reverse {V : Type} (p q : V → Plane) (v u : V) :
    rot p q v u = rot p q u v := by
  unfold rot
  rw [show p u - p v = -(p v - p u) by abel,
    show q u - q v = -(q v - q u) by abel]
  simp [cross, normSq]
  congr 1 <;> ring

lemma rotation_along {V : Type} (G : SimpleGraph V) (p q : V → Plane)
    (h : ∀ v u w, G.Adj v u → G.Adj v w → rot p q v u = rot p q v w)
    {v w : V} (walk : G.Walk v w) :
    ∀ u z, G.Adj v u → G.Adj w z → rot p q v u = rot p q w z := by
  induction walk with
  | nil => exact fun u z hu hz => h _ u z hu hz
  | cons he tail ih =>
      intro u z hu hz
      exact (h _ u _ hu he).trans ((rot_reverse p q _ _).trans (ih _ z he.symm hz))

end OMA.X_mo_485479

open OMA.S_mo_485479 OMA.X_mo_485479 in
theorem OMA.solution : type_of% @OMA.S_mo_485479.main := by
  intro V _ _ G _ p q hG hE hp
  have hn (v u : V) (hu : G.Adj v u) : p u - p v ≠ 0 := sub_ne_zero.mpr (hp v u hu).symm
  constructor
  · intro h
    obtain ⟨v₀, u₀, h₀⟩ := hE
    refine ⟨rot p q v₀ u₀, fun v u => longitudinal (p u - p v) (q u - q v), ?_⟩
    intro v u hu
    obtain ⟨walk⟩ := hG v v₀
    rw [← rotation_along G p q h walk u u₀ hu h₀]
    exact decompose _ _ (hn v u hu)
  · rintro ⟨ω, α, hα⟩
    have hr (v u : V) (hu : G.Adj v u) : rot p q v u = ω := by
      unfold rot
      rw [hα v u hu]
      exact transverse _ (hn v u hu) _ _
    intro v u w hu hw
    exact (hr v u hu).trans (hr v w hw).symm
