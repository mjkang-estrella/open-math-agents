import OMAStatements.S_mo_199748
import Mathlib

open OMA.S_mo_199748 in
theorem OMA.X_mo_199748.sat_foldr {K P : Type} (R : K → K → Prop) (V : P → K → Prop)
    (ψ : K → Form P) (L : List K) (w : K) :
    Sat R V (L.foldr (fun a acc => Form.and (ψ a) acc) (Form.neg Form.fls)) w ↔
      ∀ a ∈ L, Sat R V (ψ a) w := by
  induction L with
  | nil => simp [Sat]
  | cons a l ih =>
    simp only [List.foldr_cons, Sat, List.mem_cons, forall_eq_or_imp]
    rw [ih]

open OMA.S_mo_199748 in
theorem OMA.solution : type_of% @OMA.S_mo_199748.main := by
  intro K _ R _ s
  constructor
  · rintro ⟨P, _, V, hV⟩ u v u' huv hRu
    by_contra hcon
    push Not at hcon
    have hdist : ∀ v', R v v' → ∃ φ : Form P, Sat R V φ u' ∧ ¬ Sat R V φ v' := by
      intro v' hR
      have hne := hcon v' hR
      rw [hV] at hne
      obtain ⟨φ, hφ⟩ := not_forall.1 hne
      by_cases h : Sat R V φ u'
      · exact ⟨φ, h, fun h' => hφ (iff_of_true h h')⟩
      · refine ⟨Form.neg φ, h, fun h' => hφ (iff_of_false h ?_)⟩
        simpa [Sat] using h'
    classical
    let ψ : K → Form P := fun v' => if h : R v v' then Classical.choose (hdist v' h) else Form.neg Form.fls
    have := Fintype.ofFinite K
    let L := (Finset.univ.filter (fun v' => R v v')).toList
    let Φ := L.foldr (fun a acc => Form.and (ψ a) acc) (Form.neg Form.fls)
    have hΦu : Sat R V Φ u' := by
      rw [OMA.X_mo_199748.sat_foldr]
      intro a ha
      have hRa : R v a := by
        simpa [L] using ha
      simp only [ψ, dif_pos hRa]
      exact (Classical.choose_spec (hdist a hRa)).1
    have hΦv : ∀ v', R v v' → ¬ Sat R V Φ v' := by
      intro v' hR h
      rw [OMA.X_mo_199748.sat_foldr] at h
      have hmem : v' ∈ L := by simp [L, hR]
      have := h v' hmem
      simp only [ψ, dif_pos hR] at this
      exact (Classical.choose_spec (hdist v' hR)).2 this
    have hequiv := (hV u v).1 huv (Form.box (Form.neg Φ))
    have hv : Sat R V (Form.box (Form.neg Φ)) v := fun v' hR => hΦv v' hR
    have hu := hequiv.2 hv
    exact hu u' hRu hΦu
  · intro hzig
    refine ⟨Quotient s, inferInstance, fun p w => Quotient.mk s w = p, fun u v => ?_⟩
    constructor
    · intro huv φ
      induction φ generalizing u v with
      | var p =>
        simp only [Sat]
        rw [Quotient.sound huv]
      | fls => simp [Sat]
      | neg φ ih => simp only [Sat]; rw [ih u v huv]
      | and φ ψ ih1 ih2 => simp only [Sat]; rw [ih1 u v huv, ih2 u v huv]
      | box φ ih =>
        simp only [Sat]
        constructor
        · intro h v' hR
          obtain ⟨u', hRu, hs⟩ := hzig v u v' (s.symm huv) hR
          exact (ih v' u' hs).2 (h u' hRu)
        · intro h u' hR
          obtain ⟨v', hRv, hs⟩ := hzig u v u' huv hR
          exact (ih u' v' hs).2 (h v' hRv)
    · intro h
      have := (h (Form.var (Quotient.mk s u))).1 rfl
      simp only [Sat] at this
      exact s.symm (Quotient.exact this)
