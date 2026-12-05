import OMAStatements.S_mo_214954

open Finset Subgroup in
theorem OMA.solution : type_of% @OMA.S_mo_214954.main := by
  classical
  intro G _ _
  letI := Fintype.ofFinite G
  let S (d) := univ.filter fun x : G => orderOf x = d
  let T (d) := (S d).image Subgroup.zpowers
  have eq (d) : (T d).card * d.totient = (S d).card := by
    rw [Finset.card_eq_sum_card_image Subgroup.zpowers (S d)]
    conv_lhs => rw [← Finset.sum_const_nat (s := T d) (m := d.totient) (f := fun _ => d.totient) (by simp)]
    apply sum_congr rfl
    intro H hH
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hH
    have ox : orderOf x = d := (mem_filter.mp hx).2
    let H := zpowers x
    have sz : Nat.card H = d := (Nat.card_zpowers x).trans ox
    letI := Fintype.ofFinite H
    have hcy := IsCyclic.card_orderOf_eq_totient (α := H) (d := d) (by rw [← Nat.card_eq_fintype_card,sz])
    rw [← hcy]
    symm
    apply card_bij (fun (z:G) (hz : z ∈ (S d).filter (zpowers · = zpowers x)) =>
      (⟨z,by change z ∈ zpowers x; rw [← (mem_filter.mp hz).2]; exact mem_zpowers z⟩ : H))
    · intro z hz
      simpa [S] using (mem_filter.mp (mem_filter.mp hz).1).2
    · intro z _ w _ h; exact congrArg Subtype.val h
    · intro y hy
      have oy : orderOf (y:G) = d := by simpa using (mem_filter.mp hy).2
      have ey : zpowers (y:G) = H := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr y.property)
        (by change Nat.card H ≤ Nat.card (zpowers (y:G)); rw [sz,Nat.card_zpowers,oy])
      exact ⟨y.val,mem_filter.mpr ⟨by simp [S,oy],ey⟩,rfl⟩
  refine ⟨fun d => (T d).card,fun d _ => ?_,?_⟩
  · simpa [Nat.card_eq_fintype_card,Fintype.card_subtype,S] using eq d
  · simp_rw [eq]
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := orderOf) fun x _ =>
      Nat.mem_divisors.mpr ⟨by simpa [Nat.card_eq_fintype_card] using (_root_.orderOf_dvd_natCard x),by simp [Fintype.card_ne_zero]⟩
