import OMAStatements.S_mo_357900

theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro H G _ _ _ π _ hcentral g hg x hx
  have ord (y : H) (hy : π y = g) : orderOf y = 2 * orderOf (y^2) := by
    have hd := orderOf_map_dvd π y
    rw [hy, hg] at hd
    rw [orderOf_pow, Nat.gcd_eq_right hd]
    omega
  have hker : x ^ 2 ∈ π.ker := by
    change π (x^2) = 1
    rw [map_pow,hx,← hg,pow_orderOf_eq_one]
  have hkord (k : π.ker) : orderOf (x * (k:H)) = 2 * orderOf (x^2 * (k:H)^2) := by
    have hc : Commute x (k:H) := Subgroup.mem_center_iff.mp (hcentral k.property) x
    rw [← hc.mul_pow, ord (x*(k:H)) (by simp [map_mul,hx,show π (k:H) = 1 from k.property])]
  refine ⟨hker,ord x hx,?_⟩
  ext n
  constructor
  · rintro ⟨y,hy,rfl⟩
    let k : π.ker := ⟨x⁻¹*y, by change π (x⁻¹*y) = 1; simp [hx,hy]⟩
    refine ⟨k, ?_⟩
    simpa [k] using (hkord k).symm
  · rintro ⟨k,rfl⟩
    exact ⟨x*(k:H),by simp [hx,show π (k:H) = 1 from k.property],hkord k⟩
