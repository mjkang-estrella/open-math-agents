import OMAStatements.S_mo_360080

theorem OMA.solution : type_of% @OMA.S_mo_360080.main := by
  intro R _ a
  let S := Localization.Away a
  let Q := R ⧸ Ideal.span {a}
  let f : R →+* S × Q := (algebraMap R S).prod (Ideal.Quotient.mk (Ideal.span {a}))
  dsimp only
  let e : S × Q := (1,0)
  let ep : S × Q := (0,1)
  let ia : S := IsLocalization.Away.invSelf a
  have haQ : (Ideal.Quotient.mk (Ideal.span {a})) a=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hia : algebraMap R S a * ia = 1 := IsLocalization.Away.mul_invSelf a
  have hfa : f a = (algebraMap R S a,0) := Prod.ext rfl haQ
  have hsum : e+ep=1 := by ext <;> simp [e,ep]
  constructor
  · intro T _ u v huv
    have huv' (r : R) : u (f r)=v (f r) := DFunLike.congr_fun huv r
    have hmul : f a * (ia,0) = e := by rw [hfa]; exact Prod.ext hia (by simp [e])
    have hzero : f a * ep = 0 := by rw [hfa]; ext <;> simp [ep]
    have hprod : ∀ (u v : S × Q →+* T), u (f a)=v (f a) → u e * v ep = 0 := by
      intro U V huv
      rw [← hmul, map_mul,huv]
      calc
        V (f a)*U (ia,0)*V ep = U (ia,0)*V (f a*ep) := by rw [map_mul]; ring
        _ = 0 := by simp [hzero]
    have he : u e = v e := by
      have h₁ : u e*(v e+v ep)=u e := by rw [← map_add,hsum,map_one,mul_one]
      have h₂ : v e*(u e+u ep)=v e := by rw [← map_add,hsum,map_one,mul_one]
      rw [mul_add,hprod u v (huv' a),add_zero] at h₁
      rw [mul_add,hprod v u (huv' a).symm,add_zero] at h₂
      exact h₁.symm.trans ((mul_comm _ _).trans h₂)
    have hleftR (r : R) : u (algebraMap R S r,0)=v (algebraMap R S r,0) := by
      have h : f r*e = (algebraMap R S r,0) := by
        exact Prod.ext (by change algebraMap R S r*1=_; simp) (by change _*0=_; simp)
      rw [← h,map_mul,map_mul,huv' r,he]
    have hep : u ep = v ep := by
      have h₁ := congrArg u hsum
      have h₂ := congrArg v hsum
      simp only [map_add,map_one] at h₁ h₂
      rw [he] at h₁
      exact add_left_cancel (h₁.trans h₂.symm)
    have hright (q : Q) : u (0,q)=v (0,q) := by
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {a}) q
      have h : f r*ep = (0,Ideal.Quotient.mk (Ideal.span {a}) r) := by
        exact Prod.ext (by change algebraMap R S r*0=_; simp) (by change Ideal.Quotient.mk (Ideal.span {a}) r * 1 = _; simp)
      rw [← h,map_mul,map_mul,huv' r,hep]
    have hleft (s : S) : u (s,0)=v (s,0) := by
      obtain ⟨n,r,hr⟩ := IsLocalization.Away.surj a s
      let y : S × Q := (s,0)
      let den : S × Q := ((algebraMap R S a)^n,0)
      let num : S × Q := (algebraMap R S r,0)
      let invDen : S × Q := (ia^n,0)
      have h : y * den = num := Prod.ext hr (by simp [y,den,num])
      have hden : u den = v den := by simpa only [den,map_pow] using hleftR (a^n)
      have h' : den * invDen = e :=
        Prod.ext (by change (algebraMap R S a)^n * ia^n = 1; rw [← mul_pow,hia,one_pow])
          (by simp [den,invDen,e])
      have hy : y*e=y := by ext <;> simp [y,e]
      have hu : u y * u den = u num := by rw [← map_mul,h]
      have hv : v y * v den = v num := by rw [← map_mul,h]
      have heq : u y * u den = v y * u den := by
        rw [hu, hden, hv]
        exact hleftR r
      have hcancel : u den * u invDen = u e := by rw [← map_mul,h']
      have hmul' := congrArg (fun z : T => z * u invDen) heq
      rw [mul_assoc,mul_assoc,hcancel] at hmul'
      calc
        u y = u y * u e := by rw [← map_mul,hy]
        _ = v y * u e := hmul'
        _ = v y := by rw [he,← map_mul,hy]
    ext z
    rcases z with ⟨s,q⟩
    have h : (s,q) = (s,0)+(0,q) := by ext <;> simp
    rw [h,map_add,map_add,hleft s,hright q]
  · intro _ _ _ hs
    obtain ⟨r,hr⟩ := hs e
    have hrQ : Ideal.Quotient.mk (Ideal.span {a}) r = 0 := congrArg Prod.snd hr
    have hrS : algebraMap R S r = 1 := congrArg Prod.fst hr
    have hn₁ : ¬ IsUnit r := fun h => by
      have he := h.map (Ideal.Quotient.mk (Ideal.span {a}))
      rw [hrQ] at he
      exact not_isUnit_zero he
    have hn₂ : ¬ IsUnit (1-r) := fun h => by
      have he := h.map (algebraMap R S)
      rw [map_sub,map_one,hrS,sub_self] at he
      exact not_isUnit_zero he
    have he : IsUnit (r + (1-r)) := by rw [add_comm,sub_add_cancel]; exact isUnit_one
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add he).elim hn₁ hn₂
