import OMAStatements.S_mo_452243

open MvPowerSeries
theorem OMA.solution : type_of% @OMA.S_mo_452243.main := by
  classical
  intro p n _ hn
  let k := ZMod p
  let A := MvPowerSeries (Fin n) k
  let U := PowerSeries k
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  have hxy : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x,y] at this
  let a : Unit → A := fun _ => MvPowerSeries.X x
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero (by simp [a])
  let w (s : ℕ → k) : U := PowerSeries.X * PowerSeries.mk s
  let G (s : ℕ → k) : A := MvPowerSeries.X y - subst a (w s)
  let b (s : ℕ → k) (i : Fin n) : U :=
    if i = x then PowerSeries.X else if i = y then w s else 0
  have hb (s) : HasSubst (b s) := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    by_cases h : i = x
    · simp [b,h,PowerSeries.X_apply]
    · by_cases h' : i = y <;> simp [b,h,h',hxy.symm,w,PowerSeries.X_apply]
  let ev (s : ℕ → k) : A →ₐ[k] U := substAlgHom (hb s)
  have calcG (s t : ℕ → k) : ev s (G t) = w s - w t := by
    change (substAlgHom (hb s)) (MvPowerSeries.X y - subst a (w t)) = _
    rw [substAlgHom_apply]
    rw [subst_sub (hb s),subst_X (hb s),subst_comp_subst_apply ha (hb s)]
    have hi : (fun u => subst (b s) (a u)) = (MvPowerSeries.X : Unit → U) := by
      funext u
      rw [show a u = MvPowerSeries.X x from rfl,subst_X (hb s)]
      cases u; simp [b,PowerSeries.X_apply]
    rw [hi,subst_self]
    simp [b,hxy.symm]
  let red := MvPowerSeries.map (σ := Fin n) (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  have reducePoly (P : MvPolynomial (Fin n) ℤ_[p]) :
      red P.toMvPowerSeries = (P.map PadicInt.toZMod).toMvPowerSeries := by
    apply MvPowerSeries.ext
    intro d
    simp [red,MvPolynomial.toMvPowerSeries,MvPowerSeries.coeff_map,MvPolynomial.coeff_map]
  by_contra! h
  have rep (s : ℕ → k) : ∃ (P : MvPolynomial (Fin n) k) (u : Aˣ),
      G s = (u : A) * P.toMvPowerSeries := by
    let f : MvPowerSeries (Fin n) ℤ_[p] := fun d => ((G s).coeff d).val
    have hf : red f = G s := by
      apply MvPowerSeries.ext
      intro d
      change PadicInt.toZMod ((((G s).coeff d).val : ℕ) : ℤ_[p]) = _
      rw [map_natCast,ZMod.natCast_zmod_val]
    by_cases hz : f = 0
    · exact ⟨0,1,by simp [← hf,hz]⟩
    obtain ⟨μ,u,P,he⟩ := h f hz
    have hp : red (p : MvPowerSeries (Fin n) ℤ_[p]) = 0 := by
      rw [map_natCast]
      calc (p : MvPowerSeries (Fin n) (ZMod p)) = MvPowerSeries.C (p : ZMod p) := (map_natCast _ p).symm
           _ = 0 := by rw [ZMod.natCast_self,map_zero]
    have hh := congrArg red he
    simp only [hf,map_mul,map_pow,hp,reducePoly] at hh
    cases μ with
    | zero =>
      refine ⟨P.map PadicInt.toZMod,Units.map red.toMonoidHom u,?_⟩
      simpa using hh
    | succ μ => exact ⟨0,1,by simpa using hh⟩
  choose P u he using rep
  letI : Uncountable (ℕ → k) := uncountable_iff_forall_not_surjective.mpr (by
    intro F hF
    obtain ⟨i,hi⟩ := hF (fun n => F n n + 1)
    have h : F i i = F i i + 1 := congrFun hi i
    have hz : (1 : k) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    exact (one_ne_zero : (1:k) ≠ 0) hz)
  letI : Countable (MvPolynomial (Fin n) k) := AddMonoidAlgebra.coeff_injective.countable
  apply not_injective_uncountable_countable P
  intro s t hst
  have hz : ev s (P s).toMvPowerSeries = 0 := by
    have h₁ := congrArg (ev s) (he s)
    rw [calcG,sub_self,map_mul] at h₁
    exact (mul_eq_zero.mp h₁.symm).resolve_left ((u s).isUnit.map (ev s)).ne_zero
  have ht := congrArg (ev s) (he t)
  rw [calcG,map_mul,← hst,hz,mul_zero,sub_eq_zero] at ht
  have hmk : PowerSeries.mk s = PowerSeries.mk t :=
    mul_left_cancel₀ PowerSeries.X_ne_zero ht
  funext i
  simpa using congrArg (PowerSeries.coeff i) hmk
