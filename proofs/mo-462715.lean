import OMAStatements.S_mo_462715

theorem OMA.solution : type_of% @OMA.S_mo_462715.main := by
  classical
  intro p n _ _ E _ i π hi hker hE s γ hs hγ
  letI : Module (ZMod p) E := AddCommGroup.zmodModule hE
  let b := Pi.basisFun (ZMod p) (Fin n)
  let t : (Fin n → ZMod p) →ₗ[ZMod p] E := b.constr (ZMod p) (fun j => s (b j))
  let P := π.toZModLinearMap (n := p)
  have ht : P.comp t = LinearMap.id := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, Module.Basis.constr_basis]
    exact hs (b j)
  have hd (x : Fin n → ZMod p) : s x - t.toFun x ∈ i.range := by
    rw [hker, AddMonoidHom.mem_ker, map_sub, hs]
    have he := LinearMap.congr_fun ht x
    change π (t.toFun x) = x at he
    rw [he, sub_self]
  have he (x : Fin n → ZMod p) : ∃ a : ZMod p, i a = s x - t.toFun x := hd x
  choose a ha using he
  refine ⟨a, fun x y => hi ?_⟩
  have ht' : t.toFun (x+y) = t.toFun x + t.toFun y := t.map_add' x y
  rw [hγ, map_sub, map_add, ha, ha, ha, ht']
  abel
