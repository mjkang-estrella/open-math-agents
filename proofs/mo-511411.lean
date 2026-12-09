import OMAStatements.S_mo_511411

open Function

namespace GraphCounterexample

private abbrev Pair := {s : Finset (Fin 8) // s.card = 2}
private abbrev Vertex := ℤ × Pair

private def mkPair (a b : Fin 8) (h : a ≠ b) : Pair :=
  ⟨{a, b}, by simp [h]⟩

private theorem pair_card : Fintype.card Pair = 28 := by decide

private def chosen : Pair := mkPair 0 1 (by decide)

private def Near (a b : ℤ) : Prop := a + 1 = b ∨ b + 1 = a

private def Intersects (p q : Pair) : Prop := ∃ a, a ∈ p.val ∧ a ∈ q.val

private def graph : SimpleGraph Vertex where
  Adj u v := Near u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ Intersects u.2 v.2)
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨h₁, h₂, a, ha, hb⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h₁.symm, h₂.symm, a, hb, ha⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with h | h
    · obtain h | h := h <;> omega
    · exact h.2.1 rfl⟩

private theorem adj_bounds {u v : Vertex} (h : graph.Adj u v) :
    u.1 - 1 ≤ v.1 ∧ v.1 ≤ u.1 + 1 := by
  rcases h with h | ⟨h, _, _⟩
  · obtain h | h := h <;> omega
  · omega

private theorem next_adj (i : ℤ) (a b : Pair) :
    graph.Adj (i, a) (i + 1, b) :=
  Or.inl (Or.inl rfl)

private theorem graph_connected : graph.Connected := by
  let : Nonempty Vertex := ⟨(0, chosen)⟩
  have hsame (i : ℤ) (a b : Pair) : graph.Reachable (i, a) (i, b) :=
    (next_adj i a chosen).reachable.trans (next_adj i b chosen).symm.reachable
  have hlayers (i j : ℤ) : graph.Reachable (i, chosen) (j, chosen) := by
    induction j using Int.induction_on with
    | zero =>
      induction i using Int.induction_on with
      | zero => exact SimpleGraph.Reachable.rfl
      | succ i ih => exact (next_adj i chosen chosen).symm.reachable.trans ih
      | pred i ih =>
        have h : graph.Adj (-(i : ℤ) - 1, chosen) (-(i : ℤ), chosen) :=
          Or.inl (Or.inl (by change -(i : ℤ) - 1 + 1 = -(i : ℤ); omega))
        exact h.reachable.trans ih
    | succ j ih => exact ih.trans (next_adj j chosen chosen).reachable
    | pred j ih =>
      have h : graph.Adj (-(j : ℤ), chosen) (-(j : ℤ) - 1, chosen) :=
        Or.inl (Or.inr (by change -(j : ℤ) - 1 + 1 = -(j : ℤ); omega))
      exact ih.trans h.reachable
  exact ⟨fun u v => (hsame u.1 u.2 chosen).trans
    ((hlayers u.1 v.1).trans (hsame v.1 chosen v.2))⟩

private theorem layer_dist_bounds {u v : Vertex} (p : graph.Walk u v) :
    u.1 - p.length ≤ v.1 ∧ v.1 ≤ u.1 + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hstep := adj_bounds h
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem dist_same_layer (i : ℤ) (a b : Pair) :
    graph.dist (i, a) (i, b) ≤ 2 :=
  graph.dist_le ((next_adj i a chosen).toWalk.append (next_adj i b chosen).symm.toWalk)

private theorem locally_finite_graph (u : Vertex) : (graph.neighborSet u).Finite := by
  apply Set.Finite.subset (Set.finite_Icc (a := u.1 - 1) (b := u.1 + 1) |>.prod (Set.finite_univ))
  intro v hv
  exact ⟨adj_bounds hv, Set.mem_univ _⟩

private instance (u v : Vertex) : Finite (graph.commonNeighbors u v) :=
  ((locally_finite_graph u).subset (graph.commonNeighbors_subset_neighborSet_left u v)).to_subtype

/- Common-neighbor counts recover the layer equivalence relation. -/
private theorem same_layer_card (u v : Vertex) :
    u.1 = v.1 ↔ 56 ≤ Nat.card (graph.commonNeighbors u v) := by
  classical
  let m : ℤ → Bool → ℤ := fun n side => if side then n + 1 else n - 1
  have hc : Fintype.card (Bool × Pair) = 56 := by rw [Fintype.card_prod, pair_card]; decide
  constructor
  · intro he
    let f (b : Bool × Pair) : graph.commonNeighbors u v := ⟨(m u.1 b.1, b.2), by
      constructor <;> apply Or.inl
      · cases b.1 <;> simp [m, Near]
      · rw [← he]
        cases b.1 <;> simp [m, Near]⟩
    have hi : Injective f := by
      rintro ⟨b, p⟩ ⟨c, q⟩ h
      have he := congrArg Subtype.val h
      have hp : p = q := congrArg Prod.snd he
      have hb : m u.1 b = m u.1 c := congrArg Prod.fst he
      subst q
      cases b <;> cases c <;> simp_all [m] <;> omega
    simpa [Nat.card_eq_fintype_card, hc] using
      (@Nat.card_le_card_of_injective _ _ _ f hi)
  · intro hb
    by_contra hn
    have hlt (u v : Vertex) (h : u.1 < v.1) :
        Nat.card (graph.commonNeighbors u v) < 56 := by
      let := Fintype.ofFinite (graph.commonNeighbors u v)
      let f (x : graph.commonNeighbors u v) : Bool × Pair := (decide (x.val.1 = u.1), x.val.2)
      have hr (x : graph.commonNeighbors u v) : x.val.1 = u.1 ∨ x.val.1 = u.1 + 1 := by
        have h₁ := adj_bounds x.2.1
        have h₂ := adj_bounds x.2.2
        omega
      have hi : Injective f := by
        intro x y he
        have hx := hr x
        have hy := hr y
        have he₁ : decide (x.val.1 = u.1) = decide (y.val.1 = u.1) := congrArg Prod.fst he
        have he₂ : x.val.2 = y.val.2 := congrArg (fun t : Bool × Pair => t.2) he
        have hiff : x.val.1 = u.1 ↔ y.val.1 = u.1 := by simpa using he₁
        exact Subtype.ext (Prod.ext (by omega) he₂)
      have hm : (true, u.2) ∉ Set.range f := by
        rintro ⟨x, hx⟩
        have hx₁ : x.val.1 = u.1 := of_decide_eq_true (congrArg Prod.fst hx)
        have hx₂ : x.val.2 = u.2 := congrArg (fun t : Bool × Pair => t.2) hx
        have hxv : x.val = u := Prod.ext hx₁ hx₂
        have hm := x.2
        rw [hxv] at hm
        exact graph.notMem_commonNeighbors_left u v hm
      rw [Nat.card_eq_fintype_card, ← hc]
      exact Fintype.card_lt_of_injective_of_notMem f hi hm
    rcases lt_or_gt_of_ne hn with h | h
    · exact (not_lt_of_ge hb) (hlt u v h)
    · rw [graph.commonNeighbors_symm] at hb
      exact (not_lt_of_ge hb) (hlt v u h)

private abbrev Aut := graph ≃g graph

private def commonEquiv (g : Aut) (u v : Vertex) :
    graph.commonNeighbors u v ≃ graph.commonNeighbors (g u) (g v) where
  toFun x := ⟨g x.val, g.map_rel_iff.mpr x.2.1, g.map_rel_iff.mpr x.2.2⟩
  invFun x := ⟨g.symm x.val, by
    constructor
    · exact g.map_rel_iff.mp (by simpa using x.2.1)
    · exact g.map_rel_iff.mp (by simpa using x.2.2)⟩
  left_inv x := Subtype.ext (g.toEquiv.symm_apply_apply x)
  right_inv x := Subtype.ext (g.toEquiv.apply_symm_apply x)

private theorem map_same_layer (g : Aut) (u v : Vertex) :
    (g u).1 = (g v).1 ↔ u.1 = v.1 := by
  rw [same_layer_card, same_layer_card, Nat.card_congr (commonEquiv g u v)]

private def layerPerm (g : Aut) : Equiv.Perm ℤ where
  toFun n := (g (n, chosen)).1
  invFun n := (g.symm (n, chosen)).1
  left_inv n := by
    have h := (map_same_layer g.symm ((g (n, chosen)).1, chosen) (g (n, chosen))).2 rfl
    simpa using h
  right_inv n := by
    have h := (map_same_layer g ((g.symm (n, chosen)).1, chosen) (g.symm (n, chosen))).2 rfl
    simpa using h

private theorem layerPerm_apply (g : Aut) (n : ℤ) (a : Pair) :
    layerPerm g n = (g (n, a)).1 :=
  (map_same_layer g (n, chosen) (n, a)).2 rfl

private def layerHom : Aut →* Equiv.Perm ℤ where
  toFun := layerPerm
  map_one' := rfl
  map_mul' f g := by
    ext n
    change (f (g (n, chosen))).1 = layerPerm f ((g (n, chosen)).1)
    exact (layerPerm_apply f _ _).symm

private theorem layer_near (g : Aut) {i j : ℤ} (h : Near i j) :
    Near (layerPerm g i) (layerPerm g j) := by
  have ha : graph.Adj (g (i, chosen)) (g (j, chosen)) :=
    g.map_rel_iff.mpr (Or.inl h)
  rcases ha with ha | ⟨ha, _, _⟩
  · exact ha
  · have h' := (map_same_layer g (i, chosen) (j, chosen)).1 ha
    obtain h | h := h <;> omega


private def pairPerm (σ : Equiv.Perm (Fin 8)) : Equiv.Perm Pair where
  toFun p := ⟨p.val.map σ.toEmbedding, by simpa using p.2⟩
  invFun p := ⟨p.val.map σ.symm.toEmbedding, by simpa using p.2⟩
  left_inv p := by
    apply Subtype.ext
    ext a
    simp
  right_inv p := by
    apply Subtype.ext
    ext a
    simp

private theorem pairPerm_mem (σ : Equiv.Perm (Fin 8)) (p : Pair) (a : Fin 8) :
    a ∈ (pairPerm σ p).val ↔ σ.symm a ∈ p.val := by
  change a ∈ p.val.map σ.toEmbedding ↔ _
  simp

private def shiftAut (d : ℤ) (σ : Equiv.Perm (Fin 8)) : Aut where
  toEquiv := (Equiv.addRight d).prodCongr (pairPerm σ)
  map_rel_iff' := by
    intro u v
    change
      (Near (u.1 + d) (v.1 + d) ∨ ((u.1 + d = v.1 + d) ∧
        pairPerm σ u.2 ≠ pairPerm σ v.2 ∧ Intersects (pairPerm σ u.2) (pairPerm σ v.2))) ↔ _
    have hnear : Near (u.1 + d) (v.1 + d) ↔ Near u.1 v.1 := by
      unfold Near
      omega
    have hint : Intersects (pairPerm σ u.2) (pairPerm σ v.2) ↔ Intersects u.2 v.2 := by
      simp only [Intersects, pairPerm_mem]
      exact (σ.symm.surjective.exists (p := fun a => a ∈ u.2.val ∧ a ∈ v.2.val)).symm
    change _ ↔ (Near u.1 v.1 ∨ (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ Intersects u.2 v.2))
    rw [hnear, add_left_inj, (pairPerm σ).injective.ne_iff, hint]

private theorem graph_transitive (u v : Vertex) : ∃ g : Aut, g u = v := by
  classical
  let e : u.2.val ≃ v.2.val := Finset.equivOfCardEq (u.2.2.trans v.2.2.symm)
  refine ⟨shiftAut (v.1 - u.1) e.extendSubtype, Prod.ext (by change u.1 + (v.1 - u.1) = v.1; omega) ?_⟩
  change pairPerm e.extendSubtype u.2 = v.2
  apply Subtype.ext
  ext a
  change a ∈ u.2.val.map e.extendSubtype.toEmbedding ↔ a ∈ v.2.val
  rw [Finset.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact e.extendSubtype_mem b hb
  · intro ha
    let b := e.symm ⟨a, ha⟩
    refine ⟨b, b.2, ?_⟩
    simp [b, Equiv.extendSubtype_apply_of_mem]

private theorem line_fixed (f : Equiv.Perm ℤ)
    (hf : ∀ {x y}, Near x y → Near (f x) (f y))
    (h₀ : f 0 = 0) (h₁ : f 1 = 1) : f = 1 := by
  have forward (i : ℤ) (ha : f i = i) (hb : f (i + 1) = i + 1) :
      f (i + 2) = i + 2 := by
    have hp := hf (x := i + 1) (y := i + 2) (Or.inl (by omega))
    have hne : f (i + 2) ≠ f i := f.injective.ne (by omega)
    unfold Near at hp
    omega
  have back (i : ℤ) (ha : f i = i) (hb : f (i + 1) = i + 1) :
      f (i - 1) = i - 1 := by
    have hp := hf (x := i - 1) (y := i) (Or.inl (by omega))
    have hne : f (i - 1) ≠ f (i + 1) := f.injective.ne (by omega)
    unfold Near at hp
    omega
  have hpos (n : ℕ) : f n = n ∧ f ((n : ℤ) + 1) = (n : ℤ) + 1 := by
    induction n with
    | zero => exact ⟨h₀, h₁⟩
    | succ n ih =>
      push_cast
      exact ⟨ih.2, forward n ih.1 ih.2⟩
  have hneg (n : ℕ) : f (-(n : ℤ)) = -(n : ℤ) ∧
      f (-(n : ℤ) + 1) = -(n : ℤ) + 1 := by
    induction n with
    | zero => exact ⟨h₀, h₁⟩
    | succ n ih =>
      push_cast
      rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega,
        show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
      exact ⟨back (-(n : ℤ)) ih.1 ih.2, ih.1⟩
  ext n
  change f n = n
  cases n with
  | ofNat n => exact (hpos n).1
  | negSucc n => exact (hneg (n + 1)).1


/- A layer stabilizer acts on its 28 vertices and on the two adjacent layers. -/
private def layerStabilizer (Γ : Subgroup Aut) : Subgroup Aut :=
  Γ ⊓ (MulAction.stabilizer (Equiv.Perm ℤ) (0 : ℤ)).comap layerHom

private theorem stabilizer_fixed {Γ : Subgroup Aut} (g : layerStabilizer Γ) :
    layerPerm g.val 0 = 0 :=
  g.2.2

private def fiberHom (S : Subgroup Aut) (n : ℤ)
    (hS : ∀ g : S, layerPerm g.val n = n) : S →* Equiv.Perm Pair where
  toFun g :=
    { toFun := fun a => (g.val (n, a)).2
      invFun := fun a => (g⁻¹.val (n, a)).2
      left_inv := fun a => by
        have h : (n, (g.val (n, a)).2) = g.val (n, a) :=
          Prod.ext ((hS g).symm.trans (layerPerm_apply g.val n a)) rfl
        change (g⁻¹.val (n, (g.val (n, a)).2)).2 = a
        rw [h]
        change (g.val.symm (g.val (n, a))).2 = a
        simp
      right_inv := fun a => by
        have h : (n, (g⁻¹.val (n, a)).2) = g⁻¹.val (n, a) :=
          Prod.ext ((hS g⁻¹).symm.trans (layerPerm_apply g⁻¹.val n a)) rfl
        change (g.val (n, (g⁻¹.val (n, a)).2)).2 = a
        rw [h]
        change (g.val (g.val.symm (n, a))).2 = a
        simp }
  map_one' := rfl
  map_mul' g h := by
    apply Equiv.ext
    intro a
    change (g.val (h.val (n, a))).2 = (g.val (n, (h.val (n, a)).2)).2
    have h' : (n, (h.val (n, a)).2) = h.val (n, a) :=
      Prod.ext ((hS h).symm.trans (layerPerm_apply h.val n a)) rfl
    rw [h']

private abbrev Flag := {n : ℤ // Near 0 n}

private def flagEquiv : Flag ≃ Bool where
  toFun x := decide (x.val = 1)
  invFun b := if b then ⟨1, Or.inl rfl⟩ else ⟨-1, Or.inr rfl⟩
  left_inv x := by
    apply Subtype.ext
    have hx := x.2
    unfold Near at hx
    by_cases h : x.val = 1
    · simp [h]
    · have hm : x.val = -1 := by omega
      simp [hm]
  right_inv b := by cases b <;> decide

private instance : Fintype Flag := Fintype.ofEquiv Bool flagEquiv.symm

private theorem flag_perm_card : Nat.card (Equiv.Perm Flag) = 2 := by
  rw [Nat.card_congr (flagEquiv.permCongr), Nat.card_eq_fintype_card]
  decide

private theorem flag_iff {Γ : Subgroup Aut} (g : layerStabilizer Γ) (i : ℤ) :
    Near 0 (layerPerm g.val i) ↔ Near 0 i := by
  have hf := stabilizer_fixed g
  have hi := stabilizer_fixed g⁻¹
  constructor
  · intro h
    have hh := layer_near (g⁻¹).val h
    have he : layerPerm (g⁻¹).val (layerPerm g.val i) = i := by
      change (layerHom g.val⁻¹ * layerHom g.val) i = i
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rwa [hi, he] at hh
  · intro h
    have hh := layer_near g.val h
    rwa [hf] at hh

private def flagHom (Γ : Subgroup Aut) : layerStabilizer Γ →* Equiv.Perm Flag where
  toFun g := (layerPerm g.val).subtypePerm (flag_iff g)
  map_one' := rfl
  map_mul' g h := by
    ext flag
    change layerPerm (g.val * h.val) flag.val = layerPerm g.val (layerPerm h.val flag.val)
    exact congrArg (fun f : Equiv.Perm ℤ => f flag.val) (layerHom.map_mul g.val h.val)

private theorem flag_ker_layer {Γ : Subgroup Aut} (g : layerStabilizer Γ)
    (h : flagHom Γ g = 1) : g.val ∈ layerHom.ker := by
  apply line_fixed (layerPerm g.val) (fun h' => layer_near _ h') (stabilizer_fixed g)
  exact congrArg (fun f : Equiv.Perm Flag => (f ⟨1, Or.inl rfl⟩).val) h

private theorem layerker_fixed (n : ℤ) (g : layerHom.ker) :
    layerPerm g.val n = n :=
  congrArg (fun f : Equiv.Perm ℤ => f n) (MonoidHom.mem_ker.mp g.2)


private theorem layer_fixing_order (S : Subgroup Aut) (hS : S ≤ layerHom.ker) (g : S)
    (N : ℕ) (hN : N = Fintype.card (Equiv.Perm Pair)) : orderOf g ≠ 0 := by
  have hpos : 0 < N := hN ▸ Fintype.card_pos
  have hPow : g ^ N = 1 := by
    apply Subtype.ext
    apply RelIso.ext
    intro ⟨i, a⟩
    let ρ := fiberHom S i fun u => layerker_fixed i ⟨u.val, hS u.2⟩
    have hh : ρ (g ^ N) = 1 := by rw [map_pow, hN]; exact pow_card_eq_one
    have hsnd : ((g ^ N).val (i, a)).2 = a :=
      congrArg (fun f : Equiv.Perm Pair => f a) hh
    have hfst : ((g ^ N).val (i, a)).1 = i :=
      (layerPerm_apply ((g ^ N).val) i a).symm.trans
        (layerker_fixed i ⟨(g ^ N).val, hS (g ^ N).2⟩)
    exact Prod.ext hfst hsnd
  exact fun h => (orderOf_eq_zero_iff'.mp h) N hpos hPow

/- The stabilizer image has order divisible by 28. The kernel of its action on
   the adjacent layers still has even order, yielding a layer-fixing involution. -/
set_option maxRecDepth 4096 in
private theorem exists_layer_involution (Γ : Subgroup Aut)
    (hΓ : ∀ x y : Vertex, ∃ g ∈ Γ, g x = y) :
    ∃ g : Aut, g ∈ Γ ∧ g ∈ layerHom.ker ∧ orderOf g = 2 := by
  classical
  let S := layerStabilizer Γ
  let K := S ⊓ layerHom.ker
  let φ := (fiberHom S 0 stabilizer_fixed).prod (flagHom Γ)
  let H := φ.range
  let projection : H →* Equiv.Perm Flag :=
    (MonoidHom.snd (Equiv.Perm Pair) (Equiv.Perm Flag)).comp H.subtype
  let projPair : H →* Equiv.Perm Pair :=
    (MonoidHom.fst (Equiv.Perm Pair) (Equiv.Perm Flag)).comp H.subtype
  let : MulAction H Pair := MulAction.compHom Pair projPair
  let := Fintype.ofFinite H
  let := Fintype.ofFinite (MulAction.orbit H chosen)
  let := Fintype.ofFinite (MulAction.stabilizer H chosen)
  have hOrbit : MulAction.orbit H chosen = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨g, hg, hh⟩ := hΓ (0, chosen) (0, a)
    have hg0 : layerPerm g 0 = 0 := congrArg Prod.fst hh
    let gS : S := ⟨g, hg, hg0⟩
    refine ⟨φ.rangeRestrict gS, ?_⟩
    exact congrArg Prod.snd hh
  have hCardOrbit : Fintype.card (MulAction.orbit H chosen) = 28 := by
    rw [← Nat.card_eq_fintype_card, hOrbit, Nat.card_congr (Equiv.Set.univ Pair),
      Nat.card_eq_fintype_card, pair_card]
  have h28 : 28 ∣ Nat.card H := by
    have hc := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H chosen
    rw [hCardOrbit] at hc
    rw [Nat.card_eq_fintype_card]
    exact ⟨_, hc.symm⟩
  have hIndex : Nat.card projection.range * Nat.card projection.ker = Nat.card H := by
    rw [← Subgroup.index_ker, Subgroup.index_mul_card]
  have hsmall : Nat.card projection.range ≤ 2 := by
    rw [← flag_perm_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hpos : 0 < Nat.card projection.range := Nat.card_pos
  have hEven : 2 ∣ Nat.card projection.ker := by
    obtain ⟨k, hk⟩ := h28
    rcases show Nat.card projection.range = 1 ∨ Nat.card projection.range = 2 by omega with h | h
    · rw [h, one_mul, hk] at hIndex
      omega
    · rw [h, hk] at hIndex
      omega
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := projection.ker) 2 hEven
  have hrH : orderOf r.val = 2 := by
    rwa [← Subgroup.orderOf_mk r.val r.2]
  obtain ⟨g, hg⟩ := r.val.2
  have hgH : φ.rangeRestrict g = r.val := Subtype.ext hg
  have hflag : flagHom Γ g = 1 := by
    have hk := MonoidHom.mem_ker.mp r.2
    rwa [← hgH] at hk
  let gK : K := ⟨g.val, g.2, flag_ker_layer g hflag⟩
  let ψ : K →* H := φ.rangeRestrict.comp (Subgroup.inclusion inf_le_left)
  have hgEven : 2 ∣ orderOf gK := by
    have hh := orderOf_map_dvd ψ gK
    change orderOf (φ.rangeRestrict g) ∣ orderOf gK at hh
    rwa [hgH, hrH] at hh
  have hgFinite : orderOf gK ≠ 0 := layer_fixing_order K inf_le_right gK _ rfl
  let u := gK ^ (orderOf gK / 2)
  have hu : orderOf u = 2 := orderOf_pow_orderOf_div hgFinite hgEven
  exact ⟨u.val, u.2.1.1, u.2.2, (Subgroup.orderOf_mk u.val u.2).symm.trans hu⟩


private theorem pair_eq {p : Pair} {a b : Fin 8} (hne : a ≠ b)
    (ha : a ∈ p.val) (hb : b ∈ p.val) : p = mkPair a b hne := by
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le
  · change ({a, b} : Finset (Fin 8)) ⊆ p.val
    exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  · simp [mkPair, hne, p.2]

private theorem pair_other {p : Pair} {a : Fin 8} (ha : a ∈ p.val) :
    ∃ b, ∃ hb : a ≠ b, p = mkPair a b hb := by
  obtain ⟨x, y, hxy, h⟩ := Finset.card_eq_two.mp p.2
  rw [h, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨y, hxy, Subtype.ext h⟩
  · exact ⟨x, hxy.symm, Subtype.ext (h.trans (Finset.pair_comm _ _))⟩

/- A pairwise-intersecting family of pairs with more than three members is a star subset. -/
private theorem clique_common (C : Set Pair) (hC : 3 < C.ncard)
    (h : ∀ p ∈ C, ∀ q ∈ C, Intersects p q) :
    ∃ a, ∀ p ∈ C, a ∈ p.val := by
  classical
  by_contra! hno
  have hne : C.Nonempty := by
    by_contra! hn
    rw [hn, Set.ncard_empty] at hC
    omega
  obtain ⟨p, hp⟩ := hne
  obtain ⟨a, b, hab, hpval⟩ := Finset.card_eq_two.mp p.2
  obtain ⟨q, hq, hqa⟩ := hno a
  obtain ⟨x, hxp, hxq⟩ := h p hp q hq
  have hbq : b ∈ q.val := by
    rw [hpval, Finset.mem_insert, Finset.mem_singleton] at hxp
    rcases hxp with rfl | rfl
    · contradiction
    · exact hxq
  obtain ⟨c, hbc, rfl⟩ := pair_other hbq
  have hac : a ≠ c := by
    intro he
    exact hqa (by simp [mkPair, he])
  obtain ⟨r, hr, hrb⟩ := hno b
  have har : a ∈ r.val := by
    obtain ⟨x, hxp, hxr⟩ := h p hp r hr
    rw [hpval, Finset.mem_insert, Finset.mem_singleton] at hxp
    rcases hxp with rfl | rfl
    · exact hxr
    · contradiction
  have hcr : c ∈ r.val := by
    obtain ⟨x, hxq, hxr⟩ := h (mkPair b c hbc) hq r hr
    change x ∈ ({b, c} : Finset (Fin 8)) at hxq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxq
    rcases hxq with rfl | rfl
    · contradiction
    · exact hxr
  have hrval : r.val = {a, c} := congrArg Subtype.val (pair_eq hac har hcr)
  have hSub : C ⊆ {p, mkPair b c hbc, r} := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have htp : Intersects p t := h p hp t ht
    have htq : Intersects (mkPair b c hbc) t := h (mkPair b c hbc) hq t ht
    have htr : Intersects r t := h r hr t ht
    have aux (p' : Pair) (a' b' : Fin 8) (he : p'.val = {a', b'}) :
        Intersects p' t → a' ∈ t.val ∨ b' ∈ t.val := by
      rintro ⟨x, hx, hx'⟩
      rw [he, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl hx'
      · exact Or.inr hx'
    have h₁ := aux p a b hpval htp
    have h₂ := aux (mkPair b c hbc) b c rfl htq
    have h₃ := aux r a c hrval htr
    by_cases ha : a ∈ t.val
    · rcases h₂ with hb | hc
      · exact Or.inl ((pair_eq hab ha hb).trans (Subtype.ext hpval.symm))
      · exact Or.inr (Or.inr ((pair_eq hac ha hc).trans (Subtype.ext hrval.symm)))
    · exact Or.inr (Or.inl (pair_eq hbc (h₁.resolve_left ha) (h₃.resolve_left ha)))
  have hle := Set.ncard_le_ncard hSub
  have h3 : ({p, mkPair b c hbc, r} : Set Pair).ncard ≤ 3 := by
    calc
      _ ≤ ({mkPair b c hbc, r} : Set Pair).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right (by
        simpa only [Set.ncard_singleton] using Set.ncard_insert_le (mkPair b c hbc) ({r} : Set Pair)) 1
  omega


private def Star (a : Fin 8) : Set Pair := {p | a ∈ p.val}

private theorem star_card (a : Fin 8) : (Star a).ncard = 7 := by
  classical
  have hc : ∀ a : Fin 8, ((Finset.univ : Finset Pair).filter (fun p => a ∈ p.val)).card = 7 := by
    decide
  let hf := (Star a).toFinite
  have he : hf.toFinset = (Finset.univ : Finset Pair).filter (fun p => a ∈ p.val) := by
    ext p
    simp [Star]
  rw [Set.ncard_eq_toFinset_card _ hf, he]
  exact hc a

private theorem star_inclusion {a b : Fin 8} (h : Star a ⊆ Star b) : a = b := by
  by_contra hne
  have hex : ∀ a b : Fin 8, ∃ c : Fin 8, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hca, hcb⟩ := hex a b
  have hmem : mkPair a c hca.symm ∈ Star a := by simp [Star, mkPair]
  have hnmem : mkPair a c hca.symm ∉ Star b := by simp [Star, mkPair, Ne.symm hne, hcb.symm]
  exact hnmem (h hmem)

/- An involution permutes the stars. An exchanged pair of stars determines a fixed vertex. -/
private theorem involution_pair_fixed (f : Equiv.Perm Pair)
    (hff : ∀ p, f (f p) = p)
    (hf : ∀ p q, Intersects p q → Intersects (f p) (f q)) :
    ∃ p, f p = p := by
  have hStar (a : Fin 8) : ∃ b, ∀ p ∈ Star a, f p ∈ Star b := by
    have hi : 3 < (f '' Star a).ncard := by
      rw [Set.ncard_image_of_injective _ f.injective, star_card]
      decide
    have hclique : ∀ p ∈ f '' Star a, ∀ q ∈ f '' Star a, Intersects p q := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact hf p q ⟨a, hp, hq⟩
    obtain ⟨b, hb⟩ := clique_common (f '' Star a) hi hclique
    exact ⟨b, fun p hp => hb (f p) ⟨p, hp, rfl⟩⟩
  have hSwap (a b : Fin 8) (hab : ∀ p ∈ Star a, f p ∈ Star b) :
      ∀ p ∈ Star b, f p ∈ Star a := by
    obtain ⟨c, hbc⟩ := hStar b
    have hac : Star a ⊆ Star c := by
      intro p hp
      simpa [hff p] using hbc (f p) (hab p hp)
    rwa [star_inclusion hac]
  have hpair (a b : Fin 8) (hne : a ≠ b)
      (hab : ∀ p ∈ Star a, f p ∈ Star b) (hba : ∀ p ∈ Star b, f p ∈ Star a) :
      f (mkPair a b hne) = mkPair a b hne := by
    apply pair_eq hne
    · exact hba _ (by simp [Star, mkPair])
    · exact hab _ (by simp [Star, mkPair])
  obtain ⟨b, hb⟩ := hStar 0
  by_cases hb0 : (0 : Fin 8) = b
  · subst b
    obtain ⟨c, hc⟩ := hStar 1
    by_cases hc1 : (1 : Fin 8) = c
    · subst c
      refine ⟨chosen, pair_eq (by decide : (0 : Fin 8) ≠ 1) ?_ ?_⟩
      · exact hb chosen (by simp [Star, chosen, mkPair])
      · exact hc chosen (by simp [Star, chosen, mkPair])
    · exact ⟨mkPair 1 c hc1, hpair 1 c hc1 hc (hSwap 1 c hc)⟩
  · exact ⟨mkPair 0 b hb0, hpair 0 b hb0 hb (hSwap 0 b hb)⟩

private theorem fixed_in_each_layer (g : Aut) (hg : g ∈ layerHom.ker) (hord : orderOf g = 2)
    (i : ℤ) : ∃ p, g (i, p) = (i, p) := by
  let g' : layerHom.ker := ⟨g, hg⟩
  let ρ := fiberHom layerHom.ker i (layerker_fixed i)
  have hsq : ρ g' * ρ g' = 1 := by
    rw [← map_mul, ← pow_two]
    have hh : g' ^ 2 = 1 := by
      apply Subtype.ext
      change g ^ 2 = 1
      rw [← hord]
      exact pow_orderOf_eq_one g
    rw [hh, map_one]
  have hinv (p : Pair) : ρ g' (ρ g' p) = p :=
    congrArg (fun f : Equiv.Perm Pair => f p) hsq
  have hpres (p q : Pair) (h : Intersects p q) : Intersects (ρ g' p) (ρ g' q) := by
    by_cases hpq : p = q
    · subst q
      obtain ⟨x, hx, hy, hset⟩ := Finset.card_eq_two.mp (ρ g' p).2
      exact ⟨x, by simp [hset], by simp [hset]⟩
    · have hadj : graph.Adj (i, p) (i, q) := Or.inr ⟨rfl, hpq, h⟩
      have himg := g.map_rel_iff.mpr hadj
      have hpos (a : Pair) : (g (i, a)).1 = i :=
        (layerPerm_apply g i a).symm.trans (layerker_fixed i g')
      rcases himg with himg | ⟨_, _, hint⟩
      · rw [hpos p, hpos q] at himg
        obtain h | h := himg <;> omega
      · exact hint
  obtain ⟨p, hp⟩ := involution_pair_fixed (ρ g') hinv hpres
  exact ⟨p, Prod.ext ((layerPerm_apply g i p).symm.trans (layerker_fixed i g')) hp⟩


private theorem spaced_layer_transversal (p : ℤ → Pair) :
    let Z := Set.range (fun i : ℤ => ((3 * i, p i) : Vertex))
    Z.Pairwise (fun x y => 3 ≤ graph.dist x y) ∧
      (∀ Y : Set Vertex, Z ⊆ Y → Y.Pairwise (fun x y => 3 ≤ graph.dist x y) → Y ⊆ Z) := by
  intro Z
  constructor
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    obtain ⟨w, hw⟩ := graph_connected.exists_walk_length_eq_dist
      (3 * i, p i) (3 * j, p j)
    have ⟨hlo, hhi⟩ := layer_dist_bounds w
    change 3 * i - (w.length : ℤ) ≤ 3 * j at hlo
    change 3 * j ≤ 3 * i + (w.length : ℤ) at hhi
    change 3 ≤ graph.dist (3 * i, p i) (3 * j, p j)
    omega
  · intro Y hZY hY y hy
    by_contra hyZ
    let i := if y.1 % 3 = 2 then y.1 / 3 + 1 else y.1 / 3
    let z : Vertex := (3 * i, p i)
    have hzZ : z ∈ Z := ⟨i, rfl⟩
    have hclose : Near y.1 (3 * i) ∨ y.1 = 3 * i := by
      dsimp [i, Near]
      split_ifs <;> omega
    have hdist : graph.dist y z ≤ 2 := by
      rcases hclose with near | eq
      · have h : graph.Adj y z := Or.inl near
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]
        decide
      · have hy_eq : y = (3 * i, y.2) := Prod.ext eq rfl
        rw [hy_eq]
        exact dist_same_layer (3 * i) y.2 (p i)
    have hyz : y ≠ z := fun h => hyZ (h ▸ hzZ)
    exact (not_le_of_gt (by omega : graph.dist y z < 3)) (hY hy (hZY hzZ) hyz)

end GraphCounterexample

open GraphCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_511411.main := by
  classical
  have hInf : Infinite Vertex := Infinite.of_injective
    (fun i : ℤ => (i, chosen)) (fun _ _ h => congrArg Prod.fst h)
  refine ⟨Vertex, graph, hInf, graph_connected, locally_finite_graph, graph_transitive, ?_⟩
  intro Γ hΓ
  obtain ⟨g, hgΓ, hgLayer, horder⟩ := exists_layer_involution Γ hΓ
  have hne : g ≠ 1 := by
    intro h
    simp [h] at horder
  choose p hp using fun i : ℤ => fixed_in_each_layer g hgLayer horder (3 * i)
  let Z : Set Vertex := Set.range (fun i : ℤ => (3 * i, p i))
  obtain ⟨hsep, hmax⟩ := spaced_layer_transversal p
  refine ⟨g, Z, hgΓ, hne, hsep, hmax, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hp i
