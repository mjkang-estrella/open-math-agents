import OMAStatements.S_mo_334845

namespace OMA.Orchard
open OMA.S_mo_334845 Set Filter Topology

private theorem nearestVisible {d : ℕ} {A : Planting d} {p : ℂ} (hp : p ∈ centers A)
    (hmin : ∀ z ∈ centers A, ‖p‖ ≤ ‖z‖) {r : ℝ} (hr : 0 < r) (hpr : r < ‖p‖) :
    p ∈ visible A r := by
  have hpos := hr.trans hpr
  let c := 1-r/‖p‖
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hpos).mpr hpr)
  refine ⟨hp,fun z hz => hpr.trans_le (hmin z hz),c • p,?_,?_⟩
  · rw [show c • p-p = (c-1) • p by rw [sub_smul c 1,one_smul],norm_smul,Real.norm_eq_abs]
    have he : c-1 = -(r/‖p‖) := by unfold c; ring
    rw [he,abs_neg,abs_of_pos (div_pos hr hpos),div_mul_cancel₀ _ hpos.ne']
  · intro t ht z hz
    have hnorm : ‖c • p‖ = ‖p‖-r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      dsimp [c]; field_simp
    have hd := norm_sub_norm_le z (t • c • p)
    rw [norm_sub_rev, norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hnorm] at hd
    linarith [mul_lt_mul_of_pos_right ht.2 (sub_pos.mpr hpr),hmin z hz]

private theorem smallTree {d : ℕ} (hd : 2 ≤ d) (A : Planting d) :
    ∃ p ∈ centers A, ‖p‖ < ‖(⟨1,1⟩ : ℂ)‖ := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have existsPt : ∃ k : Fin d, A.tree 0 0 k ≠ (⟨1,1⟩ : ℂ) := by
    by_contra! h
    have eq := (A.distinct 0 0) ((h i).trans (h j).symm)
    have := congrArg Fin.val eq; change 0=1 at this; omega
  obtain ⟨k,hk⟩ := existsPt
  let p := A.tree 0 0 k
  obtain ⟨px,px'⟩ : 0 < p.re ∧ p.re ≤ 1 := by simpa [p] using A.re_mem 0 0 k
  obtain ⟨py,py'⟩ : 0 < p.im ∧ p.im ≤ 1 := by simpa [p] using A.im_mem 0 0 k
  have neq : p.re < 1 ∨ p.im < 1 := by
    by_contra! hh
    exact hk (Complex.ext (le_antisymm px' hh.1) (le_antisymm py' hh.2))
  have hs (q : ℂ) : ‖q‖^2 = q.re^2+q.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  refine ⟨p,⟨0,0,k,rfl⟩,?_⟩
  have h1 := hs p
  have h2 := hs (⟨1,1⟩:ℂ)
  simp only at h2
  rcases neq with hr | hi
  · nlinarith [mul_self_lt_mul_self px.le hr, mul_self_le_mul_self py.le py',norm_nonneg p,norm_nonneg (⟨1,1⟩:ℂ)]
  · nlinarith [mul_self_lt_mul_self py.le hi, mul_self_le_mul_self px.le px',norm_nonneg p,norm_nonneg (⟨1,1⟩:ℂ)]

private noncomputable def grid {d : ℕ} (b : ℝ) (hb : 0 < b) (hb' : b < 1) : Planting d := by
  let offset (k : Fin d) := b+(1-b)*((k.val:ℝ)/d)
  refine ⟨fun i j k => ⟨i+offset k,j+1⟩,?_,?_,?_⟩
  · intro i j k
    have hd : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
    have cut : (k.val:ℝ)/d < 1 := (div_lt_one hd).mpr (by exact_mod_cast k.isLt)
    have nn : 0 ≤ (k.val:ℝ)/d := by positivity
    change _ < (i:ℝ)+offset k ∧ _ ≤ _
    dsimp [offset]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb'.le) nn,
      mul_lt_mul_of_pos_left cut (sub_pos.mpr hb')]
  · intro i j k
    exact ⟨by dsimp; linarith,le_rfl⟩
  · intro i j x y h
    have hh := congrArg Complex.re h
    change (i:ℝ) + offset x = i + offset y at hh
    have hpos : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt)
    have hdiv : (x.val:ℝ)/d = (y.val:ℝ)/d := by
      dsimp [offset] at hh
      exact mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hb')) (by linarith)
    exact Fin.ext (by exact_mod_cast (div_left_inj' hpos.ne').mp hdiv)

private theorem defeats {d : ℕ} (hd : 2 ≤ d) (A : Planting d) :
    ∃ (B : Planting d) (r : ℝ), 0 < r ∧ (∀ z, z ∉ visible A r) ∧ (visible B r).Nonempty := by
  obtain ⟨p,hp,hs⟩ := smallTree hd A
  have cont : Continuous (fun t : ℝ => ‖(⟨t,1⟩ : ℂ)‖) := by
    have h : Continuous (fun t : ℝ => (t:ℂ) + Complex.I) := Complex.continuous_ofReal.add continuous_const
    convert h.norm using 1
    funext t; congr 1; apply Complex.ext <;> simp
  have good := (cont.tendsto 1).eventually_const_lt hs
  obtain ⟨b,hb0,hb1,hb⟩ : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ‖p‖ < ‖(⟨b,1⟩:ℂ)‖ := by
    have a : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), ‖p‖ < ‖(⟨x,1⟩:ℂ)‖ := good.filter_mono nhdsWithin_le_nhds
    have c : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), 0 < x := (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    have hl' : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), x < 1 := self_mem_nhdsWithin
    obtain ⟨b,hc,hl,hh⟩ := (c.and (hl'.and a)).exists
    exact ⟨b,hc,hl,hh⟩
  obtain ⟨r,rp,rb⟩ := exists_between hb
  let B : Planting d := grid b hb0 hb1
  let v : ℂ := ⟨b,1⟩
  have hv : v ∈ centers B := by
    refine ⟨0,0,⟨0,by omega⟩,?_⟩
    simp [B,grid,v]
  have least (z : ℂ) (hz : z ∈ centers B) : ‖v‖ ≤ ‖z‖ := by
    obtain ⟨i,j,k,rfl⟩ := hz
    have hx : b ≤ (B.tree i j k).re := by
      change b ≤ (i:ℝ)+(b+(1-b)*((k.val:ℝ)/d))
      have : 0 ≤ (1-b)*((k.val:ℝ)/d) := by positivity
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    have hy : 1 ≤ (B.tree i j k).im := by
      change 1 ≤ (j:ℝ)+1; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hs' (q : ℂ) : ‖q‖^2=q.re^2+q.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    have hv' := hs' v
    change ‖v‖^2 = b^2+1^2 at hv'
    nlinarith [hs' (B.tree i j k),mul_self_le_mul_self hb0.le hx,
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hy,norm_nonneg (B.tree i j k)]
  have hr := (norm_nonneg p).trans_lt rp
  exact ⟨B,r,hr,fun z hz => (rp.trans (hz.2.1 p hp)).false,⟨v,nearestVisible hv least hr rb⟩⟩

end OMA.Orchard

open OMA.S_mo_334845 OMA.Orchard in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334845.main) := by
  intro h
  obtain ⟨A,hA⟩ := h 4 (by norm_num)
  obtain ⟨B,r,hr,none,⟨v,hv⟩⟩ := defeats (by norm_num : 2 ≤ 4) A
  letI : Nonempty (visible B r) := ⟨⟨v,hv⟩⟩
  letI : IsEmpty (visible A r) := ⟨fun z => none z.val z.property⟩
  have hh := hA B r hr
  simpa using hh

