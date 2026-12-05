import OMAStatements.S_mo_235069

open Set Filter
namespace OMA.X235069
def m (j : ℕ) := (j.sqrt+1)^2
abbrev I := (j : ℕ) × Fin (2^(m j))
instance : Infinite I := Infinite.of_injective (fun j : ℕ => (⟨j,⟨0,by positivity⟩⟩ : I)) (by intro a b h; exact congrArg Sigma.fst h)
noncomputable def e : I ≃ ℕ := nonempty_equiv_of_countable.some
noncomputable def a (p : ℝ) (i : ℕ) := Real.exp (-Real.log 2*(m (e.symm i).1 : ℝ)/p)
theorem bounds (p : ℝ) (hp : 0<p) (i : ℕ) : 0<a p i ∧ a p i≤1 := by
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg (by norm_num))) (Nat.cast_nonneg _)) hp.le
theorem moment {p q : ℝ} (hp : 0<p) (hq : p<q) :
    Summable (fun i => a p i^q) ∧ ∑' i,a p i^q ≤ (1+p/Real.log 2)*(1+1/(q-p)) := by
  have L : 0<Real.log 2 := Real.log_pos (by norm_num)
  let d := Real.log 2*(q-p)/p
  have hd : 0<d := by dsimp [d]; positivity
  let r := Real.exp (-d)
  have hr : 0<r := Real.exp_pos _
  have hr1 : r<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have row (j : ℕ) : ∑' k : Fin (2^m j),a p (e ⟨j,k⟩)^q=r^(m j) := by
    simp only [a,Equiv.symm_apply_apply,←Real.exp_mul,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (2:ℝ)^m j=Real.exp ((m j:ℝ)*Real.log 2) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
    rw [←Real.exp_add,←Real.exp_nat_mul]
    unfold d
    congr 1
    field_simp; ring
  have geom := summable_geometric_of_lt_one hr.le hr1
  have cmp (j : ℕ) : r^(m j)≤r^j := pow_le_pow_of_le_one hr.le hr1.le (Nat.lt_succ_sqrt' j).le
  have sm : Summable (fun j => r^m j) := geom.of_nonneg_of_le (fun j => (pow_pos hr _).le) cmp
  have sg : Summable (fun i : I => a p (e i)^q) := by
    rw [summable_sigma_of_nonneg (fun i => (Real.rpow_pos_of_pos (bounds p hp _).1 _).le)]
    exact ⟨fun _ => Summable.of_finite,by simpa only [row] using sm⟩
  refine ⟨e.summable_iff.mp sg,?_⟩
  calc
    _ = ∑' j,r^(m j) := by rw [←e.tsum_eq (fun i => a p i^q),sg.tsum_sigma]; simp only [row]
    _ ≤ ∑' j : ℕ,r^j := sm.tsum_le_tsum cmp geom
    _ = (1-r)⁻¹ := tsum_geometric_of_lt_one hr.le hr1
    _ ≤ 1+1/d := by
      have h := Real.add_one_le_exp d
      have h1 : 1 < Real.exp d := Real.one_lt_exp_iff.mpr hd
      rw [show r=(Real.exp d)⁻¹ from Real.exp_neg _]
      field_simp [hd.ne', (Real.exp_pos d).ne', (sub_ne_zero.mpr h1.ne')]
      apply (div_le_iff₀ (sub_pos.mpr h1)).mpr
      nlinarith
    _ ≤ _ := by
      have z : 1/d=(p/Real.log 2)*(1/(q-p)) := by dsimp [d]; field_simp <;> ring
      rw [z]; nlinarith [div_pos hp L,one_div_pos.mpr (sub_pos.mpr hq)]
end OMA.X235069
open OMA.X235069
set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_235069.main := by
  classical
  intro p hp
  have pp : 0<p := by linarith
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := (LinearMap.proj 0).smulRight (a p)
  have app (f : ℕ → ℝ) (i : ℕ) : T f i=f 0*a p i := rfl
  let C := 1+p/Real.log 2
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have c1 : 1≤C := by dsimp [C]; linarith [div_pos pp hl]
  refine ⟨T,C,by linarith,?_,?_,?_⟩
  · intro f M hM hf i
    rw [app,abs_mul,abs_of_pos (bounds p pp i).1]
    exact (mul_le_mul_of_nonneg_left (bounds p pp i).2 (abs_nonneg _)).trans (by simpa using hf 0)
  · intro q hq f hf
    have q0 : 0<q := pp.trans hq
    obtain ⟨sm,bd⟩ := moment pp hq
    have val (i : ℕ) : |T f i|^q=|f 0|^q*a p i^q := by rw [app,abs_mul,abs_of_pos (bounds p pp i).1,Real.mul_rpow (abs_nonneg _) (bounds p pp i).1.le]
    simp_rw [val]
    refine ⟨sm.mul_left _,?_⟩
    rw [tsum_mul_left,Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (tsum_nonneg (fun _ => (Real.rpow_pos_of_pos (bounds p pp _).1 _).le)),one_div,Real.rpow_rpow_inv (abs_nonneg _) q0.ne']
    have bound1 : 1≤C*(1+1/(q-p)) := one_le_mul_of_one_le_of_one_le c1 (by linarith [one_div_pos.mpr (sub_pos.mpr hq)])
    have powle := Real.rpow_le_rpow (tsum_nonneg (fun _ => (Real.rpow_pos_of_pos (bounds p pp _).1 _).le)) bd (inv_nonneg.mpr q0.le)
    have factor : |f 0|≤(∑' i,|f i|^q)^q⁻¹ := by
      rw [← Real.rpow_rpow_inv (abs_nonneg (f 0)) q0.ne']
      exact Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hf.le_tsum 0 (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) (inv_nonneg.mpr q0.le)
    calc
      _ ≤ (∑' i,|f i|^q)^q⁻¹ * (C*(1+1/(q-p))) := mul_le_mul factor (powle.trans (Real.rpow_le_self_of_one_le bound1 (inv_le_one_of_one_le₀ (by linarith)))) (Real.rpow_nonneg (tsum_nonneg (fun _ => (Real.rpow_pos_of_pos (bounds p pp _).1 _).le)) _) (Real.rpow_nonneg (tsum_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _)
      _ = _ := mul_comm _ _
  · intro K
    obtain ⟨r,hr⟩ := exists_nat_gt ((max (2*K) 0)^p)
    have large : 2*K<((r+1:ℕ):ℝ)^(1/p) := by
      have h := Real.rpow_lt_rpow (Real.rpow_nonneg (le_max_right _ _) _) (show (max (2*K) 0)^p<((r+1:ℕ):ℝ) by push_cast; linarith) (one_div_pos.mpr pp)
      rw [one_div,Real.rpow_rpow_inv (le_max_right _ _) pp.ne'] at h
      simpa only [one_div] using lt_of_le_of_lt (le_max_left _ _) h
    let M := (r+1)^2
    let v := Real.exp (-Real.log 2*(M:ℝ)/p)
    have vpos : 0<v := Real.exp_pos _
    let t := v/2
    have ht : 0<t := by dsimp [t]; positivity
    let S := {i | t<a p i}
    have sf : S.Finite := by
      have hs := (moment pp (show p<p+1 by linarith)).1
      have hsmall := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.rpow_pos_of_pos ht (p+1)))
      apply (Filter.mem_cofinite.mp hsmall).subset
      intro x hx
      exact not_lt.mpr (Real.rpow_le_rpow ht.le (le_of_lt hx) (by linarith))
    have row (i : Fin (r+1)) : m (r^2+i.val)=M := by
      dsimp [m,M]; rw [Nat.sqrt_add_eq' r (by have := i.isLt; omega)]
    let emb (x : Fin (r+1) × Fin (2^M)) := e ⟨r^2+x.1.val,Fin.cast (by rw [row]) x.2⟩
    have inj : Function.Injective emb := by
      intro x y h
      have eq := e.injective h
      have i : x.1=y.1 := Fin.ext (by have := congrArg Sigma.fst eq; dsimp at this; omega)
      obtain ⟨x1,x2⟩ := x; obtain ⟨y1,y2⟩ := y
      dsimp at i; subst y1
      have j := congrArg (fun a : I => a.2.val) eq
      exact Prod.ext rfl (Fin.ext j)
    have mem (x) : emb x∈S := by
      change t<a p (e _)
      simp only [a,Equiv.symm_apply_apply,row]
      change v/2<v; linarith
    have card : (r+1)*2^M≤S.ncard := by
      simpa using (Set.ncard_le_ncard_of_injOn emb (fun x _ => mem x) inj.injOn sf (s := Set.univ))
    have scale : v*((2:ℝ)^M)^(1/p)=1 := by
      rw [show (2:ℝ)^M=Real.exp ((M:ℝ)*Real.log 2) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],←Real.exp_mul]
      dsimp [v]; rw [←Real.exp_add]; convert Real.exp_zero using 2 <;> ring
    have low := Real.rpow_le_rpow (show 0≤(((r+1:ℕ):ℝ)*(2:ℝ)^M) by positivity) (show (((r+1:ℕ):ℝ)*(2:ℝ)^M)≤(S.ncard:ℝ) by exact_mod_cast card) (one_div_pos.mpr pp).le
    rw [Real.mul_rpow (by positivity) (by positivity)] at low
    refine ⟨{0},t,by simp,ht,?_,?_⟩
    · simpa [app,abs_of_pos (bounds p pp _).1,S] using sf
    · simp only [Finset.card_singleton,Nat.cast_one,Real.one_rpow,mul_one]
      have same : {n | t < |T (Set.indicator (↑({0}:Finset ℕ) : Set ℕ) 1) n|}=S := by ext i; simp [app,S,abs_of_pos (bounds p pp _).1]
      rw [same]
      have step := mul_le_mul_of_nonneg_left low vpos.le
      calc
        K < (((r+1:ℕ):ℝ)^(1/p))/2 := by linarith
        _ = v*(((r+1:ℕ):ℝ)^(1/p)*((2:ℝ)^M)^(1/p))/2 := by rw [show v*(_*_)=(((r+1:ℕ):ℝ)^(1/p))*(v*((2:ℝ)^M)^(1/p)) by ring,scale,mul_one]
        _ ≤ _ := by dsimp [t]; linarith
