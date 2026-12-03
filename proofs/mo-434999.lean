import OMAStatements.S_mo_434999

namespace OMA.X_mo_434999

open OMA.S_mo_434999 Set Filter
open scoped Topology ContDiff

noncomputable section

def wall (a x : ℝ) := Real.sqrt (1+(x-a)^2)-1

theorem wall_low (a x : ℝ) : |x-a| ≤ wall a x+1 := by
  simpa [wall,Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt (show (x-a)^2 ≤ 1+(x-a)^2 by linarith))

theorem wall_nonneg (a x : ℝ) : 0 ≤ wall a x := by
  unfold wall
  have h := Real.sqrt_le_sqrt (show 1 ≤ 1+(x-a)^2 by nlinarith)
  simpa using h

theorem wall_zero (a : ℝ) : wall a a = 0 := by simp [wall]

theorem wall_smooth (a : ℝ) : ContDiff ℝ 1 (wall a) := by
  unfold wall
  fun_prop (disch := first | positivity | intro x; positivity)

theorem wall_deriv (a x : ℝ) : |deriv (wall a) x| ≤ 1 := by
  have h := (((((hasDerivAt_id x).sub_const a).pow 2).const_add 1).sqrt (by dsimp; positivity)).sub_const 1
  change |deriv (fun y => Real.sqrt (1+(y-a)^2)-1) x| ≤ 1
  simp only [Pi.pow_apply,id_eq] at h
  rw [h.deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, id_eq, mul_one, abs_div]
  simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity)))).mpr
  have hh := wall_low a x
  dsimp [wall] at hh
  linarith

def clockPen (t₀ η K t : ℝ) := η*t+K*Real.smoothTransition (t-t₀)

theorem clock_smooth (t₀ η K : ℝ) : ContDiff ℝ 1 (clockPen t₀ η K) := by
  unfold clockPen
  exact (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem clock_nonneg {t₀ η K t : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    0 ≤ clockPen t₀ η K t := add_nonneg (mul_nonneg hη ht)
      (mul_nonneg hK (Real.smoothTransition.nonneg _))

theorem clock_deriv {t₀ η K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    η ≤ deriv (clockPen t₀ η K) t := by
  have hm : Monotone (fun t : ℝ => K*Real.smoothTransition (t-t₀)) := by
    intro s t h
    exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (sub_le_sub_right h _)) hK
  have hd : DifferentiableAt ℝ (fun t : ℝ => K*Real.smoothTransition (t-t₀)) t :=
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)) :
      ContDiff ℝ 1 _).differentiable (by norm_num)) t
  have hh := (((hasDerivAt_id t).const_mul η).add hd.hasDerivAt).deriv
  change η ≤ deriv (fun t => η*t + K*Real.smoothTransition (t-t₀)) t
  change η ≤ deriv ((fun y : ℝ => η * id y) + fun t => K*Real.smoothTransition (t-t₀)) t
  rw [hh]
  simpa using (hm.deriv_nonneg (x := t))

def penalty (h : ℝ → ℝ) (K δ a : ℝ) (p q : Point) :=
  h p.1+h q.1+K*((p.1-q.1)^2+(p.2-q.2)^2)+δ*wall a p.2

def score (u v : Point → ℝ) (h : ℝ → ℝ) (K δ a : ℝ) (p q : Point) :=
  u p-v q-penalty h K δ a p q

theorem max_in_slab {T R : ℝ} {J : Point → Point → ℝ} {p₀ : Point}
    (hJ : ContinuousOn (Function.uncurry J) (slab T ×ˢ slab T))
    (h₀ : p₀ ∈ slab T) (hpos : 0 < J p₀ p₀)
    (hbox : ∀ p ∈ slab T, ∀ q ∈ slab T, 0 ≤ J p q → |p.2| ≤ R ∧ |q.2| ≤ R) :
    ∃ p ∈ slab T, ∃ q ∈ slab T, J p₀ p₀ ≤ J p q ∧
      ∀ z ∈ slab T, ∀ w ∈ slab T, J z w ≤ J p q := by
  let B := Icc 0 T ×ˢ Icc (-R) R
  have hsub : B ⊆ slab T := fun _ hp => ⟨hp.1,trivial⟩
  have memB (p : Point) (hp : p ∈ slab T) (hx : |p.2| ≤ R) : p ∈ B := ⟨hp.1,abs_le.mp hx⟩
  have hp₀ := memB p₀ h₀ (hbox p₀ h₀ p₀ h₀ hpos.le).1
  have hc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨p,q⟩, hpq, hm⟩ := (hc.prod hc).exists_isMaxOn ⟨(p₀,p₀),hp₀,hp₀⟩
    (hJ.mono (Set.prod_mono hsub hsub))
  have hbase : J p₀ p₀ ≤ J p q := hm (show (p₀,p₀) ∈ B ×ˢ B from ⟨hp₀,hp₀⟩)
  refine ⟨p,hsub hpq.1,q,hsub hpq.2,hbase,?_⟩
  intro z hz w hw
  by_cases hn : 0 ≤ J z w
  · obtain ⟨hh,hh'⟩ := hbox z hz w hw hn
    exact hm (show (z,w) ∈ B ×ˢ B from ⟨memB _ hz hh,memB _ hw hh'⟩)
  · linarith

theorem optimum_test {H u v h K δ a T} {p q : Point}
    (hs : subsolution H u) (hv : supersolution H v) (hc : ContDiff ℝ 1 h)
    (hp : p.1 ∈ Ioo 0 T) (hq : q.1 ∈ Ioo 0 T)
    (hm : ∀ z ∈ slab T, ∀ w ∈ slab T, score u v h K δ a z w ≤ score u v h K δ a p q) :
    deriv h p.1 + deriv h q.1 ≤ H (2*K*(p.2-q.2)) -
      H (2*K*(p.2-q.2)+δ*deriv (wall a) p.2) := by
  let f := fun z : Point => h z.1 + K*(z.1-q.1)^2 + (K*(z.2-q.2)^2+δ*wall a z.2)
  let g := fun z : Point => -h z.1 - K*(p.1-z.1)^2 - K*(p.2-z.2)^2
  have nh {z : Point} (hz : z.1 ∈ Ioo 0 T) : slab T ∈ 𝓝 z :=
    prod_mem_nhds (Icc_mem_nhds hz.1 hz.2) Filter.univ_mem
  have hpS : p ∈ slab T := ⟨⟨hp.1.le,hp.2.le⟩,trivial⟩
  have hqS : q ∈ slab T := ⟨⟨hq.1.le,hq.2.le⟩,trivial⟩
  have hf : IsLocalMax (fun z => u z-f z) p := by
    filter_upwards [nh hp] with z hz
    have hh := hm z hz q hqS
    dsimp [score,penalty,f] at *
    linarith
  have hg : IsLocalMin (fun z => v z-g z) q := by
    filter_upwards [nh hq] with w hw
    have hh := hm p hpS w hw
    dsimp [score,penalty,g] at *
    linarith
  have hw := wall_smooth a
  have wd := hw.differentiable (by norm_num)
  have hd := hc.differentiable (by norm_num)
  have hfS : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
  have hgS : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have hs' := hs p hp.1 f hfS hf
  have hv' := hv q hq.1 g hgS hg
  have dft := (((hd p.1).hasDerivAt.add ((((hasDerivAt_id p.1).sub_const q.1).pow 2).const_mul K)).add_const
    (K*(p.2-q.2)^2+δ*wall a p.2)).deriv
  have dfx := ((((((hasDerivAt_id p.2).sub_const q.2).pow 2).const_mul K).add
    ((wd p.2).hasDerivAt.const_mul δ)).const_add (h p.1+K*(p.1-q.1)^2)).deriv
  have dgt := ((((hd q.1).hasDerivAt.neg).sub
    ((((hasDerivAt_id q.1).const_sub p.1).pow 2).const_mul K)).sub_const (K*(p.2-q.2)^2)).deriv
  have dgx := (((((hasDerivAt_id q.2).const_sub p.2).pow 2).const_mul K).const_sub
    (-h q.1-K*(p.1-q.1)^2)).deriv
  dsimp [f] at hs'
  dsimp [g] at hv'
  simp only [id_eq,Function.comp_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,Pi.pow_apply] at dft dfx dgt dgx
  rw [dft,dfx] at hs'
  rw [dgt,dgx] at hv'
  norm_num at hs' hv'
  ring_nf at hs' hv' ⊢
  linarith

theorem comparison {H : ℝ → ℝ} (hH : Continuous H) {u v : Point → ℝ}
    (hu : regular u) (hv : regular v) (sub : subsolution H u) (sup : supersolution H v)
    (hinit : ∀ x, u (0,x) ≤ v (0,x)) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (a : ℝ) :
    u (t₀,a) ≤ v (t₀,a) := by
  by_contra! hfail
  let D := u (t₀,a)-v (t₀,a)
  have hD : 0 < D := sub_pos.mpr hfail
  let T := t₀+2
  have hT : 0 < T := by dsimp [T]; linarith
  obtain ⟨uC,bu,hbu⟩ := hu T hT
  obtain ⟨vC,bv,hbv⟩ := hv T hT
  let B := |bu|+|bv|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hub (z : Point) (hz : z ∈ slab T) : u z ≤ B := by
    have hh := hbu z hz
    dsimp [B]
    linarith [le_abs_self (u z),le_abs_self bu,abs_nonneg bv]
  have hvb (z : Point) (hz : z ∈ slab T) : -B ≤ v z := by
    have hh := hbv z hz
    dsimp [B]
    linarith [neg_abs_le (v z),le_abs_self bv,abs_nonneg bu]
  obtain ⟨ru,hru,uu⟩ := Metric.uniformContinuousOn_iff.mp uC (D/2) (by positivity)
  obtain ⟨rv,hrv,vv⟩ := Metric.uniformContinuousOn_iff.mp vC (D/2) (by positivity)
  let r := min 1 (min ru rv)
  have hr : 0 < r := lt_min (by norm_num) (lt_min hru hrv)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hru' : r ≤ ru := (min_le_right _ _).trans (min_le_left _ _)
  have hrv' : r ≤ rv := (min_le_right _ _).trans (min_le_right _ _)
  let K := (2*B+1)/r^2
  have hK : 0 < K := by dsimp [K]; positivity
  have hKr : K*r^2 = 2*B+1 := div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hr))
  let η := D/(8*(t₀+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₀ : 2*η*t₀ < D/2 := by
    have hmul : η*(8*(t₀+1)) = D := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let h := clockPen t₀ η (2*B+1)
  have hc : ContDiff ℝ 1 h := clock_smooth _ _ _
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ h t := clock_nonneg hη.le (by positivity) ht
  have hend : 2*B < h T := by
    change 2*B < η*T+(2*B+1)*Real.smoothTransition (T-t₀)
    rw [Real.smoothTransition.one_of_one_le (by dsimp [T]; linarith)]
    nlinarith [mul_pos hη hT]
  let R := 2*K+2
  have hHC := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-R) R) hH.continuousOn
  obtain ⟨d,hd,hdiff⟩ := Metric.uniformContinuousOn_iff.mp hHC η hη
  let δ := min 1 (d/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδd : δ < d := (min_le_right _ _).trans_lt (by linarith)
  let J := score u v h K δ a
  let p₀ : Point := (t₀,a)
  have h₀ : p₀ ∈ slab T := ⟨⟨ht₀,by dsimp [p₀,T]; linarith⟩,trivial⟩
  have hbase : D/2 < J p₀ p₀ := by
    have hh : h t₀ = η*t₀ := by simp [h,clockPen]
    dsimp [J,score,penalty,p₀]
    rw [hh,wall_zero]
    dsimp [D] at hη₀ ⊢
    linarith
  have control (p : Point) (hp : p ∈ slab T) (q : Point) (hq : q ∈ slab T) (hj : 0 ≤ J p q) :
      dist p q < r ∧ δ*wall a p.2 ≤ 2*B ∧ h p.1 ≤ 2*B ∧ h q.1 ≤ 2*B := by
    have hraw : h p.1+h q.1+K*((p.1-q.1)^2+(p.2-q.2)^2)+δ*wall a p.2 ≤ 2*B := by
      dsimp [J,score,penalty] at hj
      linarith [hub p hp,hvb q hq]
    have h1 := hn p.1 hp.1.1
    have h2 := hn q.1 hq.1.1
    have h3 := mul_nonneg hδ.le (wall_nonneg a p.2)
    have h4 := mul_nonneg hK.le (sq_nonneg (p.1-q.1))
    have h5 := mul_nonneg hK.le (sq_nonneg (p.2-q.2))
    rw [mul_add] at hraw
    have close (s : ℝ) (hs : K*s^2 ≤ 2*B) : |s| < r := by
      by_contra! hh
      have hpow : r^2 ≤ s^2 := by simpa using pow_le_pow_left₀ hr.le hh 2
      linarith [mul_le_mul_of_nonneg_left hpow hK.le]
    exact ⟨by rw [Prod.dist_eq,max_lt_iff]; exact ⟨close _ (by linarith),close _ (by linarith)⟩,
      by linarith,by linarith,by linarith⟩
  have hbox (p : Point) (hp : p ∈ slab T) (q : Point) (hq : q ∈ slab T) (hj : 0 ≤ J p q) :
      |p.2| ≤ |a|+2*B/δ+3 ∧ |q.2| ≤ |a|+2*B/δ+3 := by
    have hh := control p hp q hq hj
    have hwall : wall a p.2 ≤ 2*B/δ := (le_div_iff₀ hδ).2 (by linarith [hh.2.1])
    have hp' : |p.2| ≤ |a|+2*B/δ+1 := by
      have hs := abs_add_le (p.2-a) a
      rw [sub_add_cancel] at hs
      linarith [wall_low a p.2]
    have hdist : |p.2-q.2| < r := (max_lt_iff.mp (show max (dist p.1 q.1) (dist p.2 q.2) < r from hh.1)).2
    have hs := abs_add_le (q.2-p.2) p.2
    rw [sub_add_cancel, abs_sub_comm q.2 p.2] at hs
    constructor <;> linarith
  have hJC : ContinuousOn (Function.uncurry J) (slab T ×ˢ slab T) := by
    have huc : ContinuousOn (u ∘ Prod.fst) (slab T ×ˢ slab T) := uC.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)
    have hvc : ContinuousOn (v ∘ Prod.snd) (slab T ×ˢ slab T) := vC.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)
    change ContinuousOn (fun z : Point × Point => (u z.1-v z.2)-penalty h K δ a z.1 z.2) _
    apply (huc.sub hvc).sub
    have hw := (wall_smooth a).continuous
    have hc' := hc.continuous
    dsimp [penalty]
    fun_prop
  obtain ⟨p,hp,q,hq,hbest,hm⟩ := max_in_slab hJC h₀ (by linarith) hbox
  have hj : 0 < J p q := by linarith
  obtain ⟨hclose,_,hpend,hqend⟩ := control p hp q hq hj.le
  have hδu : D/2 < u p-v q := by
    have hs : 0 ≤ penalty h K δ a p q := by
      unfold penalty
      exact add_nonneg (add_nonneg (add_nonneg (hn _ hp.1.1) (hn _ hq.1.1))
        (mul_nonneg hK.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))) (mul_nonneg hδ.le (wall_nonneg _ _))
    change J p₀ p₀ ≤ u p-v q-penalty h K δ a p q at hbest
    linarith
  have hpi : p.1 ∈ Ioo 0 T := by
    constructor
    · by_contra! hz
      have he : p.1 = 0 := le_antisymm hz hp.1.1
      have hu₀ : u p ≤ v p := by simpa [← he] using hinit p.2
      have hh := vv p hp q hq (hclose.trans_le hrv')
      change |v p-v q| < D/2 at hh
      linarith [(abs_lt.mp hh).2]
    · exact lt_of_le_of_ne hp.1.2 (by intro eq; rw [eq] at hpend; linarith)
  have hqi : q.1 ∈ Ioo 0 T := by
    constructor
    · by_contra! hz
      have he : q.1 = 0 := le_antisymm hz hq.1.1
      have hu₀ : u q ≤ v q := by simpa [← he] using hinit q.2
      have hh := uu p hp q hq (hclose.trans_le hru')
      change |u p-u q| < D/2 at hh
      linarith [(abs_lt.mp hh).2]
    · exact lt_of_le_of_ne hq.1.2 (by intro eq; rw [eq] at hqend; linarith)
  have htest := optimum_test sub sup hc hpi hqi hm
  let s := 2*K*(p.2-q.2)
  let e := δ*deriv (wall a) p.2
  have he : |e| ≤ δ := by
    dsimp [e]
    rw [abs_mul, abs_of_pos hδ]
    simpa using mul_le_mul_of_nonneg_left (wall_deriv a p.2) hδ.le
  have hs : |s| ≤ 2*K := by
    dsimp [s]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*K)]
    have hx : |p.2-q.2| ≤ 1 := (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans (hclose.le.trans hr1)
    simpa using mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*K by positivity)
  have hsR : s ∈ Icc (-R) R := abs_le.mp (by dsimp [R]; linarith)
  have heR : s+e ∈ Icc (-R) R := abs_le.mp (by dsimp [R]; linarith [abs_add_le s e])
  have hdist : dist s (s+e) < d := by simpa [Real.dist_eq] using he.trans_lt hδd
  have hh := hdiff s hsR (s+e) heR hdist
  change |H s-H (s+e)| < η at hh
  change deriv h p.1 + deriv h q.1 ≤ H s - H (s+e) at htest
  linarith [(abs_lt.mp hh).2, clock_deriv (t₀ := t₀) (η := η) (by positivity : 0 ≤ 2*B+1) p.1,
    clock_deriv (t₀ := t₀) (η := η) (by positivity : 0 ≤ 2*B+1) q.1]

end
end OMA.X_mo_434999

theorem OMA.solution : type_of% @OMA.S_mo_434999.main := by
  intro H hH u v hu hv hs hp hi t ht x
  exact OMA.X_mo_434999.comparison hH hu hv hs hp hi t ht x

