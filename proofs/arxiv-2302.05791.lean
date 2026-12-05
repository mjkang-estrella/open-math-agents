import OMAStatements.S_arxiv_2302_05791
import Mathlib

open Set
open OMA.S_arxiv_2302_05791

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05791.main := by
  intro m1 m2 m3 m4 m5 h1 h2 h3 h4 h5 h135 h24 h25
  let d := m4 - m5
  have hd : 0 < d := by dsimp [d]; linarith
  have hcoef : m4 * (m3 + m1) - m2 * m5 = d := by
    rw [show m3 + m1 = 1 - m5 by linarith]
    dsimp [d]
    nlinarith [congrArg (fun t : ℝ => t*m5) h24]
  let t (a b : ℝ) := (b - m4*a) / d
  have heq (a b s : ℝ) :
      m4 * ((b - m3*s) - (a + m1*s)) - m2 * (-m5*s - b) = b - m4*a - d*s := by
    calc
      _ = (m2 + m4)*b - m4*a - (m4*(m3+m1)-m2*m5)*s := by ring
      _ = _ := by rw [h24, one_mul, hcoef]
  have hparam (a b x y z : ℝ) :
      LinSys m1 m2 m3 m4 m5 a x y b z ↔
        x = a + m1*t a b ∧ y = b - m3*t a b ∧ z = -m5*t a b := by
    simp only [LinSys, one_div, inv_mul_eq_div, neg_mul]
    constructor
    · rintro ⟨hx, hz, hy⟩
      let s := (b-y)/m3
      have hx' : x-a = s*m1 := (div_eq_iff h1.ne').mp (sub_eq_zero.mp hx).symm
      have hy' : b-y = s*m3 := (div_eq_iff h3.ne').mp rfl
      have hz' : z = (-s)*m5 := (div_eq_iff h5.ne').mp (by
        change -(z/m5) - s = 0 at hz
        linarith)
      have e1 : x = a + m1*s := by linarith
      have e2 : y = b - m3*s := by linarith
      have e3 : z = -m5*s := by linarith
      have hh := (div_eq_div_iff h2.ne' h4.ne').mp (sub_eq_zero.mp hy)
      rw [e1,e2,e3] at hh
      have hs : s = t a b := by
        apply (eq_div_iff hd.ne').mpr
        linarith [heq a b s]
      simpa only [hs, neg_mul] using And.intro e1 (And.intro e2 e3)
    · rintro ⟨rfl,rfl,rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · field_simp
        <;> ring
      · field_simp
        <;> ring
      · apply sub_eq_zero.mpr
        apply (div_eq_div_iff h2.ne' h4.ne').mpr
        have ht : t a b * d = b - m4*a := div_mul_cancel₀ _ hd.ne'
        linarith [heq a b (t a b)]
  let lo := m4 - d/m1
  have hlo : m4 - ((1/m5)*m4-1)/(m1*(1/m5)) = lo := by
    dsimp [lo,d]
    field_simp
    <;> ring
  have hcone (p : ℝ × ℝ) :
      p ∈ ThetaL m1 m4 m5 ↔ p.1 < 0 ∧ p.2 < 0 ∧ p.2 < lo*p.1 ∧ m4*p.1 < p.2 := by
    change (p.1 < 0 ∧ p.2 < 0 ∧
      m4 - ((1/m5)*m4-1)/(m1*(1/m5)) < p.2/p.1 ∧ p.2/p.1 < m4) ↔ _
    rw [hlo]
    constructor
    · rintro ⟨ha,hb,hlo,hup⟩
      exact ⟨ha,hb,(lt_div_iff_of_neg ha).mp hlo,(div_lt_iff_of_neg ha).mp hup⟩
    · rintro ⟨ha,hb,hlo,hup⟩
      exact ⟨ha,hb,(lt_div_iff_of_neg ha).mpr hlo,(div_lt_iff_of_neg ha).mpr hup⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    let p : ℝ × ℝ × ℝ := (a+m1*t a b, b-m3*t a b, -m5*t a b)
    refine ⟨p, (hparam a b _ _ _).mpr ⟨rfl,rfl,rfl⟩, ?_⟩
    rintro ⟨x,y,z⟩ hp
    obtain ⟨hx,hy,hz⟩ := (hparam a b x y z).mp hp
    exact Prod.ext hx (Prod.ext hy hz)
  · let q := (max lo 0 + m4)/2
    have hl : lo < m4 := by dsimp [lo]; linarith [div_pos hd h1]
    have hm : max lo 0 < m4 := max_lt hl h4
    have hq0 : 0 < q := by dsimp [q]; linarith [le_max_right lo (0 : ℝ)]
    have hql : lo < q := by dsimp [q]; linarith [le_max_left lo (0 : ℝ)]
    have hqu : q < m4 := by dsimp [q]; linarith
    refine ⟨(-1,-q), (hcone _).mpr ?_⟩
    dsimp
    constructor
    · norm_num
    refine ⟨by linarith, ?_, ?_⟩ <;> linarith
  · have hset : ThetaL m1 m4 m5 =
        {p : ℝ × ℝ | p.1 < 0} ∩ ({p : ℝ × ℝ | p.2 < 0} ∩
        ({p : ℝ × ℝ | p.2 < lo*p.1} ∩ {p : ℝ × ℝ | m4*p.1 < p.2})) := by
      ext p
      exact hcone p
    rw [hset]
    exact (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        ((isOpen_lt continuous_snd (continuous_const.mul continuous_fst)).inter
          (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd)))
  · intro a b x y z hmem hs
    obtain ⟨ha,hb,hl,hu⟩ := (hcone (a,b)).mp hmem
    obtain ⟨hx,hy,hz⟩ := (hparam a b x y z).mp hs
    have ht : 0 < t a b := div_pos (sub_pos.mpr hu) hd
    have hbound : (a + m1*t a b)*d < 0 := by
      have hh : b < (m4 - d/m1)*a := hl
      have hdiff : (m4 - d/m1)*a*m1 = m4*a*m1-d*a := by field_simp <;> ring
      have hp := mul_lt_mul_of_pos_right hh h1
      rw [hdiff] at hp
      have htt : t a b * d = b - m4*a := div_mul_cancel₀ _ hd.ne'
      calc
        (a + m1*t a b)*d = a*d + m1*(b-m4*a) := by rw [add_mul, mul_assoc, htt]
        _ < 0 := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hx]
      exact lt_of_not_ge (fun h => not_lt_of_ge (mul_nonneg h hd.le) hbound)
    · rw [hy]
      linarith [mul_pos h3 ht]
    · rw [hz]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos h5) ht
