import OMAStatements.S_mo_186227

namespace OMA.X_mo_186227
open Finset OMA.S_mo_186227
def alt (c i : ℕ) := (i+c)%2
lemma num (c n m : ℕ) (h : n ≤ m+1) :
    (∑ i ∈ Icc n m, alt c i) + (n+c)/2 = (m+1+c)/2 := by
  induction m with
  | zero => interval_cases n <;> simp [alt] <;> omega
  | succ m ih =>
    by_cases h' : n ≤ m+1
    · rw [Finset.sum_Icc_succ_top (by omega)]
      specialize ih h'
      simp only [alt] at *
      omega
    · have e : n = m+2 := by omega
      subst n; simp
lemma adm (p c : ℕ) (hp : Even p) : Adm p (p/2) (alt c) := by
  refine ⟨fun i _ => by dsimp [alt]; omega,?_⟩
  have h := num c 1 p (by omega)
  obtain ⟨k,hk⟩ := hp
  omega
noncomputable def term (f : ℕ → ℕ) (n m : ℕ) : ℝ :=
  if n < m then |((2*(∑ i ∈ Icc n m, f i) : ℕ) : ℝ) - (m+1-n:ℕ)| / (2*(m+1-n:ℕ)) else 0
lemma expand {p : ℕ} {f} (hp : 0 < p) (he : Even p) (hf : Adm p (p/2) f) :
    G p f = ∑ n ∈ Icc 1 p, ∑ m ∈ Icc 1 p, term f n m := by
  unfold G
  have hsum : (∑ i ∈ Icc 1 p, (f i : ℝ)) = (p:ℝ)/2 := by
    rw [← Nat.cast_sum,hf.2]
    obtain ⟨k,rfl⟩ := he
    push_cast
    norm_num <;> omega
  simp_rw [hsum]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  by_cases h : n < m
  · have hD : 0 < (m:ℝ)+1-n := by
      have hh : (n:ℝ) < m+1 := by exact_mod_cast (show n < m+1 by omega)
      linarith
    simp only [term,if_pos h,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_sub (by omega : n ≤ m+1),
      Nat.cast_add,Nat.cast_one]
    rw [← abs_of_pos (show (0:ℝ)<2*((m:ℝ)+1-n) by positivity),← abs_div]
    congr 1
    field_simp [show (p:ℝ)≠0 by positivity,show (m:ℝ)-n+1≠0 by linarith,hD.ne']
    <;> ring
  · simp [term,h]
lemma best (c : ℕ) (f : ℕ → ℕ) (n m : ℕ) : term (alt c) n m ≤ term f n m := by
  by_cases h : n < m
  · simp only [term,if_pos h]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have e := num c n m (by omega)
    let s := ∑ i ∈ Icc n m, alt c i
    let t := ∑ i ∈ Icc n m, f i
    have e' : s + (n+c)/2 = (m+1+c)/2 := e
    have bound : |(2*(s:ℤ)-(m+1-n:ℕ))| ≤ |(2*(t:ℤ)-(m+1-n:ℕ))| := by
      rw [abs_le]
      have a := le_abs_self (2*(t:ℤ)-(m+1-n:ℕ))
      have b := neg_le_abs (2*(t:ℤ)-(m+1-n:ℕ))
      omega
    exact_mod_cast bound
  · simp [term,h]
end OMA.X_mo_186227
open OMA.X_mo_186227 OMA.S_mo_186227 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_186227.main := by
  intro p hp he f hf
  have low (c) (g) (hg : Adm p (p/2) g) : G p (alt c) ≤ G p g := by
    rw [expand hp he (adm p c he),expand hp he hg]
    exact sum_le_sum fun n _ => sum_le_sum fun m _ => best c g n m
  have same (c) (e : ∀ i ∈ Icc 1 p, f i = alt c i) : G p f = G p (alt c) := by
    unfold G
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro m hm
    have eq (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ p) :
        ∑ i ∈ Icc a b, (f i:ℝ) = ∑ i ∈ Icc a b, (alt c i:ℝ) :=
      sum_congr rfl fun i hi => by rw [e i (mem_Icc.mpr ⟨ha.trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hb⟩)]
    rw [eq n m (mem_Icc.mp hn).1 (mem_Icc.mp hm).2, eq 1 p le_rfl le_rfl]
  constructor
  · intro h
    have eq := le_antisymm (low 0 f hf) (h _ (adm p 0 he))
    rw [expand hp he (adm p 0 he),expand hp he hf] at eq
    have adj (i : ℕ) (hi : 1 ≤ i) (hj : i < p) : f i+ f (i+1)=1 := by
      have rows := (sum_eq_sum_iff_of_le (fun n (_ : n ∈ Icc 1 p) =>
        sum_le_sum fun m (_ : m ∈ Icc 1 p) => best 0 f n m)).mp eq
      have cols := (sum_eq_sum_iff_of_le (fun m (_ : m ∈ Icc 1 p) => best 0 f i m)).mp
        (rows i (mem_Icc.mpr ⟨hi,hj.le⟩))
      have e := cols (i+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
      have both : Icc i (i+1) = {i,i+1} := by ext j; simp; omega
      have pa : alt 0 i + alt 0 (i+1) = 1 := by dsimp [alt]; omega
      simp [term,both,pa,show i+1+1-i=2 by omega] at e
      have ez : 2*((f i:ℝ)+f (i+1))-2=0 := abs_eq_zero.mp (by linarith only [e])
      exact_mod_cast (by linarith : (f i:ℝ)+f (i+1)=1)
    let c := (f 1+1)%2
    have all (i : ℕ) (hi : i ∈ Icc 1 p) : f i = alt c i := by
      obtain ⟨il,iu⟩ := mem_Icc.mp hi
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases h0 : i=0
        · subst i; have b := hf.1 1 (mem_Icc.mpr ⟨le_rfl,hp⟩); dsimp [alt,c]; omega
        · have b := adj i (by omega) (by omega)
          have e := ih (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) (by omega)
          dsimp [alt] at *; omega
    by_cases hc : c=0
    · right; simpa [alt,hc] using all
    · have hc' : c=1 := by dsimp [c] at *; omega
      left; simpa [alt,hc'] using all
  · rintro (h|h) g hg
    · rw [same 1 h]; exact low 1 g hg
    · rw [same 0 (by simpa [alt] using h)]; exact low 0 g hg
