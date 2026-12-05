import OMAStatements.S_arxiv_2312_15521

open Finset OMA.S_arxiv_2312_15521
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15521.main := by
  intro n m e i Q q F φ H h G g
  dsimp only
  intro x₀ lam c₁ c₂ hc₁ hc₂ hb hx₀ hl hd x s
  let K := hardConstraints F φ H h
  let R := relaxed K G g
  let T := feasible K G g
  let f := cost Q q
  let P (z : Vec n × Vec m) := f z.1 + penalty c₁ c₂ z.2
  change (x,s) ∈ R ∧ IsMinOn P R (x,s) ↔ x ∈ T ∧ IsMinOn f T x ∧ s=0
  have he (y : Vec n) (hy : y ∈ T) : (y,0) ∈ R := by
    refine ⟨hy.1,fun i => ⟨by simp,?_⟩⟩
    simpa using hy.2 i
  have hP0 (y : Vec n) : P (y,0) = f y := by simp [P,penalty]
  have hrel (y : Vec n) (t : Vec m) (hyt : (y,t) ∈ R) :
      f x₀ + c₁*(∑ i, t i^2) ≤ P (y,t) := by
    have hh (i : Fin m) : lam i * ((G *ᵥ y) i-g i) ≤ c₂ * t i := by
      have hres : (G *ᵥ y) i-g i ≤ t i := by
        have h0 := (hyt.2 i).2
        change (G *ᵥ y) i ≤ g i+t i at h0
        linarith
      exact (mul_le_mul_of_nonneg_left hres (hl i)).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hb i).le) (hyt.2 i).1)
    have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin m))) => hh i)
    rw [← mul_sum] at hsum
    have hp (i : Fin m) : |t i| = t i := abs_of_nonneg ((hyt.2 i).1)
    have hh := hd y hyt.1
    dsimp [P,penalty]
    simp_rw [hp]
    linarith
  have hbound (y : Vec n) (t : Vec m) (hyt : (y,t) ∈ R) : f x₀ ≤ P (y,t) :=
    (le_add_of_nonneg_right (mul_nonneg hc₁.le (sum_nonneg fun _ _ => sq_nonneg _))).trans (hrel y t hyt)
  constructor
  · rintro ⟨hx,hmin⟩
    have hle : P (x,s) ≤ P (x₀,0) := hmin (he x₀ hx₀)
    rw [hP0] at hle
    have hs : s = 0 := by
      funext i
      have hs0 : (∑ j, s j^2) ≤ 0 := by
        have hh := hrel x s hx
        have he : c₁*(∑ j, s j^2) ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right he hc₁
      have hsmall : s i^2 ≤ ∑ j, s j^2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)
      change s i = 0
      nlinarith [hsmall.trans hs0,sq_nonneg (s i)]
    subst s
    have hx' : x ∈ T := ⟨hx.1,fun i => by simpa using (hx.2 i).2⟩
    refine ⟨hx',fun y hy => ?_,rfl⟩
    have hh : P (x,0) ≤ P (y,0) := hmin (he y hy)
    change f x ≤ f y
    simpa only [hP0] using hh
  · rintro ⟨hx,hmin,rfl⟩
    refine ⟨he x hx,?_⟩
    rintro ⟨y,t⟩ hy
    change P (x,0) ≤ P (y,t)
    rw [hP0]
    exact (hmin hx₀).trans (hbound y t hy)
