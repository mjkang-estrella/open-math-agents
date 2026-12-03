import OMAStatements.S_arxiv_2410_18776

open Set OMA.S_arxiv_2410_18776

namespace OMA.X_arxiv_2410_18776

private theorem enlarge {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E)
    (hK : Convex ℝ K) (x : E) (hx : x ∈ K) (a : E) (ha : a ∈ K)
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r ≤ s) :
    ∃ b ∈ K, r • (a-x) = s • (b-x) := by
  by_cases hs0 : s=0
  · have hr0 : r=0 := by linarith
    exact ⟨x,hx,by simp [hr0,hs0]⟩
  · have hs' := lt_of_le_of_ne hs (Ne.symm hs0)
    let q := r/s
    have hq0 : 0 ≤ q := div_nonneg hr hs
    have hq1 : q ≤ 1 := (div_le_iff₀ hs').mpr (by simpa using h)
    refine ⟨q • a + (1-q) • x,
      hK ha hx hq0 (sub_nonneg.mpr hq1) (by ring),?_⟩
    have hq : s*q=r := by dsimp [q]; exact mul_div_cancel₀ _ hs0
    calc
      _ = s • (q • (a-x)) := by rw [smul_smul,hq]
      _ = _ := by congr 1; module

end OMA.X_arxiv_2410_18776

open OMA.X_arxiv_2410_18776 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ hK hL y hy z hz
  have hprod : radial (K ×ˢ L) (y,z) = radial K y ×ˢ radial L z := by
    ext ⟨u,v⟩
    constructor
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,r,hr,h⟩
      exact ⟨⟨a,ha,r,hr,congrArg Prod.fst h⟩,⟨b,hb,r,hr,congrArg Prod.snd h⟩⟩
    · rintro ⟨⟨a,ha,r,hr,hu⟩,⟨b,hb,s,hs,hv⟩⟩
      let t := max r s
      have ht : 0 ≤ t := hr.trans (le_max_left _ _)
      obtain ⟨a',ha',he⟩ := enlarge K hK y hy a ha r t hr ht (le_max_left _ _)
      obtain ⟨b',hb',he'⟩ := enlarge L hL z hz b hb s t hs ht (le_max_right _ _)
      exact ⟨(a',b'),⟨ha',hb'⟩,t,ht,Prod.ext (hu.trans he) (hv.trans he')⟩
  refine ⟨hprod,by rw [hprod,closure_prod_eq],?_⟩
  intro μ
  constructor
  · intro h
    constructor
    · intro x hx
      have he := h (x,z) ⟨hx,hz⟩
      simpa using he
    · intro w hw
      have he := h (y,w) ⟨hy,hw⟩
      simpa using he
  · rintro ⟨hY,hZ⟩ ⟨x,w⟩ ⟨hx,hw⟩
    have h₁ := hY x hx
    have h₂ := hZ w hw
    change μ (x-y,0) ≤ 0 at h₁
    change μ (0,w-z) ≤ 0 at h₂
    change μ (x-y,w-z) ≤ 0
    rw [show (x-y,w-z) = (x-y,0)+(0,w-z) by simp, map_add]
    linarith
