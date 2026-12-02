import OMAStatements.S_arxiv_2209_05389

open OMA.S_arxiv_2209_05389

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs _ hq hupper _ hB _ _ h1 h2
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq2 : 2 < q := lt_trans (lt_add_of_pos_right 2 (by positivity)) hq
  have hqpos : 0 < q := by linarith
  have hnum : 0 < (q-2)*(N:ℝ)-4*s := by
    have hh : 4*s/(N:ℝ) < q-2 := by linarith
    linarith [(div_lt_iff₀ hNpos).mp hh]
  let den := 2*(N:ℝ) - ((N:ℝ)-2*s)*q
  have hden : 0 < den := sub_pos.mpr hupper
  have hk : 0 < kexp N s q := div_pos hnum hden
  have he1 : s*A = B+(q-2)/(2*q)*(N:ℝ)*D := by
    have hh := h2
    field_simp [hqpos.ne'] at hh
    field_simp [hqpos.ne']
    linear_combination q*(N:ℝ)*h1-hh
  have he2 : 2*(1+s)*B-2*s*lam*C = (2*(N:ℝ)/q-((N:ℝ)-2*s))*D := by
    linear_combination h2 - ((N:ℝ)-2*s)*h1
  have hd : (2*(1+s)*B-2*s*lam*C)*q = den*D := by
    unfold den
    field_simp at he2
    linear_combination he2
  have hone : 1+kexp N s q = 2*s*(q-2)/den := by
    change 1+((q-2)*(N:ℝ)-4*s)/den = _
    field_simp [hden.ne']
    unfold den
    ring
  have hPhi : Φ lam q A B C D =
      (1+s)/(2*s)*(1+kexp N s q)*B-(1+kexp N s q)*lam/2*C := by
    rw [hone]
    have hE : Φ lam q A B C D = (q-2)/(2*q)*D := by
      unfold Φ
      field_simp [hqpos.ne']
      linear_combination q*h1
    rw [hE]
    calc
      _ = (q-2)/(2*den)*(2*(1+s)*B-2*s*lam*C) := by
        field_simp [hden.ne',hqpos.ne']
        linear_combination -(q-2)*hd
      _ = _ := by field_simp [hden.ne',hs.ne'] <;> ring
  refine ⟨he1,he2,hk,hPhi,?_⟩
  rw [hPhi]
  have hb : 0 ≤ (1+s)/(2*s)*(1+kexp N s q)*B := by positivity
  linarith
