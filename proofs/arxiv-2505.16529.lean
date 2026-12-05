import OMAStatements.S_arxiv_2505_16529

namespace OMA.X_arxiv_2505_16529
open OMA.S_arxiv_2505_16529
def words : Finset Mat := Finset.univ.image
  (fun i : Fin 8 × Fin 2 => a ^ i.1.val * b ^ i.2.val)
end OMA.X_arxiv_2505_16529

open OMA.S_arxiv_2505_16529 OMA.X_arxiv_2505_16529 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_16529.main := by
  let N : Submonoid Mat := {
    carrier := (words : Set Mat)
    one_mem' := by decide +kernel
    mul_mem' := by
      have hc : ∀ x ∈ words, ∀ y ∈ words, x*y ∈ words := by decide +kernel
      exact fun x y hx hy => hc x hx y hy }
  have ha : a ∈ G := Submonoid.subset_closure (by simp)
  have hb : b ∈ G := Submonoid.subset_closure (by simp)
  have eqn : G = N := by
    apply le_antisymm
    · apply Submonoid.closure_le.mpr
      intro x hx
      rcases hx with hx|hx
      · subst x; exact (by decide +kernel : a ∈ words)
      · have hh : x = b := hx; subst x; exact (by decide +kernel : b ∈ words)
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x ∈ words from hx)
      exact G.mul_mem (G.pow_mem ha _) (G.pow_mem hb _)
  rw [eqn]
  change 4 * {m ∈ (words : Set Mat) | Matrix.trace m = 0}.ncard = 3 * (words : Set Mat).ncard
  have he : {m ∈ (words : Set Mat) | Matrix.trace m = 0} =
      ((words.filter fun m => Matrix.trace m = 0) : Set Mat) := by ext; simp
  rw [he,Set.ncard_coe_finset,Set.ncard_coe_finset]
  decide +kernel
