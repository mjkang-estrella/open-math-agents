import OMAStatements.S_arxiv_2312_02100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_02100.main := by
  intro R _ p _ _ t D B htD htB hDB hD
  have hc : Commute (t * D) B := (htB.mul_left hDB)
  have h1 : (t * D + B) ^ p = t ^ p * D + B ^ p := by
    rw [add_pow_char_of_commute (p := p) hc, (htD).mul_pow, hD]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have : t ^ (p - 1) * (t * D) = t ^ p * D := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
  rw [mul_add, this]
  abel
