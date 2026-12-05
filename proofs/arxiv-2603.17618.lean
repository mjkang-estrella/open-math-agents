import OMAStatements.S_arxiv_2603_17618
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17618.main := by
  classical
  intro Q I hQ product leftDiv rightDiv K _ ρ mapProduct separates
  have hassoc (x y z : Q) : product (product x y) z = product x (product y z) := by
    apply separates
    intro i
    simp only [mapProduct,mul_assoc]
  let a : Q := Classical.choice hQ
  obtain ⟨e,he⟩ := (rightDiv a).surjective a
  change product e a = a at he
  have hunit (x : Q) : product e x = x := by
    obtain ⟨y,rfl⟩ := (leftDiv a).surjective x
    rw [← hassoc,he]
  choose inv hinv using fun x : Q => (rightDiv x).surjective e
  let : Mul Q := ⟨product⟩
  let : One Q := ⟨e⟩
  let : Inv Q := ⟨inv⟩
  exact ⟨hassoc,⟨Group.ofLeftAxioms hassoc hunit hinv,fun _ _ => rfl⟩⟩
