import OMAStatements.S_arxiv_2509_00227

open OMA.S_arxiv_2509_00227

namespace OMA.X_arxiv_2509_00227

lemma bounds {m n q : ℕ} {G : Matrix (Fin m) (Fin n) ℕ}
    (A : Matrix (Fin m) (Fin q) ℕ) (B : Matrix (Fin q) (Fin n) ℕ)
    (eq : A * B = G) (ha : NoIsolatedVertices A) (hb : NoIsolatedVertices B) :
    let total := ∑ i, ∑ j, G i j
    q ≤ total ∧ (∀ i k, A i k ≤ total) ∧ (∀ k j, B k j ≤ total) := by
  let weight k := ∑ i, ∑ j, A i k * B k j
  have mass : ∑ k, weight k = ∑ i, ∑ j, G i j := by
    subst G
    simp only [weight, Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have term (i) (k) (j) : A i k * B k j ≤ weight k := by
    exact (Finset.single_le_sum (f := fun j => A i k * B k j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, A i k * B k j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have weight_pos (k) : 1 ≤ weight k := by
    obtain ⟨i,hi⟩ := ha.2 k
    obtain ⟨j,hj⟩ := hb.1 k
    exact (Nat.mul_pos hi hj).trans_le (term i k j)
  have within (k) : weight k ≤ ∑ l, weight l :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  dsimp only
  rw [← mass]
  refine ⟨?_, ?_, ?_⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => weight_pos k)
  · intro i k
    obtain ⟨j,hj⟩ := hb.1 k
    exact (Nat.le_mul_of_pos_right _ hj).trans ((term i k j).trans (within k))
  · intro k j
    obtain ⟨i,hi⟩ := ha.2 k
    exact (Nat.le_mul_of_pos_left _ hi).trans ((term i k j).trans (within k))

end OMA.X_arxiv_2509_00227

open OMA.X_arxiv_2509_00227 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_00227.main := by
  intro m n G
  let total := ∑ i, ∑ j, G i j
  let F := Fin (total+1)
  let forget (d : Σ q : F, (Fin m → Fin q.val → F) × (Fin q.val → Fin n → F)) :
      Σ q : ℕ, Matrix (Fin m) (Fin q) ℕ × Matrix (Fin q) (Fin n) ℕ :=
    ⟨d.1.val, fun i k => (d.2.1 i k).val, fun k j => (d.2.2 k j).val⟩
  apply (Set.finite_range forget).subset
  rintro ⟨q,A,B⟩ ⟨eq,ha,hb⟩
  obtain ⟨hq,hA,hB⟩ := bounds A B eq ha hb
  refine ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, (fun i k => ⟨A i k, Nat.lt_succ_of_le (hA i k)⟩),
    (fun k j => ⟨B k j, Nat.lt_succ_of_le (hB k j)⟩)⟩, rfl⟩
