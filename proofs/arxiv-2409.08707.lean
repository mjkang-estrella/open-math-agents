import OMAStatements.S_arxiv_2409_08707
import Mathlib

open Finset
open OMA.S_arxiv_2409_08707

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_08707.main := by
  classical
  intro X _ m hm
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h01 : i₀ < i₁ := by change 0 < 1; decide
  have hP : (pairs m).Nonempty := ⟨(i₀,i₁), by simp [pairs, h01]⟩
  have hmin (x : Fin m → X) (i j : Fin m) (h : i ≠ j) :
      Dmin hm x ≤ dist (x i) (x j) := by
    rcases lt_or_gt_of_ne h with h | h
    · exact Finset.inf'_le (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
        (show (i,j) ∈ pairs m by simp [pairs, h])
    · rw [dist_comm]
      exact Finset.inf'_le (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
        (show (j,i) ∈ pairs m by simp [pairs, h])
  have hmax (x : Fin m → X) (i j : Fin m) (h : i ≠ j) :
      dist (x i) (x j) ≤ Dmax hm x := by
    rcases lt_or_gt_of_ne h with h | h
    · exact Finset.le_sup' (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
        (show (i,j) ∈ pairs m by simp [pairs, h])
    · rw [dist_comm]
      exact Finset.le_sup' (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
        (show (j,i) ∈ pairs m by simp [pairs, h])
  have hmin_att (x : Fin m → X) : ∃ i j, i ≠ j ∧ Dmin hm x = dist (x i) (x j) := by
    obtain ⟨⟨i,j⟩, hp, he⟩ := Finset.exists_mem_eq_inf' hP
      (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
    exact ⟨i, j, (show i < j by simpa [pairs] using hp).ne, he⟩
  have hmax_att (x : Fin m → X) : ∃ i j, i ≠ j ∧ Dmax hm x = dist (x i) (x j) := by
    obtain ⟨⟨i,j⟩, hp, he⟩ := Finset.exists_mem_eq_sup' hP
      (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
    exact ⟨i, j, (show i < j by simpa [pairs] using hp).ne, he⟩
  have hnmin (x : Fin m → X) : 0 ≤ Dmin hm x := by
    obtain ⟨i,j,_,h⟩ := hmin_att x
    rw [h]
    exact dist_nonneg
  have hnmax (x : Fin m → X) : 0 ≤ Dmax hm x :=
    dist_nonneg.trans (hmax x i₀ i₁ h01.ne)
  have sum_pair_le (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) {i j : Fin m} (hij : i ≠ j) :
      f i + f j ≤ ∑ k, f k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hf k)
  refine ⟨⟨hnmin, ?_, ?_, ?_⟩, ⟨hnmax, ?_, ?_, ?_⟩⟩
  · intro σ x
    apply le_antisymm
    · obtain ⟨i,j,hij,h⟩ := hmin_att x
      rw [h]
      simpa using hmin (x ∘ σ) (σ.symm i) (σ.symm j)
        (σ.symm.injective.ne hij)
    · obtain ⟨i,j,hij,h⟩ := hmin_att (x ∘ σ)
      rw [h]
      exact hmin x (σ i) (σ j) (σ.injective.ne hij)
  · intro a
    exact le_antisymm (by simpa using hmin (fun _ => a) i₀ i₁ h01.ne) (hnmin _)
  · intro x z
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
      (fun k => dist (x k) z) ⟨i₀, Finset.mem_univ _⟩
    have hE : ((Finset.univ : Finset (Fin m)).erase i).Nonempty := by
      by_cases h : i₀ = i
      · refine ⟨i₁, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        exact h ▸ h01.ne.symm
      · exact ⟨i₀, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image _ (fun k => dist (x k) z) hE
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hlower (k : Fin m) (b : ℝ) (hb : ∀ a, a ≠ k → b ≤ dist (x a) z) :
        min (Dmin hm x) b ≤ Dmin hm (Function.update x k z) := by
      obtain ⟨a, d, had, he⟩ := hmin_att (Function.update x k z)
      rw [he]
      by_cases ha : a = k
      · subst a
        rw [Function.update_self, Function.update_of_ne had.symm, dist_comm]
        exact (min_le_right _ _).trans (hb d had.symm)
      by_cases hd : d = k
      · subst d
        rw [Function.update_self, Function.update_of_ne ha]
        exact (min_le_right _ _).trans (hb a ha)
      rw [Function.update_of_ne ha, Function.update_of_ne hd]
      exact (min_le_left _ _).trans (hmin x a d had)
    have hli := hlower i (dist (x j) z)
      (fun a ha => hjmin a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩))
    have hlj := hlower j (dist (x i) z) (fun a _ => hi a (Finset.mem_univ _))
    have hab := (hmin x i j hij).trans (dist_triangle_right (x i) (x j) z)
    calc
      Dmin hm x ≤ min (Dmin hm x) (dist (x j) z) + min (Dmin hm x) (dist (x i) z) := by
        rcases le_total (Dmin hm x) (dist (x i) z) with h | h
        · rw [min_eq_left h]
          have := le_min (hnmin x) (dist_nonneg (x := x j) (y := z))
          linarith
        rcases le_total (Dmin hm x) (dist (x j) z) with h' | h'
        · rw [min_eq_left h', min_eq_right h]
          linarith [dist_nonneg (x := x i) (y := z)]
        · rw [min_eq_right h', min_eq_right h]
          linarith
      _ ≤ _ := (add_le_add hli hlj).trans (sum_pair_le (fun k => Dmin hm (Function.update x k z)) (fun _ => hnmin _) hij)
  · intro σ x
    apply le_antisymm
    · obtain ⟨i,j,hij,h⟩ := hmax_att (x ∘ σ)
      rw [h]
      exact hmax x (σ i) (σ j) (σ.injective.ne hij)
    · obtain ⟨i,j,hij,h⟩ := hmax_att x
      rw [h]
      simpa using hmax (x ∘ σ) (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
  · intro a
    obtain ⟨i,j,_,h⟩ := hmax_att (fun _ => a)
    simpa using h
  · intro x z
    obtain ⟨i,j,hij,h⟩ := hmax_att x
    have hi := hmax (Function.update x i z) i j hij
    have hj := hmax (Function.update x j z) i j hij
    rw [Function.update_self, Function.update_of_ne hij.symm] at hi
    rw [Function.update_self, Function.update_of_ne hij] at hj
    rw [h]
    have ht := (dist_triangle (x i) z (x j)).trans (add_le_add hj hi)
    rw [add_comm] at ht
    exact ht.trans (sum_pair_le (fun k => Dmax hm (Function.update x k z)) (fun _ => hnmax _) hij)
