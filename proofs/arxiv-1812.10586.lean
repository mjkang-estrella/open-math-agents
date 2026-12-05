import OMAStatements.S_arxiv_1812_10586

open OMA.S_arxiv_1812_10586

namespace OMA.X_arxiv_1812_10586

private lemma finish_regular {m n : ℕ} {f : Singular m n} {g g' : Regular n m}
    (h : IsDual f g) (h' : IsDual f g') : g = g' := by
  apply Subtype.ext
  apply OrderHom.ext
  funext j
  apply Fin.ext
  have he (i : Fin m) : i.val < (g.val j).val ↔ i.val < (g'.val j).val :=
    (h i j).symm.trans (h' i j)
  apply le_antisymm
  · by_contra! hlt
    let i : Fin m := ⟨(g'.val j).val, by have := (g.val j).isLt; omega⟩
    exact Nat.lt_irrefl _ ((he i).mp hlt)
  · by_contra! hlt
    let i : Fin m := ⟨(g.val j).val, by have := (g'.val j).isLt; omega⟩
    exact Nat.lt_irrefl _ ((he i).mpr hlt)

private lemma finish_singular {m n : ℕ} {g : Regular n m} {f f' : Singular m n}
    (h : IsDual f g) (h' : IsDual f' g) : f = f' := by
  apply OrderHom.ext
  funext i
  apply Fin.ext
  have he (j : Fin (n + 1)) : (f i).val < j.val ↔ (f' i).val < j.val :=
    (h i j).trans (h' i j).symm
  apply le_antisymm
  · by_contra! hlt
    let j : Fin (n + 1) := (f i).castSucc
    exact Nat.lt_irrefl _ ((he j).mpr hlt)
  · by_contra! hlt
    let j : Fin (n + 1) := (f' i).castSucc
    exact Nat.lt_irrefl _ ((he j).mp hlt)

private lemma from_singular (m n : ℕ) (f : Singular m n) :
    ∃ g : Regular n m, IsDual f g := by
  classical
  let C (j : Fin (n + 1)) := (Finset.univ : Finset (Fin (m + 1))).filter fun b =>
    ∀ i : Fin m, i.val < b.val → (f i).val < j.val
  have admissible {j : Fin (n + 1)} {b : Fin (m + 1)} :
      b ∈ C j ↔ ∀ i : Fin m, i.val < b.val → (f i).val < j.val := by simp [C]
  have nonempty (j : Fin (n + 1)) : (C j).Nonempty :=
    ⟨0, admissible.mpr (fun i hi => (Nat.not_lt_zero _ hi).elim)⟩
  have maximal (j : Fin (n + 1)) :
      ∃ b ∈ C j, b.val = (C j).sup Fin.val :=
    Finset.sup_mem_of_nonempty (f := Fin.val) (nonempty j)
  have bounded (j : Fin (n + 1)) : (C j).sup Fin.val < m + 1 := by
    obtain ⟨b, _, hb⟩ := maximal j
    rw [← hb]
    exact b.isLt
  let g₀ : Fin (n + 1) →o Fin (m + 1) :=
    { toFun := fun j => ⟨(C j).sup Fin.val, bounded j⟩
      monotone' := by
        intro j j' h
        change (C j).sup Fin.val ≤ (C j').sup Fin.val
        apply Finset.sup_mono
        intro b hb
        exact admissible.mpr fun i hi => ((admissible.mp hb) i hi).trans_le h }
  have hg₀ : g₀ 0 = 0 := by
    apply Fin.ext
    change (C 0).sup Fin.val = 0
    obtain ⟨b, hb, he⟩ := maximal 0
    rw [← he]
    by_contra hn
    let i : Fin m := ⟨0, by have := b.isLt; omega⟩
    exact Nat.not_lt_zero _ ((admissible.mp hb) i (by change 0 < b.val; omega))
  have hg₁ : g₀ (Fin.last n) = Fin.last m := by
    apply Fin.ext
    change (C (Fin.last n)).sup Fin.val = m
    refine (Nat.le_of_lt_succ (bounded _)).antisymm ?_
    exact Finset.le_sup (f := Fin.val) (admissible.mpr (fun i _ => (f i).isLt) :
      Fin.last m ∈ C (Fin.last n))
  refine ⟨⟨g₀, hg₀, hg₁⟩, fun i j => ?_⟩
  change (f i).val < j.val ↔ i.val < (C j).sup Fin.val
  constructor
  · intro hij
    let b : Fin (m + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
    have hb : b ∈ C j := admissible.mpr fun k hk => by
      have hki : k ≤ i := by change k.val ≤ i.val; change k.val < i.val + 1 at hk; omega
      have hm : (f k).val ≤ (f i).val := f.monotone hki
      exact hm.trans_lt hij
    exact (show i.val < b.val by exact Nat.lt_succ_self _).trans_le (Finset.le_sup (f := Fin.val) hb)
  · intro hij
    obtain ⟨b, hb, he⟩ := maximal j
    rw [← he] at hij
    exact (admissible.mp hb) i hij

private lemma from_regular (m n : ℕ) (g : Regular n m) :
    ∃ f : Singular m n, IsDual f g := by
  classical
  let C (i : Fin m) := (Finset.univ : Finset (Fin (n + 1))).filter fun j =>
    (g.val j).val ≤ i.val
  have admissible {i : Fin m} {j : Fin (n + 1)} : j ∈ C i ↔ (g.val j).val ≤ i.val :=
    by simp [C]
  have hnonempty (i : Fin m) : (C i).Nonempty := by
    refine ⟨0, admissible.mpr ?_⟩
    rw [g.property.1]
    exact Nat.zero_le _
  have maximal (i : Fin m) : ∃ j ∈ C i, j.val = (C i).sup Fin.val :=
    Finset.sup_mem_of_nonempty (f := Fin.val) (hnonempty i)
  have bounded (i : Fin m) : (C i).sup Fin.val < n := by
    obtain ⟨j, hj, he⟩ := maximal i
    rw [← he]
    by_contra! hh
    have heq : j = Fin.last n := by
      apply Fin.ext
      change j.val = n
      have := j.isLt
      omega
    have hi := admissible.mp hj
    rw [heq, g.property.2] at hi
    exact Nat.not_le_of_lt i.isLt hi
  let f : Singular m n :=
    { toFun := fun i => ⟨(C i).sup Fin.val, bounded i⟩
      monotone' := by
        intro i i' h
        change (C i).sup Fin.val ≤ (C i').sup Fin.val
        exact Finset.sup_mono (fun j hj => admissible.mpr ((admissible.mp hj).trans h)) }
  refine ⟨f, fun i j => ?_⟩
  change (C i).sup Fin.val < j.val ↔ i.val < (g.val j).val
  constructor
  · intro hij
    by_contra! h
    exact (not_le_of_gt hij) (Finset.le_sup (f := Fin.val) (admissible.mpr h))
  · intro hij
    obtain ⟨j', hj', he⟩ := maximal i
    rw [← he]
    by_contra! h
    have hm : (g.val j).val ≤ (g.val j').val := g.val.monotone h
    exact (not_le_of_gt hij) (hm.trans (admissible.mp hj'))

end OMA.X_arxiv_1812_10586

open OMA.X_arxiv_1812_10586

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10586.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n f
    obtain ⟨g, hg⟩ := from_singular m n f
    exact ⟨g, hg, fun _ h => finish_regular h hg⟩
  · intro m n g
    obtain ⟨f, hf⟩ := from_regular m n g
    exact ⟨f, hf, fun _ h => finish_singular h hf⟩
  · intro m i j
    rfl
  · intro m n k f g f' g' h h' i j
    exact (h' (f i) j).trans (h i (g'.val j))
