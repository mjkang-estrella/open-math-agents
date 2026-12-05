import OMAStatements.S_mo_441710

open OMA.S_mo_441710

namespace OMA.X_mo_441710

abbrev Pref := ℕ × (ℕ → ℕ)

end OMA.X_mo_441710

open OMA.X_mo_441710 in
theorem OMA.solution : type_of% @OMA.S_mo_441710.main := by
  classical
  intro C hc
  have extend (k : ℕ) (p : Pref) (z : ℕ) : ∃ q : Pref,
      p.1 < q.1 ∧ (∀ i < p.1, q.2 i = p.2 i) ∧ q.2 p.1 = z ∧
      ∀ f : ℕ → ℕ, (∀ i < q.1, f i = q.2 i) → f ∈ C k := by
    let r : Fin (p.1+1) → ℕ := fun i => if i.val = p.1 then z else p.2 i
    obtain ⟨m,hm,s,hs,hC⟩ := hc k (p.1+1) r
    let q : Pref := (m, fun i => if hi : i < m then s ⟨i,hi⟩ else 0)
    refine ⟨q,hm,?_,?_,?_⟩
    · intro i hi
      have ht := hs ⟨i,by omega⟩
      simpa [q, r, show i < m by omega, hi.ne] using ht
    · have ht := hs ⟨p.1,by omega⟩
      simpa [q, r, show p.1 < m by omega] using ht
    · intro f hf
      exact hC f fun i => by simpa [q,i.isLt] using hf i i.isLt
  choose step hs using extend
  let seq (g : ℕ → ℕ) : ℕ → Pref := Nat.rec (0,fun _ => 0) (fun k p => step k p (g k))
  have len (g : ℕ → ℕ) (k : ℕ) : (seq g k).1 < (seq g (k+1)).1 := (hs k _ _).1
  have bound (g : ℕ → ℕ) (k : ℕ) : k ≤ (seq g k).1 := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (len g k))
  have mono (g : ℕ → ℕ) : Monotone (fun k => (seq g k).1) :=
    monotone_nat_of_le_succ (fun k => (len g k).le)
  have agree (g : ℕ → ℕ) {k l : ℕ} (hkl : k≤l) (i : ℕ) (hi : i < (seq g k).1) :
      (seq g l).2 i = (seq g k).2 i := by
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((hs n (seq g n) (g n)).2.1 i (lt_of_lt_of_le hi (mono g hn))).trans ih
  let F (g : ℕ → ℕ) (i : ℕ) := (seq g (i+1)).2 i
  have stablePrefix (g : ℕ → ℕ) (k i : ℕ) (hi : i < (seq g k).1) : F g i = (seq g k).2 i := by
    rcases le_total k (i+1) with hk | hk
    · exact agree g hk i hi
    · exact (agree g hk i (lt_of_lt_of_le (Nat.lt_succ_self i) (bound g _))).symm
  have meets (g : ℕ → ℕ) (k : ℕ) : F g ∈ C k :=
    (hs k (seq g k) (g k)).2.2.2 (F g) (stablePrefix g (k+1))
  refine ⟨⟨F (fun _ => 0), Set.mem_iInter.mpr (meets _)⟩, le_antisymm ?_ ?_⟩
  · exact Cardinal.mk_le_of_injective Subtype.val_injective
  · let E (g : ℕ → ℕ) : {f : ℕ → ℕ // ∀ i, f ∈ C i} := ⟨F g, meets g⟩
    apply Cardinal.mk_le_of_injective (f := E)
    intro g h hE
    have he : F g = F h := congrArg Subtype.val hE
    have digit (u : ℕ → ℕ) (k : ℕ) : F u (seq u k).1 = u k :=
      (stablePrefix u (k+1) _ (len u k)).trans (hs k (seq u k) (u k)).2.2.1
    have nextEq (k : ℕ) (hk : seq g k = seq h k) : g k = h k := by
      rw [← digit g k,he,hk,digit]
    have eqSeq (k : ℕ) : seq g k = seq h k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change step k (seq g k) (g k) = step k (seq h k) (h k)
        rw [nextEq k ih, ih]
    exact funext (fun k => nextEq k (eqSeq k))
