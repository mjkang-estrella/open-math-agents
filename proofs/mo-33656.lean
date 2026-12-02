import OMAStatements.S_mo_33656
import Mathlib

open Function Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33656.main) := by
  classical
  rintro ⟨I,order,_,_,G,pt,tr,_,_,_,hgen⟩
  letI : Preorder I := order
  let H := Σ i : I, G i
  let Ω := ℕ → H → Bool
  let J := Finset (H → Ω)
  let avoid (j : J) := {v : Ω // ∀ g ∈ j, ∀ h : H, g h ≠ v}
  have havoid (j : J) : Nonempty (avoid j) := by
    by_cases hj : j.Nonempty
    · letI : Nonempty (↑j) := ⟨⟨hj.choose,hj.choose_spec⟩⟩
      obtain ⟨e,he⟩ := exists_surjective_nat (↑j)
      let v : Ω := fun n h => !((e n).val h n h)
      refine ⟨⟨v, ?_⟩⟩
      intro g hg h hgv
      obtain ⟨n,hn⟩ := he ⟨g,hg⟩
      have hn' : (e n).val = g := congrArg Subtype.val hn
      have hh : g h n h = !((e n).val h n h) := congrFun (congrFun hgv n) h
      rw [hn'] at hh
      cases heq : g h n h <;> simp [heq] at hh
    · rw [Finset.not_nonempty_iff_eq_empty] at hj
      subst j
      exact ⟨⟨fun _ _ => false, fun _ hg => (Finset.notMem_empty _ hg).elim⟩⟩
  let X (j : J) := Option (avoid j)
  let base (j : J) : X j := none
  let castTail {j k : J} (h : j ≤ k) (v : avoid k) : avoid j :=
    ⟨v.val, fun g hg x => v.property g (h hg) x⟩
  let trX {j k : J} (h : j ≤ k) : X k → X j := Option.map (castTail h)
  have hdir (j k : J) : ∃ l : J, j ≤ l ∧ k ≤ l :=
    ⟨j ∪ k, subset_union_left, subset_union_right⟩
  have h0 (j : J) (x : X j) : trX (le_refl j) x = x := by cases x <;> rfl
  have hcomp {j k l : J} (h : j ≤ k) (q : k ≤ l) (x : X l) :
      trX h (trX q x) = trX (le_trans h q) x := by cases x <;> rfl
  have hnonzero : ∃ j : J, ∀ k (h : j ≤ k), ∃ x : X k, trX h x ≠ base j := by
    refine ⟨∅, fun k h => ⟨some (Classical.choice (havoid k)), ?_⟩⟩
    simp [trX, base]
  obtain ⟨idx,f,_,hcompat,j,hj⟩ :=
    hgen J inferInstance ⟨∅⟩ hdir X base @trX h0 @hcomp (fun _ => rfl) hnonzero
  let code (x : G (idx j)) : Ω := ((f j x).map Subtype.val).getD (fun _ _ => false)
  let embed (x : G (idx j)) : H := ⟨idx j,x⟩
  let g := Function.extend embed code (fun _ _ _ => false)
  have hg (x : G (idx j)) : g (embed x) = code x :=
    (show Function.Injective embed from sigma_mk_injective).extend_apply _ _ x
  let k : J := insert g j
  have hjk : j ≤ k := subset_insert _ _
  obtain ⟨i,hi,hk,hcompat'⟩ := hcompat hjk
  obtain ⟨x,hx⟩ := hj i hi
  have he := hcompat' x
  cases hval : f k (tr hk x) with
  | none =>
    rw [hval] at he
    exact hx he.symm
  | some v =>
    rw [hval] at he
    have hf : f j (tr hi x) = some (castTail hjk v) := he.symm
    have hv : g (embed (tr hi x)) = v.val := by
      rw [hg]
      unfold code
      rw [hf]
      rfl
    exact v.property g (mem_insert_self ..) _ hv
