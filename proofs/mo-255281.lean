import OMAStatements.S_mo_255281
import Mathlib

open Finset
open scoped Matrix

namespace OMA.X_mo_255281

private theorem row {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : Sym2 V → ℝ) (ha : ∀ e ∉ G.edgeSet, a e = 0) (i : V) :
    (G.incMatrix ℝ *ᵥ a) i = ∑ j, a s(i,j) := by
  classical
  have hL : (G.incMatrix ℝ *ᵥ a) i = ∑ e : G.incidenceSet i, a e := by
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.incMatrix_apply',ite_mul,one_mul,zero_mul]
    rw [← sum_filter]
    exact sum_subtype _ (fun e => by simp) _
  have hR : (∑ j : G.neighborSet i, a s(i,(j : V))) = ∑ j, a s(i,j) := by
    calc
      _ = ∑ j ∈ univ.filter (fun j => j ∈ G.neighborSet i), a s(i,j) :=
        (sum_subtype _ (fun j => by simp) (fun j => a s(i,j))).symm
      _ = _ := ?_
    apply sum_subset (filter_subset _ _)
    intro j _ hj
    apply ha
    simpa using hj
  rw [hL,← hR]
  exact (Fintype.sum_equiv (G.incidenceSetEquivNeighborSet i).symm
    (fun j => a s(i,(j : V))) (fun e => a e) (fun _ => rfl)).symm

end OMA.X_mo_255281

open OMA.X_mo_255281 in
theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  intro V _ _ G _
  refine ⟨⟨fun a => ⟨fun i j => a.1 s(i,j),?_,?_,?_,?_⟩,
    fun b => ⟨Sym2.lift ⟨b.1,b.2.1⟩,?_,?_⟩,?_,?_⟩,?_⟩
  · intro i j
    exact congrArg a.1 Sym2.eq_swap
  · intro i j h
    exact a.2.1 _ (by simpa using h)
  · intro i
    rw [← row G _ a.2.1,a.2.2]
    rfl
  · intro j
    have h : (∑ i, a.1 s(i,j)) = ∑ i, a.1 s(j,i) :=
      sum_congr rfl fun i _ => congrArg a.1 Sym2.eq_swap
    rw [h,← row G _ a.2.1,a.2.2]
    rfl
  · intro e
    induction e using Sym2.inductionOn with
    | _ i j => exact fun h => b.2.2.1 i j (by simpa using h)
  · funext i
    have hb : ∀ e ∉ G.edgeSet, Sym2.lift ⟨b.1,b.2.1⟩ e = 0 := by
      intro e
      induction e using Sym2.inductionOn with
      | _ u v => exact fun h => b.2.2.1 u v (by simpa using h)
    rw [row G _ hb]
    exact b.2.2.2.1 i
  · intro a
    apply Subtype.ext
    funext e
    induction e using Sym2.inductionOn with
    | _ i j => rfl
  · intro b
    rfl
  · intros
    rfl
