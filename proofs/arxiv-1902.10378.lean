import OMAStatements.S_arxiv_1902_10378
import Mathlib

open OMA.S_arxiv_1902_10378

namespace OMA.X_arxiv_1902_10378

theorem count_eq {k : ℕ} {Arc Endpoint : Type*} [Fintype Endpoint]
    (T : EndpointData k Arc Endpoint) (s : Bool) :
    colorCount T s = (Finset.univ.filter fun e => (T.ends.symm e).2 = s).card := by
  classical
  unfold colorCount
  rw [Finset.card_eq_sum_card_fiberwise (f := T.boundary) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.filter_filter]

end OMA.X_arxiv_1902_10378

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10378.main := by
  intro k Arc Endpoint _ T
  classical
  rw [OMA.X_arxiv_1902_10378.count_eq, OMA.X_arxiv_1902_10378.count_eq]
  let σ : Endpoint ≃ Endpoint :=
    T.ends.symm.trans ((Equiv.prodCongr (Equiv.refl Arc) (Equiv.mk not not
      (fun b => by simp) (fun b => by simp))).trans T.ends)
  have hσ : ∀ e, (T.ends.symm (σ e)).2 = !(T.ends.symm e).2 := by
    intro e; simp [σ]
  refine Finset.card_equiv σ fun e => ?_
  simp [hσ]
