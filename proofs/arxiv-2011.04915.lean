import OMAStatements.S_arxiv_2011_04915
import Mathlib

open scoped BigOperators Polynomial
open OMA.S_arxiv_2011_04915

namespace OMA.X_arxiv_2011_04915

theorem part_union {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] {K : ℕ}
    (G : Decoration V E K) (H : Decoration W F K) :
    (G.disjointUnion H).partition = G.partition * H.partition := by
  classical
  set A : (V → Fin K) → ℂ[X] := fun a =>
    (∏ v, G.vertex v (a v)) * ∏ e, G.edge e (a (G.ends e).1) (a (G.ends e).2) with hA
  set B : (W → Fin K) → ℂ[X] := fun b =>
    (∏ w, H.vertex w (b w)) * ∏ f, H.edge f (b (H.ends f).1) (b (H.ends f).2) with hB
  calc (G.disjointUnion H).partition = ∑ p : (V → Fin K) × (W → Fin K), A p.1 * B p.2 := by
        unfold Decoration.partition
        have key := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W (Fin K))
          (fun φ => (∏ v, (G.disjointUnion H).vertex v (φ v)) *
            ∏ e, (G.disjointUnion H).edge e (φ ((G.disjointUnion H).ends e).1)
              (φ ((G.disjointUnion H).ends e).2))
          (fun p => A p.1 * B p.2) (fun φ => by
            simp only [hA, hB, Fintype.prod_sum_type, Decoration.disjointUnion, Sum.elim_inl,
              Sum.elim_inr, Equiv.sumArrowEquivProdArrow_apply_fst,
              Equiv.sumArrowEquivProdArrow_apply_snd, Function.comp_apply]
            ring)
        convert key using 2
        ext; simp
    _ = ∑ a, ∑ b, A a * B b := Fintype.sum_prod_type _
    _ = G.partition * H.partition := by
        unfold Decoration.partition
        exact (Finset.sum_mul_sum _ _ _ _).symm

end OMA.X_arxiv_2011_04915

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main := by
  intro V W E F _ _ _ _ K _ G H _ _ hG hH k
  have hG0 : G.partition ≠ 0 := fun h => hG (by rw [h, Polynomial.coeff_zero])
  have hH0 : H.partition ≠ 0 := fun h => hH (by rw [h, Polynomial.coeff_zero])
  unfold inverseRootSum
  rw [OMA.X_arxiv_2011_04915.part_union, Polynomial.roots_mul (mul_ne_zero hG0 hH0),
    Multiset.map_add, Multiset.sum_add]
