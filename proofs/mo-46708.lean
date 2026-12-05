import OMAStatements.S_mo_46708
import Mathlib

open OMA.S_mo_46708

namespace OMA.X_mo_46708

def e4 (a b : Fin 4) (h : a < b) : Edge 4 := ⟨(a, b), h⟩

theorem edges_C4 : edges (SimpleGraph.cycleGraph 4) =
    {e4 0 1 (by decide), e4 1 2 (by decide), e4 2 3 (by decide), e4 0 3 (by decide)} := by
  classical
  ext ⟨⟨a, b⟩, h⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, e4, SimpleGraph.cycleGraph_adj]
  revert h
  revert a b
  decide

theorem prod_C4 {q : ℕ} (W : Fin q → Fin q → ℝ) (l : Fin 4 → Fin q) :
    ∏ e ∈ edges (SimpleGraph.cycleGraph 4), W (l e.val.1) (l e.val.2) =
      W (l 0) (l 1) * W (l 1) (l 2) * W (l 2) (l 3) * W (l 0) (l 3) := by
  rw [edges_C4, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [e4]; ring

theorem sum_fun_succ {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (F : (Fin (n + 1) → α) → ℝ) :
    ∑ l, F l = ∑ a, ∑ l : Fin n → α, F (Fin.cons a l) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum4 {q : ℕ} (F : Fin q → Fin q → Fin q → Fin q → ℝ) :
    ∑ l : Fin 4 → Fin q, F (l 0) (l 1) (l 2) (l 3) = ∑ a, ∑ b, ∑ c, ∑ d, F a b c d := by
  simp only [sum_fun_succ, Fintype.sum_unique]
  rfl

theorem spin_C4 {q : ℕ} (W : Fin q → Fin q → ℝ) (hW : ∀ i j, W i j = W j i) :
    spinValue W (SimpleGraph.cycleGraph 4) =
      ∑ a : Fin q, ∑ c : Fin q, (∑ b : Fin q, W a b * W b c) ^ 2 := by
  unfold spinValue
  simp_rw [prod_C4]
  rw [sum4 (fun a b c d => W a b * W b c * W c d * W a d)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun d _ => ?_))
  rw [hW c d, hW a d]; ring

theorem le_C4 {q : ℕ} (W : Fin q → Fin q → ℝ) (hW : ∀ i j, W i j = W j i) (i j : Fin q) :
    W i j ^ 4 ≤ spinValue W (SimpleGraph.cycleGraph 4) := by
  rw [spin_C4 W hW]
  have h1 : W i j ^ 2 ≤ ∑ b, W i b * W b i := by
    have : ∀ b, 0 ≤ W i b * W b i := fun b => by rw [hW b i]; exact mul_self_nonneg _
    calc W i j ^ 2 = W i j * W j i := by rw [hW j i]; ring
      _ ≤ ∑ b, W i b * W b i :=
        Finset.single_le_sum (f := fun b => W i b * W b i) (fun b _ => this b) (Finset.mem_univ j)
  have h2 : (∑ b, W i b * W b i) ^ 2 ≤ ∑ c, (∑ b, W i b * W b c) ^ 2 :=
    Finset.single_le_sum (f := fun c => (∑ b, W i b * W b c) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h3 : ∑ c, (∑ b, W i b * W b c) ^ 2 ≤ ∑ a, ∑ c, (∑ b, W a b * W b c) ^ 2 :=
    Finset.single_le_sum (f := fun a => ∑ c, (∑ b, W a b * W b c) ^ 2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
  have h0 : 0 ≤ W i j ^ 2 := sq_nonneg _
  calc W i j ^ 4 = (W i j ^ 2) ^ 2 := by ring
    _ ≤ (∑ b, W i b * W b i) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2.trans h3

theorem nonneg_C4 {q : ℕ} (W : Fin q → Fin q → ℝ) (hW : ∀ i j, W i j = W j i) :
    0 ≤ spinValue W (SimpleGraph.cycleGraph 4) := by
  rw [spin_C4 W hW]; exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem abs_le_C4 {q : ℕ} (W : Fin q → Fin q → ℝ) (hW : ∀ i j, W i j = W j i) (i j : Fin q) :
    |W i j| ≤ Real.sqrt (Real.sqrt (spinValue W (SimpleGraph.cycleGraph 4))) := by
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, ← pow_mul]
  exact le_C4 W hW i j

theorem walk_const {n : ℕ} {q : ℕ} (A : Finset (Edge n)) (l : Fin n → Fin q)
    (hl : ∀ e ∈ A, l e.val.1 = l e.val.2) {u w : Fin n} (p : (spanningGraph A).Walk u w) :
    l u = l w := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    rw [← ih]
    rename_i a b _
    simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at h
    obtain ⟨⟨e, he, hs⟩, _⟩ := h
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hl e he
    · rw [h1, h2]; exact (hl e he).symm

noncomputable def ccEquiv {n q : ℕ} (A : Finset (Edge n)) :
    ((spanningGraph A).ConnectedComponent → Fin q) ≃
      {l : Fin n → Fin q // ∀ e ∈ A, l e.val.1 = l e.val.2} where
  toFun φ := ⟨φ ∘ (spanningGraph A).connectedComponentMk, by
    intro e he
    simp only [Function.comp]
    congr 1
    apply SimpleGraph.ConnectedComponent.eq.mpr
    apply SimpleGraph.Adj.reachable
    simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    exact ⟨⟨e, he, rfl⟩, e.2.ne⟩⟩
  invFun l := SimpleGraph.ConnectedComponent.lift l.1 (fun _ _ p _ => walk_const A l.1 l.2 p)
  left_inv φ := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind
    rfl
  right_inv l := by
    apply Subtype.ext
    funext v
    rfl

theorem card_const {n q : ℕ} (A : Finset (Edge n)) :
    ((Finset.univ.filter fun l : Fin n → Fin q => ∀ e ∈ A, l e.val.1 = l e.val.2).card : ℝ) =
      (q : ℝ) ^ Nat.card (spanningGraph A).ConnectedComponent := by
  classical
  have h1 : (Finset.univ.filter fun l : Fin n → Fin q => ∀ e ∈ A, l e.val.1 = l e.val.2).card =
      Nat.card {l : Fin n → Fin q // ∀ e ∈ A, l e.val.1 = l e.val.2} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 := Nat.card_congr (ccEquiv (q := q) A)
  rw [h1, ← h2]
  have : Finite (spanningGraph A).ConnectedComponent := inferInstance
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin q), Fintype.card_fin]
  push_cast
  ring

theorem part2 (n q : ℕ) (v : ℝ) (G : SimpleGraph (Fin n)) :
    randomCluster (q : ℝ) v n G =
      spinValue (fun i j : Fin q => 1 + (if i = j then v else 0)) G := by
  classical
  unfold randomCluster spinValue
  have step1 : ∀ l : Fin n → Fin q,
      ∏ e ∈ edges G, (1 + (if l e.val.1 = l e.val.2 then v else 0)) =
        ∑ A ∈ (edges G).powerset,
          if (∀ e ∈ A, l e.val.1 = l e.val.2) then v ^ A.card else 0 := by
    intro l
    have := Finset.prod_add (fun e : Edge n => if l e.val.1 = l e.val.2 then v else 0)
      (fun _ => (1 : ℝ)) (edges G)
    simp only [Finset.prod_const_one, mul_one] at this
    rw [show (∏ e ∈ edges G, (1 + (if l e.val.1 = l e.val.2 then v else 0))) =
      ∏ e ∈ edges G, ((if l e.val.1 = l e.val.2 then v else 0) + 1) from
      Finset.prod_congr rfl (fun _ _ => add_comm _ _), this]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.prod_ite_zero, Finset.prod_const]
    convert rfl
  simp_rw [step1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_const]

theorem edges_bot (n : ℕ) : edges (⊥ : SimpleGraph (Fin n)) = ∅ := by
  classical
  ext e; simp [edges]

theorem spin_bot {q : ℕ} (W : Fin q → Fin q → ℝ) : spinValue W (⊥ : SimpleGraph (Fin 1)) = q := by
  unfold spinValue; rw [edges_bot]; simp

theorem rc_bot (q v : ℝ) : randomCluster q v 1 ⊥ = q := by
  unfold randomCluster; rw [edges_bot]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, mul_one]
  have : Nat.card (spanningGraph (∅ : Finset (Edge 1))).ConnectedComponent = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨(spanningGraph ∅).connectedComponentMk 0⟩⟩
    induction a using SimpleGraph.ConnectedComponent.ind
    induction b using SimpleGraph.ConnectedComponent.ind
    rename_i x y
    rw [Subsingleton.elim x y]
  rw [this, pow_one]

theorem part3 (q v : ℝ) : HasUniformEdgeModel (randomCluster q v) ↔ ∃ m : ℕ, q = (m : ℝ) := by
  constructor
  · rintro ⟨m, W, _, h⟩
    refine ⟨m, ?_⟩
    have := h 1 ⊥
    rw [spin_bot, rc_bot] at this
    exact this.symm
  · rintro ⟨m, rfl⟩
    refine ⟨m, fun i j : Fin m => 1 + (if i = j then v else 0), ?_, fun n G => (part2 n m v G).symm⟩
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]


theorem cont_spin {q n : ℕ} (G : SimpleGraph (Fin n)) :
    Continuous (fun W : Fin q → Fin q → ℝ => spinValue W G) := by
  unfold spinValue
  exact continuous_finsetSum _ (fun l _ => continuous_finsetProd _
    (fun e _ => (continuous_apply _).comp (continuous_apply _)))

open Filter Topology in
theorem part1 (f : GraphParameter) : HasUniformEdgeModel f ↔
    ∃ q : ℕ, f 1 ⊥ = (q : ℝ) ∧ 0 ≤ f 4 (SimpleGraph.cycleGraph 4) ∧
      ∀ N : ℕ, ∃ W : Fin q → Fin q → ℝ,
        (∀ i j, W i j = W j i ∧
          |W i j| ≤ Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))) ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N →
          |spinValue W G - f n G| ≤ 1 / ((N : ℝ) + 1) := by
  constructor
  · rintro ⟨q, W, hW, h⟩
    refine ⟨q, by rw [← h, spin_bot], by rw [← h]; exact nonneg_C4 W hW, fun N => ⟨W, ?_, ?_⟩⟩
    · intro i j
      refine ⟨hW i j, ?_⟩
      rw [← h]; exact abs_le_C4 W hW i j
    · intro n G _
      rw [h, sub_self, abs_zero]; positivity
  · rintro ⟨q, _, _, hN⟩
    choose Wf hWf using hN
    set B := Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hmem : ∀ N, Wf N ∈ Metric.closedBall (0 : Fin q → Fin q → ℝ) B := by
      intro N
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
      intro i
      rw [pi_norm_le_iff_of_nonneg hB]
      intro j
      rw [Real.norm_eq_abs]
      exact ((hWf N).1 i j).2
    obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
    have tij : ∀ i j, Tendsto (fun k => Wf (φ k) i j) atTop (𝓝 (a i j)) := fun i j =>
      ((((continuous_apply j).comp (continuous_apply i) :
        Continuous fun W : Fin q → Fin q → ℝ => W i j)).tendsto a).comp hlim
    refine ⟨q, a, fun i j => ?_, fun n G => ?_⟩
    · have h2 : Tendsto (fun k => Wf (φ k) i j) atTop (𝓝 (a j i)) := by
        have := tij j i
        refine this.congr (fun k => ?_)
        exact ((hWf (φ k)).1 i j).1.symm
      exact tendsto_nhds_unique (tij i j) h2
    · have t1 : Tendsto (fun k => spinValue (Wf (φ k)) G) atTop (𝓝 (spinValue a G)) :=
        ((cont_spin G).tendsto a).comp hlim
      have t2 : Tendsto (fun k => spinValue (Wf (φ k)) G) atTop (𝓝 (f n G)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
        have hz : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφt
        apply squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) _ hz
        filter_upwards [hφt.eventually_ge_atTop n] with k hk
        rw [Real.norm_eq_abs]
        exact (hWf (φ k)).2 n G hk
      exact tendsto_nhds_unique t1 t2

def Ends {n : ℕ} (e : Edge n) (u v : Fin n) : Prop :=
  (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)

theorem ends_self {n : ℕ} (e : Edge n) : Ends e e.val.1 e.val.2 := Or.inl ⟨rfl, rfl⟩

theorem ends_symm {n : ℕ} {e : Edge n} {u v : Fin n} : Ends e u v ↔ Ends e v u := by
  unfold Ends; constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

theorem ends_unique {n : ℕ} {e f : Edge n} {u v : Fin n} (he : Ends e u v) (hf : Ends f u v) :
    e = f := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  obtain ⟨⟨c, d⟩, hcd⟩ := f
  simp only [Ends] at he hf
  apply Subtype.ext
  simp only at hab hcd
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2
  · rfl
  · exact absurd (hab.trans hcd) (lt_irrefl _)
  · exact absurd (hab.trans hcd) (lt_irrefl _)
  · rfl

theorem ends_other {n : ℕ} {e : Edge n} {u v v' : Fin n} (h : Ends e u v) (h' : Ends e u v') :
    v = v' := by
  have hlt := e.2
  unfold Ends at h h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [← h2, ← h4]
  · exfalso; rw [h1, h4] at hlt; exact lt_irrefl _ hlt
  · exfalso; rw [h3, h2] at hlt; exact lt_irrefl _ hlt
  · rw [← h1, ← h3]

theorem match_share {n : ℕ} {A : Finset (Edge n)} (hA : DisjointEdges A) {e f : Edge n}
    (he : e ∈ A) (hf : f ∈ A) {u v w : Fin n} (h1 : Ends e u v) (h2 : Ends f u w) : e = f := by
  by_contra hne
  obtain ⟨a, b, c, d⟩ := hA e he f hf hne
  unfold Ends at h1 h2
  rcases h1 with ⟨x1, _⟩ | ⟨_, x1⟩ <;> rcases h2 with ⟨y1, _⟩ | ⟨_, y1⟩
  · exact a (x1.trans y1.symm)
  · exact b (x1.trans y1.symm)
  · exact c (x1.trans y1.symm)
  · exact d (x1.trans y1.symm)

theorem pt_fun {n : ℕ} {G : SimpleGraph (Fin n)} {l : LocalLabels G} {u a b : Fin n}
    (ha : PointsTo l u a) (hb : PointsTo l u b) : a = b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  rw [hx] at hy
  cases hy; rfl

theorem pt_ne {n : ℕ} {G : SimpleGraph (Fin n)} {l : LocalLabels G} {u a : Fin n}
    (ha : PointsTo l u a) : l u ≠ none := by
  obtain ⟨x, hx, _⟩ := ha
  rw [hx]; simp

noncomputable def lab {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Edge n)) : LocalLabels G :=
  fun u => by
    classical
    exact if h : ∃ v, G.Adj u v ∧ ∃ e ∈ A, Ends e u v then
      some ⟨Classical.choose h, (Classical.choose_spec h).1⟩ else none

theorem edge_adj {n : ℕ} {G : SimpleGraph (Fin n)} {e : Edge n} (he : e ∈ edges G) :
    G.Adj e.val.1 e.val.2 := by
  classical
  unfold edges at he
  simpa using he

theorem pt_lab {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Edge n)} (hA : DisjointEdges A)
    (hAE : A ⊆ edges G) (u v : Fin n) :
    PointsTo (lab G A) u v ↔ ∃ e ∈ A, Ends e u v := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold lab at hx
    split_ifs at hx with h
    · cases hx
      exact (Classical.choose_spec h).2
  · rintro ⟨e, he, hends⟩
    have hadj : G.Adj u v := by
      have := edge_adj (hAE he)
      unfold Ends at hends
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact this
      · rw [← h1, ← h2]; exact this.symm
    have h : ∃ v, G.Adj u v ∧ ∃ e ∈ A, Ends e u v := ⟨v, hadj, e, he, hends⟩
    refine ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩, ?_, ?_⟩
    · unfold lab
      rw [dif_pos h]
    · obtain ⟨e', he', hends'⟩ := (Classical.choose_spec h).2
      have : e' = e := match_share hA he' he hends' hends
      subst this
      exact ends_other hends' hends


def mkE {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  if hl : u < v then ⟨(u, v), hl⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hl) h.symm⟩

theorem ends_mkE {n : ℕ} (u v : Fin n) (h : u ≠ v) : Ends (mkE u v h) u v := by
  unfold mkE; split_ifs <;> simp [Ends]

theorem mkE_mem {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (hadj : G.Adj u v) :
    mkE u v hadj.ne ∈ edges G := by
  classical
  unfold edges mkE; split_ifs <;> simp [hadj, hadj.symm]

def Valid {n : ℕ} {G : SimpleGraph (Fin n)} (l : LocalLabels G) : Prop :=
  ∀ e ∈ edges G, (PointsTo l e.val.1 e.val.2 ↔ PointsTo l e.val.2 e.val.1)

noncomputable def Mset {n : ℕ} {G : SimpleGraph (Fin n)} (l : LocalLabels G) : Finset (Edge n) := by
  classical
  exact (edges G).filter (fun e => PointsTo l e.val.1 e.val.2)

theorem mem_Mset {n : ℕ} {G : SimpleGraph (Fin n)} (l : LocalLabels G) (e : Edge n) :
    e ∈ Mset l ↔ e ∈ edges G ∧ PointsTo l e.val.1 e.val.2 := by
  classical
  unfold Mset; simp

theorem pt_of_ends {n : ℕ} {G : SimpleGraph (Fin n)} {l : LocalLabels G} (hv : Valid l)
    {e : Edge n} (he : e ∈ Mset l) {u v : Fin n} (h : Ends e u v) : PointsTo l u v := by
  rw [mem_Mset] at he
  unfold Ends at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact he.2
  · rw [← h1, ← h2]; exact (hv e he.1).mp he.2

theorem Mset_disj {n : ℕ} {G : SimpleGraph (Fin n)} {l : LocalLabels G} (hv : Valid l) :
    DisjointEdges (Mset l) := by
  intro e he f hf hne
  have e12 := pt_of_ends hv he (ends_self e)
  have e21 := pt_of_ends hv he (ends_symm.mp (ends_self e))
  have f12 := pt_of_ends hv hf (ends_self f)
  have f21 := pt_of_ends hv hf (ends_symm.mp (ends_self f))
  have hel := e.2
  have hfl := f.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at e12
    have := pt_fun e12 f12
    exact hne (Subtype.ext (Prod.ext h this))
  · rw [h] at e12
    have := pt_fun e12 f21
    rw [this] at hel; rw [h] at hel
    exact lt_asymm hel hfl
  · rw [h] at e21
    have := pt_fun e21 f12
    have a1 := e.2
    have a2 := f.2
    rw [← h, ← this] at a2
    exact lt_asymm a1 a2
  · rw [h] at e21
    have := pt_fun e21 f21
    exact hne (Subtype.ext (Prod.ext this h))

theorem lab_valid {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Edge n)} (hA : DisjointEdges A)
    (hAE : A ⊆ edges G) : Valid (lab G A) := by
  intro e _
  rw [pt_lab hA hAE, pt_lab hA hAE]
  constructor <;> rintro ⟨e', he', h⟩ <;> exact ⟨e', he', ends_symm.mp h⟩

theorem lab_Mset {n : ℕ} {G : SimpleGraph (Fin n)} {l : LocalLabels G} (hv : Valid l) :
    lab G (Mset l) = l := by
  have hA := Mset_disj hv
  have hAE : Mset l ⊆ edges G := fun e he => ((mem_Mset l e).mp he).1
  funext u
  cases hl : l u with
  | none =>
    classical
    unfold lab
    rw [dif_neg]
    rintro ⟨v, _, e, he, hends⟩
    exact pt_ne (pt_of_ends hv he hends) hl
  | some x =>
    have hadj : G.Adj u x.val := x.2
    have hux : PointsTo l u x.val := ⟨x, hl, rfl⟩
    have hmem : mkE u x.val hadj.ne ∈ Mset l := by
      rw [mem_Mset]
      refine ⟨mkE_mem hadj, ?_⟩
      have hE := ends_mkE u x.val hadj.ne
      unfold Ends at hE
      rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hux
      · have := (hv _ (mkE_mem hadj)).mpr (by rw [h1, h2]; exact hux)
        exact this
    have := (pt_lab hA hAE u x.val).mpr ⟨_, hmem, ends_mkE u x.val hadj.ne⟩
    obtain ⟨y, hy, hyx⟩ := this
    rw [hy]
    congr 1
    exact Subtype.ext hyx

theorem Mset_lab {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Edge n)} (hA : DisjointEdges A)
    (hAE : A ⊆ edges G) : Mset (lab G A) = A := by
  ext e
  rw [mem_Mset, pt_lab hA hAE]
  constructor
  · rintro ⟨_, e', he', h⟩
    rw [ends_unique (ends_self e) h]; exact he'
  · intro he
    exact ⟨hAE he, e, he, ends_self e⟩

theorem part4 (n : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) :
    matchingSpinValue G w = matchingValue G w := by
  classical
  unfold matchingSpinValue matchingValue
  have ha : ∀ l : LocalLabels G,
      (∏ e ∈ edges G,
        if PointsTo l e.val.1 e.val.2 then
          (if PointsTo l e.val.2 e.val.1 then w e else 0)
        else
          (if PointsTo l e.val.2 e.val.1 then 0 else 1)) =
      if Valid l then ∏ e ∈ Mset l, w e else 0 := by
    intro l
    by_cases hv : Valid l
    · rw [if_pos hv]
      unfold Mset
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl (fun e he => ?_)
      have := hv e he
      by_cases h1 : PointsTo l e.val.1 e.val.2
      · rw [if_pos h1, if_pos (this.mp h1), if_pos h1]
      · rw [if_neg h1, if_neg (fun h => h1 (this.mpr h)), if_neg h1]
    · rw [if_neg hv]
      unfold Valid at hv
      simp only [Classical.not_forall] at hv
      obtain ⟨e, he, hne⟩ := hv
      apply Finset.prod_eq_zero he
      by_cases h1 : PointsTo l e.val.1 e.val.2 <;> by_cases h2 : PointsTo l e.val.2 e.val.1
      · exact absurd (iff_of_true h1 h2) hne
      · rw [if_pos h1, if_neg h2]
      · rw [if_neg h1, if_pos h2]
      · exact absurd (iff_of_false h1 h2) hne
  simp_rw [ha]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun l _ => Mset l) (fun A _ => lab G A) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_filter] at hl
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun e he => ((mem_Mset l e).mp he).1, Mset_disj hl.2⟩
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, lab_valid hA.2 hA.1⟩
  · intro l hl
    rw [Finset.mem_filter] at hl
    exact lab_Mset hl.2
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    exact Mset_lab hA.2 hA.1
  · intro l _
    rfl

end OMA.X_mo_46708

theorem OMA.solution : type_of% @OMA.S_mo_46708.main :=
  ⟨OMA.X_mo_46708.part1, OMA.X_mo_46708.part2, OMA.X_mo_46708.part3, OMA.X_mo_46708.part4⟩
