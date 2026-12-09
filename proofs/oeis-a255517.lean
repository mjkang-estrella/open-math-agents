import OMAStatements.S_oeis_a255517
import Mathlib

-- Problem: A255517: Number A(n,k) of rooted identity trees with n nodes and k-colored non-root nodes; square array A(n,k), n>=0, k>=0, read by antidia
-- Statement: statements/oeis-a255517.lean (declaration OMA.S_oeis_a255517.main)
-- Credit: @mjkang-estrella
-- Proof (own argument): orbit count b_n * n! = #rigid presentations; upper bound b_n <= k^n e^(n+1);
-- supermultiplicativity b_(n+m) >= b_n b_m by grafting at a deepest leaf; Fekete's lemma;
-- lower bound via injectively coloured presentations and a cycle-lemma (BFS code) count of rooted
-- labelled forests, (n+1)^(n-1); factorial upper bound from the antitone Stirling sequence.

namespace OMA.S_oeis_a255517

open Filter Topology

/-! ## Part A: basic facts about presentations -/

section PartA

variable {V W X : Type} {k : ℕ}

/-- One step towards the root. -/
def stp (p : V → Option V) (x : Option V) : Option V := x.bind p

@[simp] lemma stp_none (p : V → Option V) : stp p none = none := rfl
@[simp] lemma stp_some (p : V → Option V) (v : V) : stp p (some v) = p v := rfl

lemma iter_stp_none (p : V → Option V) (d : ℕ) : (stp p)^[d] none = none := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply]; exact ih

lemma iter_map {p : V → Option V} {q : W → Option W} (e : V → W)
    (h : ∀ v, q (e v) = (p v).map e) (d : ℕ) (x : Option V) :
    (stp q)^[d] (x.map e) = ((stp p)^[d] x).map e := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    cases x with
    | none => rfl
    | some v => simp [stp, h]

/-- A function that drops by one at each step to the root forces every node to reach the root. -/
lemma reach_of_level {p : V → Option V} (f : Option V → ℕ) (h : ∀ v, f (p v) < f (some v)) :
    ∀ x : Option V, ∃ d, (stp p)^[d] x = none := by
  suffices H : ∀ m, ∀ x, f x < m → ∃ d, (stp p)^[d] x = none from fun x => H _ x (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro x hx; omega
  | succ m ih =>
    intro x hx
    cases x with
    | none => exact ⟨0, rfl⟩
    | some v =>
      obtain ⟨d, hd⟩ := ih (p v) (by have := h v; omega)
      exact ⟨d + 1, by rw [Function.iterate_succ_apply]; exact hd⟩

lemma ColoredRootedTree.ext' {s t : ColoredRootedTree V k} (h1 : s.parent = t.parent)
    (h2 : s.color = t.color) : s = t := by
  cases s; cases t; cases h1; cases h2; rfl

lemma reach_all (t : ColoredRootedTree V k) (x : Option V) :
    ∃ d, (stp t.parent)^[d] x = none := by
  cases x with
  | none => exact ⟨0, rfl⟩
  | some v => exact t.reaches_root v

/-- Relabel the non-root nodes along `e`. -/
def relabel (t : ColoredRootedTree V k) (e : V ≃ W) : ColoredRootedTree W k where
  parent w := (t.parent (e.symm w)).map e
  color w := t.color (e.symm w)
  reaches_root w := by
    obtain ⟨d, hd⟩ := t.reaches_root (e.symm w)
    refine ⟨d, ?_⟩
    have := iter_map (p := t.parent) (q := fun w => (t.parent (e.symm w)).map e) e
      (by intro v; simp) d (some (e.symm w))
    have h2 : (stp t.parent)^[d] (some (e.symm w)) = none := hd
    simp only [Option.map_some, Equiv.apply_symm_apply, h2, Option.map_none] at this
    exact this

lemma isIso_relabel (t : ColoredRootedTree V k) (e : V ≃ W) : IsIso t (relabel t e) e :=
  ⟨fun v => by simp [relabel], fun v => by simp [relabel]⟩

lemma eq_relabel {s : ColoredRootedTree V k} {t : ColoredRootedTree W k} {e : V ≃ W}
    (h : IsIso s t e) : t = relabel s e := by
  apply ColoredRootedTree.ext'
  · funext w; have := h.1 (e.symm w); simpa [relabel] using this
  · funext w; have := h.2 (e.symm w); simpa [relabel] using this

lemma isIso_refl (t : ColoredRootedTree V k) : IsIso t t (Equiv.refl V) :=
  ⟨fun v => by simp, fun v => rfl⟩

lemma isIso_symm {s : ColoredRootedTree V k} {t : ColoredRootedTree W k} {e : V ≃ W}
    (h : IsIso s t e) : IsIso t s e.symm := by
  constructor
  · intro w
    have := h.1 (e.symm w)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, Option.map_map]
    simp
  · intro w
    have := h.2 (e.symm w)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]

lemma isIso_trans {s : ColoredRootedTree V k} {t : ColoredRootedTree W k}
    {u : ColoredRootedTree X k} {e : V ≃ W} {f : W ≃ X}
    (h : IsIso s t e) (h' : IsIso t u f) : IsIso s u (e.trans f) := by
  constructor
  · intro v
    simp only [Equiv.trans_apply, h'.1, h.1, Option.map_map]
    rfl
  · intro v
    simp [h'.2, h.2]

lemma isRigid_of_iso {s : ColoredRootedTree V k} {t : ColoredRootedTree W k} {e : V ≃ W}
    (h : IsIso s t e) (hs : IsRigid s) : IsRigid t := by
  intro σ hσ
  have h1 := hs _ (isIso_trans (isIso_trans h hσ) (isIso_symm h))
  ext w
  have := congrArg (fun f => f (e.symm w)) h1
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.refl_apply] at this
  simpa using congrArg e this

instance instFiniteTree [Finite V] : Finite (ColoredRootedTree V k) :=
  Finite.of_injective (fun t : ColoredRootedTree V k => (t.parent, t.color)) (by
    intro s t h
    simp only [Prod.mk.injEq] at h
    exact ColoredRootedTree.ext' h.1 h.2)

end PartA

/-! ## Part B: classes and the orbit count -/

section PartB

/-- Rigid presentations on `Fin n`. -/
abbrev RT (n k : ℕ) := {t : ColoredRootedTree (Fin n) k // IsRigid t}

/-- Isomorphism of rigid presentations. -/
def rel (n k : ℕ) : RT n k → RT n k → Prop := fun s t => ∃ e, IsIso s.1 t.1 e

/-- The classes. -/
abbrev Q (n k : ℕ) := Quot (rel n k)

/-- `b n k = A (n + 1) k`. -/
noncomputable def b (n k : ℕ) : ℕ := Nat.card (Q n k)

lemma A_succ (n k : ℕ) : A (n + 1) k = b n k := rfl

lemma rel_equiv (n k : ℕ) : Equivalence (rel n k) :=
  ⟨fun s => ⟨_, isIso_refl s.1⟩, fun ⟨_, h⟩ => ⟨_, isIso_symm h⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, isIso_trans h h'⟩⟩

lemma quot_eq_iff {n k : ℕ} {s t : RT n k} :
    Quot.mk (rel n k) s = Quot.mk (rel n k) t ↔ rel n k s t :=
  ⟨fun h => (rel_equiv n k).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

instance instFiniteQ (n k : ℕ) : Finite (Q n k) :=
  Finite.of_surjective (Quot.mk (rel n k)) Quot.mk_surjective

lemma card_fiber (n k : ℕ) (s : RT n k) :
    Nat.card {t : RT n k // Quot.mk (rel n k) t = Quot.mk (rel n k) s} = n.factorial := by
  let f : Equiv.Perm (Fin n) → {t : RT n k // Quot.mk (rel n k) t = Quot.mk (rel n k) s} :=
    fun σ => ⟨⟨relabel s.1 σ, isRigid_of_iso (isIso_relabel _ _) s.2⟩,
      quot_eq_iff.2 ⟨σ.symm, isIso_symm (isIso_relabel _ _)⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro σ τ hστ
      have h1 : relabel s.1 σ = relabel s.1 τ := congrArg (fun x => x.1.1) hστ
      have h2 : IsIso s.1 (relabel s.1 τ) σ := h1 ▸ isIso_relabel s.1 σ
      have h3 := s.2 _ (isIso_trans h2 (isIso_symm (isIso_relabel s.1 τ)))
      refine Equiv.ext fun v => ?_
      have := congrArg (fun g => g v) h3
      simp only [Equiv.trans_apply, Equiv.refl_apply] at this
      have := congrArg τ this
      simpa using this
    · rintro ⟨t, ht⟩
      obtain ⟨e, he⟩ := quot_eq_iff.1 ht
      refine ⟨e.symm, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact (eq_relabel (isIso_symm he)).symm
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma card_RT (n k : ℕ) : Nat.card (RT n k) = b n k * n.factorial := by
  have : Fintype (Q n k) := Fintype.ofFinite _
  calc Nat.card (RT n k)
      = Nat.card (Σ q : Q n k, {t : RT n k // Quot.mk (rel n k) t = q}) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv (Quot.mk (rel n k)))).symm
    _ = ∑ q : Q n k, Nat.card {t : RT n k // Quot.mk (rel n k) t = q} := Nat.card_sigma
    _ = ∑ _q : Q n k, n.factorial := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        induction q using Quot.ind with
        | mk s => exact card_fiber n k s
    _ = b n k * n.factorial := by
        simp [b, Nat.card_eq_fintype_card]

end PartB

/-! ## Part C: upper bound -/

section PartC

lemma card_tree_le (n k : ℕ) :
    Nat.card (ColoredRootedTree (Fin n) k) ≤ (n + 1) ^ n * k ^ n := by
  have hinj : Function.Injective
      (fun t : ColoredRootedTree (Fin n) k => (t.parent, t.color)) := by
    intro s t h
    simp only [Prod.mk.injEq] at h
    exact ColoredRootedTree.ext' h.1 h.2
  calc Nat.card (ColoredRootedTree (Fin n) k)
      ≤ Nat.card ((Fin n → Option (Fin n)) × (Fin n → Fin k)) :=
        Nat.card_le_card_of_injective _ hinj
    _ = (n + 1) ^ n * k ^ n := by
        simp [Nat.card_eq_fintype_card]

lemma b_mul_fact_le (n k : ℕ) : b n k * n.factorial ≤ (n + 1) ^ n * k ^ n := by
  rw [← card_RT]
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (card_tree_le n k)

end PartC

/-! ## Part D: lower bound through rooted labelled forests (cycle lemma + BFS decoding) -/

section PartD

/-- Parent maps on `Fin n` that lead every node to the root (rooted labelled forests). -/
def Acyc (n : ℕ) := {p : Fin n → Option (Fin n) // ∀ v, ∃ d, (stp p)^[d] (some v) = none}

instance instFiniteAcyc (n : ℕ) : Finite (Acyc n) := Subtype.finite

lemma card_acyc_mul_le (n k : ℕ) :
    Nat.card (Acyc n) * k.descFactorial n ≤ b n k * n.factorial := by
  rw [← card_RT]
  let f : Acyc n × (Fin n ↪ Fin k) → RT n k := fun pc =>
    ⟨⟨pc.1.1, pc.2, pc.1.2⟩, by
      intro e he
      exact Equiv.ext fun v => pc.2.injective (he.2 v)⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨p, hp⟩, c⟩ ⟨⟨p', hp'⟩, c'⟩ h
    have h1 : p = p' := congrArg (fun x : RT n k => x.1.parent) h
    have h2 : (c : Fin n → Fin k) = c' := congrArg (fun x : RT n k => x.1.color) h
    exact Prod.ext (Subtype.ext h1) (DFunLike.coe_injective h2)
  calc Nat.card (Acyc n) * k.descFactorial n = Nat.card (Acyc n × (Fin n ↪ Fin k)) := by
        rw [Nat.card_prod]
        congr 1
        rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
        simp
    _ ≤ Nat.card (RT n k) := Nat.card_le_card_of_injective f hf

variable {n : ℕ}

/-- Number of code letters below `x`. -/
def cntB (a : Fin n → Fin (n + 1)) (x : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => (a v : ℕ) < x)).card

/-- A code is valid when the first `j` slots hold at least `j` letters, for every `j ≤ n`. -/
def Valid (a : Fin n → Fin (n + 1)) : Prop := ∀ j ≤ n, j ≤ cntB a j

lemma cntB_top (a : Fin n → Fin (n + 1)) : cntB a (n + 1) = n := by
  unfold cntB
  rw [Finset.filter_true_of_mem (fun v _ => (a v).2)]
  simp

lemma cntB_split (a : Fin n → Fin (n + 1)) {x y : ℕ} (hxy : x ≤ y) :
    cntB a y = cntB a x + (Finset.univ.filter (fun v => x ≤ (a v : ℕ) ∧ (a v : ℕ) < y)).card := by
  unfold cntB
  rw [← Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun v => (a v : ℕ) < y)) (fun v => (a v : ℕ) < x)]
  congr 1
  · congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

lemma sub_val (x s : Fin (n + 1)) :
    ((x - s : Fin (n + 1)) : ℕ) = if (s : ℕ) ≤ x then (x : ℕ) - s else (x : ℕ) + (n + 1) - s := by
  split_ifs with h
  · exact Fin.coe_sub_iff_le.2 (Fin.le_def.2 h)
  · rw [Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 (by omega))]
    omega

/-- The cycle lemma: some cyclic shift of every code is valid. -/
lemma cycle_lemma (a : Fin n → Fin (n + 1)) : ∃ s : Fin (n + 1), Valid (fun v => a v - s) := by
  let g : ℕ → ℤ := fun x => (cntB a x : ℤ) - x
  obtain ⟨x0, hx0, hmin0⟩ := (Finset.range (n + 1)).exists_min_image g ⟨0, by simp⟩
  have hex : ∃ s, s ≤ n ∧ ∀ x ≤ n, g s ≤ g x :=
    ⟨x0, by simp at hx0; omega, fun x hx => hmin0 x (by simp; omega)⟩
  have hs : Nat.find hex ≤ n ∧ ∀ x ≤ n, g (Nat.find hex) ≤ g x := Nat.find_spec hex
  have hfirst : ∀ u < Nat.find hex, g (Nat.find hex) < g u := by
    intro u hu
    have := Nat.find_min hex hu
    push Not at this
    obtain ⟨x, hx, hlt⟩ := this (by omega)
    exact lt_of_le_of_lt (hs.2 x hx) hlt
  set s := Nat.find hex with hsdef
  refine ⟨⟨s, by omega⟩, ?_⟩
  intro j hj
  have hval := fun v => sub_val (n := n) (a v) ⟨s, by omega⟩
  simp only at hval
  by_cases hsj : s + j ≤ n
  · have h1 : (Finset.univ.filter (fun v => s ≤ (a v : ℕ) ∧ (a v : ℕ) < s + j)).card ≤
        cntB (fun v => a v - ⟨s, by omega⟩) j := by
      apply Finset.card_le_card
      intro v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hv
      rw [hval v, if_pos hv.1]
      omega
    have h2 := cntB_split a (Nat.le_add_right s j)
    have h3 := hs.2 (s + j) hsj
    simp only [g] at h3
    push_cast at h3
    omega
  · set u := s + j - (n + 1) with hu
    have hus : u < s := by omega
    have h3 := hfirst u hus
    simp only [g] at h3
    have h1 : (Finset.univ.filter (fun v => s ≤ (a v : ℕ) ∧ (a v : ℕ) < n + 1)).card + cntB a u ≤
        cntB (fun v => a v - ⟨s, by omega⟩) j := by
      unfold cntB
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hv
        rw [hval v]
        rcases hv with hv | hv
        · rw [if_pos hv.1]; omega
        · rw [if_neg (by omega)]; omega
      · rw [Finset.disjoint_filter]
        intro v _ h1 h2
        omega
    have h2 := cntB_split a (show s ≤ n + 1 by omega)
    have h4 := cntB_top a
    push_cast at h3
    omega

section BFS

variable (a : Fin n → Fin (n + 1))

/-- The BFS order: by slot, then by label. -/
def blt (u v : Fin n) : Prop := (a u : ℕ) < a v ∨ ((a u : ℕ) = a v ∧ u < v)

instance instDecBlt : DecidableRel (blt a) := fun u v => by unfold blt; infer_instance

/-- Position of `v` in the BFS order (0-based). -/
def rank (v : Fin n) : ℕ := (Finset.univ.filter (fun u => blt a u v)).card

lemma blt_irrefl (v : Fin n) : ¬ blt a v v := by unfold blt; omega

lemma blt_trans {u v w : Fin n} (h1 : blt a u v) (h2 : blt a v w) : blt a u w := by
  unfold blt at *; omega

lemma blt_total {u v : Fin n} (h : u ≠ v) : blt a u v ∨ blt a v u := by
  unfold blt; omega

lemma rank_lt_rank {u v : Fin n} (h : blt a u v) : rank a u < rank a v := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, by simp [h], by simp [blt_irrefl]⟩
  · intro w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hw
    exact blt_trans a hw h

lemma rank_lt_n (v : Fin n) : rank a v < n := by
  have hsub : (Finset.univ.filter (fun u => blt a u v)) ⊆ Finset.univ.erase v := by
    intro w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rintro hw rfl
    exact blt_irrefl a _ hw
  have h1 : rank a v ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h1
  have := v.2
  omega

lemma rank_inj : Function.Injective (rank a) := by
  intro u v h
  by_contra hne
  rcases blt_total a hne with h1 | h1
  · have := rank_lt_rank a h1; omega
  · have := rank_lt_rank a h1; omega

lemma blt_of_rank_lt {u v : Fin n} (h : rank a u < rank a v) : blt a u v := by
  by_contra hn
  have hne : u ≠ v := by rintro rfl; omega
  rcases blt_total a hne with h1 | h1
  · exact hn h1
  · have := rank_lt_rank a h1; omega

lemma code_le_rank (ha : Valid a) (v : Fin n) : (a v : ℕ) ≤ rank a v := by
  have h1 := ha (a v) (by have := (a v).2; omega)
  have h2 : cntB a (a v) ≤ rank a v := by
    apply Finset.card_le_card
    intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact Or.inl h
  omega

/-- The rank as an element of `Fin n`. -/
def rk (v : Fin n) : Fin n := ⟨rank a v, rank_lt_n a v⟩

lemma rk_bij : Function.Bijective (rk a) :=
  Finite.injective_iff_bijective.mp (fun u v h => rank_inj a (congrArg Fin.val h))

/-- The BFS order as an equivalence. -/
noncomputable def ordE : Fin n ≃ Fin n := Equiv.ofBijective (rk a) (rk_bij a)

lemma rank_ordE_symm (j : Fin n) : rank a ((ordE a).symm j) = j := by
  have := (ordE a).apply_symm_apply j
  exact congrArg Fin.val this

/-- Decoded parent map: slot `0` is the root, slot `i + 1` is the node at BFS position `i`. -/
noncomputable def dec (v : Fin n) : Option (Fin n) :=
  if h : a v = 0 then none else some ((ordE a).symm ((a v).pred h))

/-- Position of a node, the root first. -/
def pos : Option (Fin n) → ℕ
  | none => 0
  | some v => rank a v + 1

lemma pos_dec_eq (v : Fin n) : pos a (dec a v) = a v := by
  unfold dec
  split_ifs with h
  · simp [pos, h]
  · simp only [pos, rank_ordE_symm, Fin.val_pred]
    have : (a v : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

lemma pos_dec_lt (ha : Valid a) (v : Fin n) : pos a (dec a v) < pos a (some v) := by
  rw [pos_dec_eq]
  have := code_le_rank a ha v
  simp only [pos]
  omega

lemma dec_reach (ha : Valid a) (v : Fin n) : ∃ d, (stp (dec a))^[d] (some v) = none :=
  reach_of_level (pos a) (pos_dec_lt a ha) (some v)

end BFS

lemma code_eq (a c : Fin n → Fin (n + 1)) (j : ℕ) (hp : dec a = dec c)
    (hH : ∀ u, rank a u < j → rank c u = rank a u) (w : Fin n) (hw : (a w : ℕ) ≤ j) :
    (a w : ℕ) = c w := by
  have e1 := pos_dec_eq a w
  have e2 := pos_dec_eq c w
  rw [← hp] at e2
  cases hd : dec a w with
  | none => simp only [hd, pos] at e1 e2; omega
  | some u =>
    simp only [hd, pos] at e1 e2
    have := hH u (by omega)
    omega

lemma rank_step (a c : Fin n → Fin (n + 1)) (ha : Valid a) (hc : Valid c) (hp : dec a = dec c)
    (j : ℕ) (H : ∀ v, (rank a v < j → rank c v = rank a v) ∧ (rank c v < j → rank a v = rank c v))
    (w : Fin n) (hw : rank a w = j) : rank c w = j := by
  have hj : j < n := hw ▸ rank_lt_n a w
  obtain ⟨w', hw'⟩ : ∃ w', rank c w' = j := ⟨(ordE c).symm ⟨j, hj⟩, rank_ordE_symm c _⟩
  have e1 : (a w : ℕ) = c w :=
    code_eq a c j hp (fun u hu => (H u).1 hu) w (by have := code_le_rank a ha w; omega)
  have e2 : (c w' : ℕ) = a w' :=
    code_eq c a j hp.symm (fun u hu => (H u).2 hu) w' (by have := code_le_rank c hc w'; omega)
  have g1 : j ≤ rank c w := by
    by_contra hlt
    push Not at hlt
    have := (H w).2 hlt
    omega
  have g2 : j ≤ rank a w' := by
    by_contra hlt
    push Not at hlt
    have := (H w').1 hlt
    omega
  by_contra hne
  have hww' : w ≠ w' := by rintro rfl; omega
  have l1 : blt a w w' := blt_of_rank_lt a (by have := (rank_inj a).ne hww'; omega)
  have l2 : blt c w' w := blt_of_rank_lt c (by omega)
  unfold blt at l1 l2
  omega

lemma dec_inj (a c : Fin n → Fin (n + 1)) (ha : Valid a) (hc : Valid c) (hp : dec a = dec c) :
    a = c := by
  have H : ∀ j, ∀ v, (rank a v < j → rank c v = rank a v) ∧ (rank c v < j → rank a v = rank c v) := by
    intro j
    induction j with
    | zero => intro v; simp
    | succ j ih =>
      intro v
      constructor
      · intro hv
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
        · exact (ih v).1 h
        · rw [rank_step a c ha hc hp j ih v h, h]
      · intro hv
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
        · exact (ih v).2 h
        · rw [rank_step c a hc ha hp.symm j (fun v => ⟨(ih v).2, (ih v).1⟩) v h, h]
  funext v
  apply Fin.ext
  exact code_eq a c n hp (fun u _ => (H n u).1 (rank_lt_n a u)) v (by have := (a v).2; omega)

lemma card_valid_le (n : ℕ) :
    Nat.card {a : Fin n → Fin (n + 1) // Valid a} ≤ Nat.card (Acyc n) := by
  let f : {a : Fin n → Fin (n + 1) // Valid a} → Acyc n := fun a => ⟨dec a.1, dec_reach a.1 a.2⟩
  have hf : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨c, hc⟩ h
    have : dec a = dec c := congrArg Subtype.val h
    exact Subtype.ext (dec_inj a c ha hc this)
  exact Nat.card_le_card_of_injective f hf

lemma pow_le_card_valid (n : ℕ) :
    (n + 1) ^ n ≤ (n + 1) * Nat.card {a : Fin n → Fin (n + 1) // Valid a} := by
  let f : Fin (n + 1) × {a : Fin n → Fin (n + 1) // Valid a} → (Fin n → Fin (n + 1)) :=
    fun p => fun v => p.2.1 v + p.1
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨s, hs⟩ := cycle_lemma a
    refine ⟨(s, ⟨_, hs⟩), ?_⟩
    funext v
    simp [f]
  have := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod] at this
  simpa [Nat.card_eq_fintype_card] using this

/-- The lower bound: `(n+1)^n * k(k-1)...(k-n+1) ≤ (n+1) * n! * b n k`. -/
lemma lower_nat (n k : ℕ) :
    (n + 1) ^ n * k.descFactorial n ≤ (n + 1) * (b n k * n.factorial) := by
  calc (n + 1) ^ n * k.descFactorial n
      ≤ (n + 1) * Nat.card {a : Fin n → Fin (n + 1) // Valid a} * k.descFactorial n :=
        Nat.mul_le_mul_right _ (pow_le_card_valid n)
    _ ≤ (n + 1) * Nat.card (Acyc n) * k.descFactorial n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_valid_le n))
    _ = (n + 1) * (Nat.card (Acyc n) * k.descFactorial n) := by ring
    _ ≤ (n + 1) * (b n k * n.factorial) := Nat.mul_le_mul_left _ (card_acyc_mul_le n k)

end PartD

/-! ## Part E: depth, ancestors, grafting at a deepest leaf, supermultiplicativity -/

section PartE

variable {V W V' W' : Type} {k : ℕ}

open Classical in
/-- Depth: the number of steps from a node to the root. -/
noncomputable def dep (t : ColoredRootedTree V k) (x : Option V) : ℕ := Nat.find (reach_all t x)

lemma dep_spec (t : ColoredRootedTree V k) (x : Option V) :
    (stp t.parent)^[dep t x] x = none := by
  classical
  unfold dep
  convert Nat.find_spec (reach_all t x)

lemma dep_le (t : ColoredRootedTree V k) (x : Option V) (d : ℕ)
    (h : (stp t.parent)^[d] x = none) : dep t x ≤ d := by
  classical
  unfold dep
  convert Nat.find_min' (reach_all t x) h

lemma dep_none (t : ColoredRootedTree V k) : dep t none = 0 :=
  Nat.le_zero.1 (dep_le t none 0 rfl)

lemma dep_some (t : ColoredRootedTree V k) (v : V) : dep t (some v) = dep t (t.parent v) + 1 := by
  apply le_antisymm
  · apply dep_le
    rw [Function.iterate_succ_apply]
    exact dep_spec t (t.parent v)
  · have h := dep_spec t (some v)
    obtain ⟨D, hD⟩ : ∃ D, dep t (some v) = D + 1 := by
      rcases hz : dep t (some v) with _ | D
      · rw [hz] at h
        simp at h
      · exact ⟨D, rfl⟩
    rw [hD, Function.iterate_succ_apply] at h
    have := dep_le t (t.parent v) D h
    omega

lemma dep_eq_of_level (t : ColoredRootedTree V k) (f : Option V → ℕ) (h0 : f none = 0)
    (hs : ∀ v, f (some v) = f (t.parent v) + 1) (x : Option V) : f x = dep t x := by
  suffices H : ∀ m, ∀ x, dep t x ≤ m → f x = dep t x from H _ x le_rfl
  intro m
  induction m with
  | zero =>
    intro x hx
    cases x with
    | none => rw [h0, dep_none]
    | some v => rw [dep_some] at hx; omega
  | succ m ih =>
    intro x hx
    cases x with
    | none => rw [h0, dep_none]
    | some v =>
      rw [dep_some] at hx ⊢
      rw [hs, ih _ (by omega)]

lemma dep_map {s : ColoredRootedTree V k} {t : ColoredRootedTree W k} {e : V ≃ W}
    (h : IsIso s t e) (x : Option V) : dep t (x.map e) = dep s x :=
  dep_eq_of_level s (fun x => dep t (x.map e)) (by simp [dep_none])
    (fun v => by simp [dep_some, h.1]) x

/-- `x` is an ancestor of `y` (or `y` itself). -/
def anc (t : ColoredRootedTree V k) (x y : Option V) : Prop := ∃ j, (stp t.parent)^[j] y = x

lemma anc_refl (t : ColoredRootedTree V k) (x : Option V) : anc t x x := ⟨0, rfl⟩

lemma anc_trans {t : ColoredRootedTree V k} {x y z : Option V} (h1 : anc t x y) (h2 : anc t y z) :
    anc t x z := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [Function.iterate_add_apply, hj, hi]⟩

lemma anc_chain {t : ColoredRootedTree V k} {x y z : Option V} (h1 : anc t x z) (h2 : anc t y z) :
    anc t x y ∨ anc t y x := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  rcases le_total i j with h | h
  · right
    refine ⟨j - i, ?_⟩
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hj]
  · left
    refine ⟨i - j, ?_⟩
    rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hi]

lemma dep_iter (t : ColoredRootedTree V k) (j : ℕ) (y : Option V) (u : V)
    (h : (stp t.parent)^[j] y = some u) : dep t y = dep t (some u) + j := by
  induction j generalizing y with
  | zero =>
    have : y = some u := h
    subst this
    rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply] at h
    cases y with
    | none =>
      rw [stp_none, iter_stp_none] at h
      exact absurd h (by simp)
    | some v =>
      rw [stp_some] at h
      rw [dep_some, ih _ h]
      ring

lemma anc_antisymm {t : ColoredRootedTree V k} {x y : Option V} (h1 : anc t x y) (h2 : anc t y x) :
    x = y := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  cases x with
  | none =>
    rw [iter_stp_none] at hj
    exact hj
  | some u =>
    cases y with
    | none =>
      rw [iter_stp_none] at hi
      exact absurd hi (by simp)
    | some w =>
      have e1 := dep_iter t i _ _ hi
      have e2 := dep_iter t j _ _ hj
      have hi0 : i = 0 := by omega
      subst hi0
      exact hi.symm

lemma anc_map {s : ColoredRootedTree V k} {t : ColoredRootedTree W k} {e : V ≃ W}
    (h : IsIso s t e) {x y : Option V} : anc t (x.map e) (y.map e) ↔ anc s x y := by
  have hit := iter_map (p := s.parent) (q := t.parent) e h.1
  constructor
  · rintro ⟨j, hj⟩
    rw [hit] at hj
    exact ⟨j, Option.map_injective e.injective hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [hit, hj]⟩

/-- Non-root nodes of the subtree at `x`. -/
def sub (t : ColoredRootedTree V k) (x : Option V) : Set V := {v | anc t x (some v)}

lemma sub_map {s : ColoredRootedTree V k} {t : ColoredRootedTree W k} {e : V ≃ W}
    (h : IsIso s t e) (x : Option V) : sub t (x.map e) = e '' sub s x := by
  ext w
  simp only [sub, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hw
    refine ⟨e.symm w, ?_, by simp⟩
    have : anc t (x.map e) ((some (e.symm w)).map e) := by simpa using hw
    exact (anc_map h).1 this
  · rintro ⟨v, hv, rfl⟩
    have := (anc_map h).2 hv
    simpa using this

/-- Deepest nodes. -/
def deep (t : ColoredRootedTree V k) (x : Option V) : Prop := ∀ z, dep t z ≤ dep t x

lemma deep_map {s : ColoredRootedTree V k} {t : ColoredRootedTree W k} {e : V ≃ W}
    (h : IsIso s t e) {x : Option V} (hx : deep s x) : deep t (x.map e) := by
  intro z
  have hz : z = (z.map e.symm).map e := by simp [Option.map_map]
  rw [hz, dep_map h, dep_map h]
  exact hx _

/-- The property that singles out the graft node. -/
def GP (t : ColoredRootedTree V k) (m : ℕ) (y : Option V) : Prop :=
  y ≠ none ∧ (∃ x, deep t x ∧ anc t y x) ∧ (sub t y).ncard = m + 1

lemma GP_map {s : ColoredRootedTree V k} {t : ColoredRootedTree W k} {e : V ≃ W}
    (h : IsIso s t e) {m : ℕ} {y : Option V} (hy : GP s m y) : GP t m (y.map e) := by
  obtain ⟨hy0, ⟨x, hx1, hx2⟩, hc⟩ := hy
  refine ⟨?_, ⟨x.map e, deep_map h hx1, (anc_map h).2 hx2⟩, ?_⟩
  · cases y with
    | none => exact absurd rfl hy0
    | some u => simp
  · rw [sub_map h, Set.ncard_image_of_injective _ e.injective]
    exact hc

/-- Embedding of `U`'s nodes into the graft: the root of `U` becomes `ℓ`. -/
def emb (ℓ : V) : Option W → Option (V ⊕ W)
  | none => some (Sum.inl ℓ)
  | some w => some (Sum.inr w)

/-- Parents in the graft. -/
def gpar (T : ColoredRootedTree V k) (ℓ : V) (U : ColoredRootedTree W k) :
    V ⊕ W → Option (V ⊕ W)
  | Sum.inl v => (T.parent v).map Sum.inl
  | Sum.inr w => emb ℓ (U.parent w)

/-- Depths in the graft. -/
noncomputable def glev (T : ColoredRootedTree V k) (ℓ : V) (U : ColoredRootedTree W k) :
    Option (V ⊕ W) → ℕ
  | none => 0
  | some (Sum.inl v) => dep T (some v)
  | some (Sum.inr w) => dep T (some ℓ) + dep U (some w)

lemma glev_step (T : ColoredRootedTree V k) (ℓ : V) (U : ColoredRootedTree W k) (y : V ⊕ W) :
    glev T ℓ U (some y) = glev T ℓ U (gpar T ℓ U y) + 1 := by
  cases y with
  | inl v =>
    simp only [glev, gpar]
    rw [dep_some]
    cases T.parent v <;> simp [glev, dep_none]
  | inr w =>
    simp only [glev, gpar]
    rw [dep_some U]
    cases U.parent w <;> simp [emb, glev, dep_none] <;> ring

/-- Graft `U` onto the node `ℓ` of `T` (the root of `U` is identified with `ℓ`). -/
noncomputable def graft (T : ColoredRootedTree V k) (ℓ : V) (U : ColoredRootedTree W k) :
    ColoredRootedTree (V ⊕ W) k where
  parent := gpar T ℓ U
  color := Sum.elim T.color U.color
  reaches_root y := reach_of_level (glev T ℓ U)
    (fun y => by rw [glev_step T ℓ U y]; omega) (some y)

lemma dep_graft (T : ColoredRootedTree V k) (ℓ : V) (U : ColoredRootedTree W k)
    (x : Option (V ⊕ W)) : dep (graft T ℓ U) x = glev T ℓ U x :=
  (dep_eq_of_level _ (glev T ℓ U) rfl (glev_step T ℓ U) x).symm

section Graft

variable (T : ColoredRootedTree V k) (ℓ : V) (U : ColoredRootedTree W k)

lemma anc_g_inr (w : W) : anc (graft T ℓ U) (some (Sum.inl ℓ)) (some (Sum.inr w)) := by
  suffices H : ∀ m, ∀ w, dep U (some w) ≤ m →
      anc (graft T ℓ U) (some (Sum.inl ℓ)) (some (Sum.inr w)) from H _ w le_rfl
  intro m
  induction m with
  | zero => intro w hw; rw [dep_some] at hw; omega
  | succ m ih =>
    intro w hw
    cases hU : U.parent w with
    | none =>
      refine ⟨1, ?_⟩
      show gpar T ℓ U (Sum.inr w) = _
      simp [gpar, hU, emb]
    | some w' =>
      have h1 := ih w' (by rw [dep_some U w, hU] at hw; omega)
      refine anc_trans h1 ⟨1, ?_⟩
      show gpar T ℓ U (Sum.inr w) = _
      simp [gpar, hU, emb]

variable {T ℓ U}

lemma anc_g_inl (hℓ : ∀ v, dep T (some v) ≤ dep T (some ℓ)) {v : V}
    (h : anc (graft T ℓ U) (some (Sum.inl ℓ)) (some (Sum.inl v))) : v = ℓ := by
  obtain ⟨j, hj⟩ := h
  have := dep_iter _ j _ _ hj
  rw [dep_graft, dep_graft] at this
  simp only [glev] at this
  have h2 := hℓ v
  have hj0 : j = 0 := by omega
  subst hj0
  have : some (Sum.inl v) = (some (Sum.inl ℓ) : Option (V ⊕ W)) := hj
  simpa using this

lemma sub_graft (hℓ : ∀ v, dep T (some v) ≤ dep T (some ℓ)) :
    sub (graft T ℓ U) (some (Sum.inl ℓ)) = insert (Sum.inl ℓ) (Set.range Sum.inr) := by
  ext y
  simp only [sub, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
  cases y with
  | inl v =>
    constructor
    · intro h
      left
      rw [anc_g_inl hℓ h]
    · rintro (h | ⟨w, hw⟩)
      · rw [h]
        exact anc_refl _ _
      · exact absurd hw Sum.inr_ne_inl
  | inr w =>
    simp only [Sum.inr_ne_inl, Sum.inr.injEq, exists_eq, or_true, iff_true]
    exact anc_g_inr T ℓ U w

lemma ncard_sub_graft [Finite W] (hℓ : ∀ v, dep T (some v) ≤ dep T (some ℓ)) :
    (sub (graft T ℓ U) (some (Sum.inl ℓ))).ncard = Nat.card W + 1 := by
  rw [sub_graft hℓ, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_range_of_injective Sum.inr_injective]

lemma deep_graft_inr [Nonempty W] (hℓ : ∀ v, dep T (some v) ≤ dep T (some ℓ))
    {x : Option (V ⊕ W)} (hx : deep (graft T ℓ U) x) : ∃ w, x = some (Sum.inr w) := by
  obtain ⟨w0⟩ := ‹Nonempty W›
  have h1 := hx (some (Sum.inr w0))
  rw [dep_graft, dep_graft] at h1
  simp only [glev] at h1
  have h2 : 1 ≤ dep U (some w0) := by rw [dep_some]; omega
  rcases x with _ | (v | w)
  · simp only [glev] at h1; omega
  · simp only [glev] at h1; have := hℓ v; omega
  · exact ⟨w, rfl⟩

lemma exists_deep [Finite V] [Finite W] :
    ∃ x, deep (graft T ℓ U) x := Finite.exists_max (dep (graft T ℓ U))

lemma GP_graft [Finite V] [Finite W] [Nonempty W] (hℓ : ∀ v, dep T (some v) ≤ dep T (some ℓ)) :
    GP (graft T ℓ U) (Nat.card W) (some (Sum.inl ℓ)) := by
  refine ⟨by simp, ?_, ncard_sub_graft hℓ⟩
  obtain ⟨x, hx⟩ := exists_deep (T := T) (ℓ := ℓ) (U := U)
  obtain ⟨w, rfl⟩ := deep_graft_inr hℓ hx
  exact ⟨_, hx, anc_g_inr T ℓ U w⟩

lemma GP_unique [Finite V] [Finite W] [Nonempty W] (hℓ : ∀ v, dep T (some v) ≤ dep T (some ℓ))
    {y : Option (V ⊕ W)} (hy : GP (graft T ℓ U) (Nat.card W) y) : y = some (Sum.inl ℓ) := by
  obtain ⟨hy0, ⟨x, hx, hyx⟩, hcard⟩ := hy
  obtain ⟨w, rfl⟩ := deep_graft_inr hℓ hx
  have hgx := anc_g_inr T ℓ U w
  have hcg := ncard_sub_graft (T := T) (ℓ := ℓ) (U := U) hℓ
  obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 hy0
  by_contra hne
  rcases anc_chain hyx hgx with h | h
  · -- `y` is an ancestor of the graft node: its subtree is strictly larger
    have hsub : sub (graft T ℓ U) (some (Sum.inl ℓ)) ⊂ sub (graft T ℓ U) (some u) := by
      refine ⟨fun z hz => anc_trans h hz, ?_⟩
      intro hsup
      have hu : u ∈ sub (graft T ℓ U) (some (Sum.inl ℓ)) := hsup (anc_refl _ _)
      exact hne (anc_antisymm h hu)
    have := Set.ncard_lt_ncard hsub (Set.toFinite _)
    omega
  · -- the graft node is an ancestor of `y`: the subtree of `y` is strictly smaller
    have hsub : sub (graft T ℓ U) (some u) ⊂ sub (graft T ℓ U) (some (Sum.inl ℓ)) := by
      refine ⟨fun z hz => anc_trans h hz, ?_⟩
      intro hsup
      have hu : Sum.inl ℓ ∈ sub (graft T ℓ U) (some u) := hsup (anc_refl _ _)
      exact hne (anc_antisymm hu h)
    have := Set.ncard_lt_ncard hsub (Set.toFinite _)
    omega

end Graft

lemma graft_maps {T : ColoredRootedTree V k} {ℓ : V} {U : ColoredRootedTree W k}
    {T' : ColoredRootedTree V' k} {ℓ' : V'} {U' : ColoredRootedTree W' k}
    [Finite V] [Finite W] [Nonempty W] [Finite V'] [Finite W'] [Nonempty W']
    (hℓ : ∀ v, dep T (some v) ≤ dep T (some ℓ)) (hℓ' : ∀ v, dep T' (some v) ≤ dep T' (some ℓ'))
    (hW : Nat.card W = Nat.card W') (e : V ⊕ W ≃ V' ⊕ W')
    (he : IsIso (graft T ℓ U) (graft T' ℓ' U') e) :
    e (Sum.inl ℓ) = Sum.inl ℓ' ∧ (∀ v, ∃ v', e (Sum.inl v) = Sum.inl v') ∧
      (∀ w, ∃ w', e (Sum.inr w) = Sum.inr w') := by
  have hg : e (Sum.inl ℓ) = Sum.inl ℓ' := by
    have h1 := GP_map he (GP_graft hℓ)
    rw [hW] at h1
    have h2 := GP_unique hℓ' h1
    simpa using h2
  have hsubmap : sub (graft T' ℓ' U') (some (Sum.inl ℓ')) = e '' sub (graft T ℓ U) (some (Sum.inl ℓ)) := by
    have := sub_map he (some (Sum.inl ℓ))
    simpa [hg] using this
  refine ⟨hg, ?_, ?_⟩
  · intro v
    rcases h : e (Sum.inl v) with v' | w'
    · exact ⟨v', rfl⟩
    · exfalso
      have hmem : Sum.inr w' ∈ sub (graft T' ℓ' U') (some (Sum.inl ℓ')) := by
        rw [sub_graft hℓ']
        exact Or.inr ⟨w', rfl⟩
      rw [hsubmap] at hmem
      obtain ⟨z, hz, hez⟩ := hmem
      have hz' : z = Sum.inl v := e.injective (hez.trans h.symm)
      subst hz'
      have hv := anc_g_inl hℓ hz
      subst hv
      rw [hg] at h
      exact Sum.inl_ne_inr h
  · intro w
    have hmem : e (Sum.inr w) ∈ sub (graft T' ℓ' U') (some (Sum.inl ℓ')) := by
      rw [hsubmap]
      exact ⟨Sum.inr w, anc_g_inr T ℓ U w, rfl⟩
    rw [sub_graft hℓ'] at hmem
    rcases hmem with h | ⟨w', hw'⟩
    · exfalso
      rw [← hg] at h
      exact Sum.inr_ne_inl (e.injective h)
    · exact ⟨w', hw'.symm⟩

lemma split_left (e : V ⊕ W ≃ V' ⊕ W') (h1 : ∀ v, ∃ v', e (Sum.inl v) = Sum.inl v')
    (h2 : ∀ v', ∃ v, e.symm (Sum.inl v') = Sum.inl v) :
    ∃ eT : V ≃ V', ∀ v, e (Sum.inl v) = Sum.inl (eT v) := by
  choose f hf using h1
  choose g hg using h2
  refine ⟨⟨f, g, fun v => ?_, fun v' => ?_⟩, hf⟩
  · have := hg (f v)
    rw [← hf v, Equiv.symm_apply_apply] at this
    exact (Sum.inl_injective this).symm
  · have := hf (g v')
    rw [← hg v', Equiv.apply_symm_apply] at this
    exact (Sum.inl_injective this).symm

lemma split_right (e : V ⊕ W ≃ V' ⊕ W') (h1 : ∀ w, ∃ w', e (Sum.inr w) = Sum.inr w')
    (h2 : ∀ w', ∃ w, e.symm (Sum.inr w') = Sum.inr w) :
    ∃ eU : W ≃ W', ∀ w, e (Sum.inr w) = Sum.inr (eU w) := by
  choose f hf using h1
  choose g hg using h2
  refine ⟨⟨f, g, fun w => ?_, fun w' => ?_⟩, hf⟩
  · have := hg (f w)
    rw [← hf w, Equiv.symm_apply_apply] at this
    exact (Sum.inr_injective this).symm
  · have := hf (g w')
    rw [← hg w', Equiv.apply_symm_apply] at this
    exact (Sum.inr_injective this).symm

/-- An isomorphism of grafts restricts to isomorphisms of the pieces. -/
lemma graft_iso {T : ColoredRootedTree V k} {ℓ : V} {U : ColoredRootedTree W k}
    {T' : ColoredRootedTree V' k} {ℓ' : V'} {U' : ColoredRootedTree W' k}
    [Finite V] [Finite W] [Nonempty W] [Finite V'] [Finite W'] [Nonempty W']
    (hℓ : ∀ v, dep T (some v) ≤ dep T (some ℓ)) (hℓ' : ∀ v, dep T' (some v) ≤ dep T' (some ℓ'))
    (hW : Nat.card W = Nat.card W') (e : V ⊕ W ≃ V' ⊕ W')
    (he : IsIso (graft T ℓ U) (graft T' ℓ' U') e) :
    (∃ eT : V ≃ V', IsIso T T' eT ∧ ∀ v, e (Sum.inl v) = Sum.inl (eT v)) ∧
      (∃ eU : W ≃ W', IsIso U U' eU ∧ ∀ w, e (Sum.inr w) = Sum.inr (eU w)) := by
  obtain ⟨hg, hL, hR⟩ := graft_maps hℓ hℓ' hW e he
  obtain ⟨_, hL', hR'⟩ := graft_maps hℓ' hℓ hW.symm e.symm (isIso_symm he)
  obtain ⟨eT, hfT⟩ := split_left e hL hL'
  obtain ⟨eU, hfU⟩ := split_right e hR hR'
  refine ⟨⟨eT, ⟨fun v => ?_, fun v => ?_⟩, hfT⟩, ⟨eU, ⟨fun w => ?_, fun w => ?_⟩, hfU⟩⟩
  · have h1 := he.1 (Sum.inl v)
    rw [hfT v] at h1
    change (T'.parent (eT v)).map Sum.inl = ((T.parent v).map Sum.inl).map e at h1
    rw [Option.map_map] at h1
    have hc : (e ∘ Sum.inl) = (Sum.inl ∘ eT) := funext hfT
    rw [hc, ← Option.map_map] at h1
    exact Option.map_injective Sum.inl_injective h1
  · have h1 := he.2 (Sum.inl v)
    rw [hfT v] at h1
    exact h1
  · have h1 := he.1 (Sum.inr w)
    rw [hfU w] at h1
    change emb ℓ' (U'.parent (eU w)) = (emb ℓ (U.parent w)).map e at h1
    cases hU : U.parent w with
    | none =>
      rw [hU] at h1
      simp only [emb, Option.map_some, hg] at h1
      cases hU' : U'.parent (eU w) with
      | none => rfl
      | some w'' => rw [hU'] at h1; simp [emb] at h1
    | some w' =>
      rw [hU] at h1
      simp only [emb, Option.map_some, hfU] at h1
      cases hU' : U'.parent (eU w) with
      | none => rw [hU'] at h1; simp [emb] at h1
      | some w'' =>
        rw [hU'] at h1
        simp only [emb, Option.some.injEq, Sum.inr.injEq] at h1
        simp [h1]
  · have h1 := he.2 (Sum.inr w)
    rw [hfU w] at h1
    exact h1

lemma graft_rigid {T : ColoredRootedTree V k} {ℓ : V} {U : ColoredRootedTree W k}
    [Finite V] [Finite W] [Nonempty W]
    (hT : IsRigid T) (hU : IsRigid U) (hℓ : ∀ v, dep T (some v) ≤ dep T (some ℓ)) :
    IsRigid (graft T ℓ U) := by
  intro e he
  obtain ⟨⟨eT, hTi, hfT⟩, ⟨eU, hUi, hfU⟩⟩ := graft_iso hℓ hℓ rfl e he
  have h1 := hT eT hTi
  have h2 := hU eU hUi
  subst h1
  subst h2
  refine Equiv.ext fun x => ?_
  cases x with
  | inl v => exact hfT v
  | inr w => exact hfU w

/-! ### Supermultiplicativity of `b` -/

lemma exists_deepest {n : ℕ} (hn : 0 < n) (T : ColoredRootedTree (Fin n) k) :
    ∃ ℓ : Fin n, ∀ v, dep T (some v) ≤ dep T (some ℓ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finite.exists_max (fun v => dep T (some v))

/-- The graft of class representatives, as a class on `Fin (n + m)`. -/
noncomputable def grQ {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (q : Q n k × Q m k) : Q (n + m) k :=
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Quot.mk _ ⟨relabel (graft q.1.out.1 (Classical.choose (exists_deepest hn q.1.out.1)) q.2.out.1)
      finSumFinEquiv,
    isRigid_of_iso (isIso_relabel _ _)
      (graft_rigid q.1.out.2 q.2.out.2 (Classical.choose_spec (exists_deepest hn q.1.out.1)))⟩

lemma grQ_inj {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : Function.Injective (grQ (k := k) hn hm) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rintro ⟨q1, q2⟩ ⟨q1', q2'⟩ h
  unfold grQ at h
  obtain ⟨σ, hσ⟩ := quot_eq_iff.1 h
  have hiso := isIso_trans (isIso_trans (isIso_relabel _ finSumFinEquiv) hσ)
    (isIso_symm (isIso_relabel _ finSumFinEquiv))
  obtain ⟨⟨eT, hT, -⟩, ⟨eU, hU, -⟩⟩ := graft_iso (Classical.choose_spec (exists_deepest hn q1.out.1))
    (Classical.choose_spec (exists_deepest hn q1'.out.1)) rfl _ hiso
  have e1 : q1 = q1' := by
    rw [← Quot.out_eq q1, ← Quot.out_eq q1']
    exact quot_eq_iff.2 ⟨eT, hT⟩
  have e2 : q2 = q2' := by
    rw [← Quot.out_eq q2, ← Quot.out_eq q2']
    exact quot_eq_iff.2 ⟨eU, hU⟩
  rw [e1, e2]

lemma b_zero (k : ℕ) : b 0 k = 1 := by
  unfold b
  rw [Nat.card_eq_one_iff_unique]
  let t0 : RT 0 k := ⟨⟨Fin.elim0, Fin.elim0, fun v => v.elim0⟩, fun e _ => Equiv.ext fun v => v.elim0⟩
  refine ⟨⟨fun x y => ?_⟩, ⟨Quot.mk _ t0⟩⟩
  induction x using Quot.ind with
  | mk s =>
    induction y using Quot.ind with
    | mk t =>
      congr 1
      apply Subtype.ext
      apply ColoredRootedTree.ext'
      · funext v; exact v.elim0
      · funext v; exact v.elim0

lemma b_one_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ b 1 k := by
  unfold b
  let t1 : RT 1 k := ⟨⟨fun _ => none, fun _ => ⟨0, hk⟩, fun _ => ⟨1, rfl⟩⟩,
    fun e _ => Equiv.ext fun v => Subsingleton.elim _ _⟩
  have : Nonempty (Q 1 k) := ⟨Quot.mk _ t1⟩
  exact Nat.card_pos

lemma b_mul_le (n m k : ℕ) : b n k * b m k ≤ b (n + m) k := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [b_zero]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [b_zero]
  unfold b
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (grQ_inj hn hm)

lemma b_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 1 ≤ b n k := by
  induction n with
  | zero => rw [b_zero]
  | succ n ih =>
    calc 1 ≤ b n k * b 1 k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
          (by have := b_one_pos hk; omega))
      _ ≤ b (n + 1) k := b_mul_le n 1 k

end PartE

/-! ## Part F: analysis -/

section PartF

open Real

lemma b_pos_real {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : (0 : ℝ) < b n k := by
  have := b_pos hk n
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this

/-- `log b_n ≤ n log k + n + 1`. -/
lemma log_b_upper {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Real.log (b n k) ≤ n * Real.log k + (n + 1) := by
  have h1 : (b n k : ℝ) * n.factorial ≤ ((n : ℝ) + 1) ^ n * (k : ℝ) ^ n := by
    exact_mod_cast b_mul_fact_le n k
  have h2 : ((n : ℝ) + 1) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp ((n : ℝ) + 1) := by
    have := Real.pow_div_factorial_le_exp (x := (n : ℝ) + 1) (by positivity) (n + 1)
    simpa using this
  have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hf' : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf] at h2
  have hfs : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]
    ring
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : (b n k : ℝ) ≤ Real.exp ((n : ℝ) + 1) * (k : ℝ) ^ n := by
    have h4 : (b n k : ℝ) * ((n + 1).factorial : ℝ) ≤
        Real.exp ((n : ℝ) + 1) * ((n + 1).factorial : ℝ) * (k : ℝ) ^ n := by
      rw [hfs]
      calc (b n k : ℝ) * (((n : ℝ) + 1) * n.factorial)
          = ((n : ℝ) + 1) * ((b n k : ℝ) * n.factorial) := by ring
        _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ n * (k : ℝ) ^ n) := by gcongr
        _ = ((n : ℝ) + 1) ^ (n + 1) * (k : ℝ) ^ n := by ring
        _ ≤ Real.exp ((n : ℝ) + 1) * (((n : ℝ) + 1) * n.factorial) * (k : ℝ) ^ n := by
            rw [← hfs]; gcongr
    have h5 : Real.exp ((n : ℝ) + 1) * ((n + 1).factorial : ℝ) * (k : ℝ) ^ n =
        (Real.exp ((n : ℝ) + 1) * (k : ℝ) ^ n) * ((n + 1).factorial : ℝ) := by ring
    rw [h5] at h4
    exact le_of_mul_le_mul_right h4 hf
  calc Real.log (b n k) ≤ Real.log (Real.exp ((n : ℝ) + 1) * (k : ℝ) ^ n) :=
        Real.log_le_log (b_pos_real hk n) h3
    _ = n * Real.log k + (n + 1) := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
        ring

/-- `log n! ≤ n log n - n + log n + 1` for `n ≥ 1` (from the Stirling sequence being antitone). -/
lemma log_fact_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log n.factorial ≤ n * Real.log n - n + Real.log n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : Real.log (Stirling.stirlingSeq (m + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.log_stirlingSeq_formula, Stirling.log_stirlingSeq_formula] at hs
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlogN : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  rw [Real.log_div hN.ne' (Real.exp_pos 1).ne', Real.log_exp] at hs
  rw [Real.log_mul (by norm_num) hN.ne'] at hs
  simp only [Nat.factorial_one, Nat.cast_one, Real.log_one, one_div, Real.log_inv,
    Real.log_exp] at hs
  have hl2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

/-- The lower bound in logarithms. -/
lemma log_b_lower (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k) :
    ((n : ℝ) - 1) * Real.log ((n : ℝ) + 1) + n * Real.log ((k : ℝ) + 1 - n) ≤
      Real.log (b n k) + Real.log n.factorial := by
  have hk : 1 ≤ k := le_trans hn hnk
  have h1 := lower_nat n k
  have h2 := Nat.pow_sub_le_descFactorial k n
  have h3 : (n + 1) * ((n + 1) ^ (n - 1) * (k + 1 - n) ^ n) ≤ (n + 1) * (b n k * n.factorial) := by
    calc (n + 1) * ((n + 1) ^ (n - 1) * (k + 1 - n) ^ n) = (n + 1) ^ n * (k + 1 - n) ^ n := by
          rw [← mul_assoc, ← pow_succ']
          congr 2
          omega
      _ ≤ (n + 1) ^ n * k.descFactorial n := Nat.mul_le_mul_left _ h2
      _ ≤ _ := h1
  have h4 : (n + 1) ^ (n - 1) * (k + 1 - n) ^ n ≤ b n k * n.factorial :=
    Nat.le_of_mul_le_mul_left h3 (by omega)
  have h5 : ((n : ℝ) + 1) ^ (n - 1) * ((k : ℝ) + 1 - n) ^ n ≤ (b n k : ℝ) * n.factorial := by
    have : ((((n + 1) ^ (n - 1) * (k + 1 - n) ^ n : ℕ)) : ℝ) ≤ ((b n k * n.factorial : ℕ) : ℝ) := by
      exact_mod_cast h4
    push_cast [Nat.cast_sub (show n ≤ k + 1 by omega)] at this
    exact this
  have hkn : (0 : ℝ) < (k : ℝ) + 1 - n := by
    have : (n : ℝ) ≤ k := by exact_mod_cast hnk
    linarith
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (b_pos_real hk n).ne' hf.ne'] at h6
  have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]
    simp
  rw [hc] at h6
  linarith

/-- Fekete's lemma for `log b_n`. -/
lemma fekete {k : ℕ} (hk : 1 ≤ k) : ∃ l : ℝ,
    Tendsto (fun n : ℕ => Real.log (b n k) / n) atTop (𝓝 l) ∧
      ∀ n : ℕ, 1 ≤ n → Real.log (b n k) / n ≤ l := by
  set u : ℕ → ℝ := fun n => -Real.log (b n k) with hu
  have hsub : Subadditive u := by
    intro m n
    simp only [hu]
    have h1 : (b m k : ℝ) * b n k ≤ b (m + n) k := by exact_mod_cast b_mul_le m n k
    have := Real.log_le_log (mul_pos (b_pos_real hk m) (b_pos_real hk n)) h1
    rw [Real.log_mul (b_pos_real hk m).ne' (b_pos_real hk n).ne'] at this
    linarith
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hbdd : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-(Real.log k + 2), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [Nat.cast_zero, div_zero]
      linarith
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
      have := log_b_upper hk n
      simp only [hu]
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  refine ⟨-hsub.lim, ?_, ?_⟩
  · have := (hsub.tendsto_lim hbdd).neg
    refine this.congr (fun n => ?_)
    simp only [hu]
    ring
  · intro n hn
    have := hsub.lim_le_div hbdd (by omega : n ≠ 0)
    simp only [hu, neg_div] at this
    linarith

/-- The candidate limit. -/
noncomputable def Lim (k : ℕ) : ℝ := Real.exp (limUnder atTop (fun n : ℕ => Real.log (b n k) / n))

lemma tendsto_A {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ => (A N k : ℝ) ^ ((1 : ℝ) / N)) atTop (𝓝 (Lim k)) := by
  obtain ⟨l, hT, -⟩ := fekete hk
  have hL : Lim k = Real.exp l := by rw [Lim, hT.limUnder_eq]
  rw [hL, ← Filter.tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun N : ℕ => Real.log (b N k) / N * ((N : ℝ) / ((N : ℝ) + 1))) atTop
      (𝓝 (l * 1)) := hT.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at h1
  have h2 : Tendsto (fun N : ℕ => Real.log (b N k) / ((N : ℝ) + 1)) atTop (𝓝 l) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < N).ne'
    field_simp
  have h3 := (Real.continuous_exp.tendsto l).comp h2
  refine h3.congr (fun N => ?_)
  simp only [Function.comp_apply]
  rw [Nat.cast_add, Nat.cast_one, A_succ, Real.rpow_def_of_pos (b_pos_real hk N)]
  congr 1
  ring

lemma tendsto_ratio : Tendsto (fun k : ℕ => Lim k / (k * Real.exp 1)) atTop (𝓝 1) := by
  -- x k = l_k - log k - 1
  set x : ℕ → ℝ := fun k =>
    limUnder atTop (fun n : ℕ => Real.log (b n k) / n) - Real.log k - 1 with hx
  have hxeq : ∀ k : ℕ, 1 ≤ k → Lim k / (k * Real.exp 1) = Real.exp (x k) := by
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [hx, Lim]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hk']
    field_simp
  -- upper bound: x k ≤ 0
  have hup : ∀ k : ℕ, 1 ≤ k → x k ≤ 0 := by
    intro k hk
    obtain ⟨l, hT, -⟩ := fekete hk
    have hl : limUnder atTop (fun n : ℕ => Real.log (b n k) / n) = l := hT.limUnder_eq
    have hle : l ≤ Real.log k + 1 + 0 := by
      refine le_of_tendsto_of_tendsto hT
        (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have := log_b_upper hk n
      rw [div_le_iff₀ hn']
      have : (Real.log k + 1 + 1 / n) * n = n * Real.log k + (n + 1) := by field_simp; ring
      linarith
    simp only [hx, hl]
    linarith
  -- lower bound for fixed n
  have hlow : ∀ n k : ℕ, 1 ≤ n → n ≤ k →
      Real.log (((k : ℝ) + 1 - n) / k) - (2 * Real.log n + 1) / n ≤ x k := by
    intro n k hn hnk
    have hk : 1 ≤ k := le_trans hn hnk
    obtain ⟨l, hT, hle⟩ := fekete hk
    have hl : limUnder atTop (fun n : ℕ => Real.log (b n k) / n) = l := hT.limUnder_eq
    have h1 := hle n hn
    have h2 := log_b_lower n k hn hnk
    have h3 := log_fact_upper n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkn : (0 : ℝ) < (k : ℝ) + 1 - n := by
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk
      linarith
    have h4 : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn'
    rw [div_le_iff₀ (by linarith)] at h1
    have h5 : ((n : ℝ) - 1) * Real.log n ≤ ((n : ℝ) - 1) * Real.log ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    have key : (n : ℝ) * Real.log ((k : ℝ) + 1 - n) ≤ l * n + 2 * Real.log n - n + 1 := by
      nlinarith
    have hn0 : (0 : ℝ) < n := by linarith
    set t := (2 * Real.log n + 1) / n with ht
    have htn : t * n = 2 * Real.log n + 1 := div_mul_cancel₀ _ hn0.ne'
    simp only [hx, hl]
    rw [Real.log_div hkn.ne' hk'.ne']
    by_contra hcon
    push Not at hcon
    have h6 : 0 < Real.log ((k : ℝ) + 1 - n) - t - l + 1 := by linarith
    have := mul_pos hn0 h6
    nlinarith
  -- conclude
  have hx0 : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun c hc => ?_⟩
    · -- choose `n` with a small error term
      have hlog : Tendsto (fun n : ℕ => (2 * Real.log n + 1) / n) atTop (𝓝 0) := by
        have e1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
        have e2 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
        have e3 := (e1.const_mul 2).add e2
        simp only [mul_zero, add_zero] at e3
        refine e3.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp only [Function.comp_apply, pow_one, one_mul, add_zero]
        ring
      obtain ⟨n, hn2, hn1⟩ :=
        ((hlog.eventually (gt_mem_nhds (show (0 : ℝ) < -a / 2 by linarith))).and
          (eventually_ge_atTop 1)).exists
      have hk : Tendsto (fun k : ℕ => Real.log (((k : ℝ) + 1 - n) / k)) atTop (𝓝 0) := by
        have e1 : Tendsto (fun k : ℕ => (1 : ℝ) + (1 - n) / k) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
        rw [add_zero] at e1
        have e2 := e1.log one_ne_zero
        rw [Real.log_one] at e2
        refine e2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
        congr 1
        field_simp
        ring
      filter_upwards [hk.eventually (lt_mem_nhds (show a / 2 < 0 by linarith)),
        eventually_ge_atTop n] with k hk1 hk2
      have := hlow n k hn1 hk2
      linarith
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact lt_of_le_of_lt (hup k hk) hc
  have h1 := (Real.continuous_exp.tendsto 0).comp hx0
  rw [Real.exp_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (hxeq k hk).symm

theorem main_proof : ∃ L : ℕ → ℝ,
    (∀ k : ℕ, 1 ≤ k →
      Tendsto (fun N : ℕ => (A N k : ℝ) ^ ((1 : ℝ) / N)) atTop (𝓝 (L k))) ∧
    Tendsto (fun k : ℕ => L k / (k * Real.exp 1)) atTop (𝓝 1) :=
  ⟨Lim, fun _ hk => tendsto_A hk, tendsto_ratio⟩

end PartF

end OMA.S_oeis_a255517

theorem OMA.solution : type_of% @OMA.S_oeis_a255517.main := OMA.S_oeis_a255517.main_proof
