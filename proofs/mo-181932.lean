import OMAStatements.S_mo_181932
import Mathlib

-- Credit: @mjkang-estrella

namespace OMA.S_mo_181932

open scoped commutatorElement

section Conjugation

variable {G : Type*} [Group G]

abbrev conjugate (g x : G) : G := MulAut.conj g x

theorem conjugate_prod (g h x : G) :
    conjugate (g * h) x = conjugate g (conjugate h x) := by
  simp only [MulAut.conj_apply, mul_inv_rev]
  group

theorem conjugate_one_left (x : G) : conjugate 1 x = x := by
  simp [MulAut.conj_apply]

theorem undo_conjugate (g x : G) : conjugate g⁻¹ (conjugate g x) = x := by
  rw [← conjugate_prod, inv_mul_cancel, conjugate_one_left]

theorem conjugate_undo (g x : G) : conjugate g (conjugate g⁻¹ x) = x := by
  rw [← conjugate_prod, mul_inv_cancel, conjugate_one_left]

theorem conjugate_fixed {g x : G} (h : Commute g x) : conjugate g x = x := by
  exact h.mul_inv_cancel

theorem map_conjugate {H : Type*} [Group H] (f : G →* H) (g x : G) :
    f (conjugate g x) = conjugate (f g) (f x) := by
  simp only [MulAut.conj_apply, map_mul, map_inv]

theorem conjugate_conjugate (g h x : G) :
    conjugate g (conjugate h x) = conjugate (conjugate g h) (conjugate g x) :=
  map_conjugate (MulAut.conj g).toMonoidHom h x

theorem conjugate_inv (g x : G) : conjugate g x⁻¹ = (conjugate g x)⁻¹ :=
  map_inv (MulAut.conj g) x

theorem conjugate_mul (g x y : G) : conjugate g (x * y) = conjugate g x * conjugate g y :=
  map_mul (MulAut.conj g) x y

theorem conjugate_pow (g x : G) (m : ℕ) : conjugate g (x ^ m) = conjugate g x ^ m :=
  map_pow (MulAut.conj g) x m

theorem adjacent_pow_actions {a b : G} (h : a * b * a = b * a * b) :
    conjugate a (conjugate b (a ^ 2)) = b ^ 2 ∧
      conjugate a (b ^ 2) = conjugate (b ^ 2)⁻¹ (conjugate b (a ^ 2)) := by
  have h₁ : conjugate (a * b) a = b := by
    simp only [MulAut.conj_apply, h]
    group
  have h₂ : conjugate a b = conjugate b⁻¹ a := by
    calc
      conjugate a b = b⁻¹ * (b * a * b) * a⁻¹ := by simp [MulAut.conj_apply, ← mul_assoc]
      _ = conjugate b⁻¹ a := by rw [← h]; simp [MulAut.conj_apply, mul_assoc]
  constructor
  · rw [← conjugate_prod, conjugate_pow, h₁]
  · rw [conjugate_pow a b, h₂, ← conjugate_pow b⁻¹ a, ← conjugate_prod]
    congr 1
    group

end Conjugation

theorem sigma_eq_of_lt {n i : ℕ} (hi : i < n - 1) :
    sigma n i = PresentedGroup.of ⟨i, hi⟩ := dif_pos hi

theorem sigma_braid {n s : ℕ} (h : s + 1 < n - 1) :
    sigma n s * sigma n (s + 1) * sigma n s =
      sigma n (s + 1) * sigma n s * sigma n (s + 1) := by
  let i : Fin (n - 1) := ⟨s, by omega⟩
  let j : Fin (n - 1) := ⟨s + 1, h⟩
  rw [sigma_eq_of_lt i.isLt, sigma_eq_of_lt j.isLt]
  have hr : (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ artinRelations n :=
    ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩
  simpa only [PresentedGroup.of, map_mul] using PresentedGroup.mk_eq_mk_of_mul_inv_mem hr

theorem sigma_commute {n s t : ℕ} (h : s + 1 < t ∨ t + 1 < s) :
    Commute (sigma n s) (sigma n t) := by
  have ordered : ∀ i j, i + 1 < j → Commute (sigma n i) (sigma n j) := by
    intro i j hij
    by_cases hj : j < n - 1
    · have hi : i < n - 1 := by omega
      rw [sigma_eq_of_lt hi, sigma_eq_of_lt hj]
      have hr : (FreeGroup.of ⟨i, hi⟩ * FreeGroup.of ⟨j, hj⟩) *
          (FreeGroup.of ⟨j, hj⟩ * FreeGroup.of ⟨i, hi⟩)⁻¹ ∈ artinRelations n :=
        ⟨⟨i, hi⟩, ⟨j, hj⟩, Or.inr ⟨hij, rfl⟩⟩
      exact (by simpa only [PresentedGroup.of, map_mul] using PresentedGroup.mk_eq_mk_of_mul_inv_mem hr :
        PresentedGroup.of ⟨i, hi⟩ * PresentedGroup.of ⟨j, hj⟩ =
          PresentedGroup.of (rels := artinRelations n) ⟨j, hj⟩ * PresentedGroup.of ⟨i, hi⟩)
    · simp [sigma, hj]
  exact h.elim (ordered s t) (fun hts => (ordered t s hts).symm)

@[simp] theorem pureWord_adjacent (n i : ℕ) : pureWord n i (i + 1) = sigma n i ^ 2 := by
  simp [pureWord]

theorem pureWord_succ {n i k : ℕ} (h : i < k) :
    pureWord n i (k + 1) = conjugate (sigma n k) (pureWord n i k) := by
  simp [pureWord, show k ≠ i by omega, MulAut.conj_apply]

theorem sigma_commute_word {n s i k : ℕ} (h : k < s) :
    Commute (sigma n s) (pureWord n i k) := by
  induction k with
  | zero => simp [pureWord]
  | succ k ih =>
    have hfar : Commute (sigma n s) (sigma n k) := sigma_commute (Or.inr (by omega))
    by_cases hk : k = i
    · subst i
      simpa [pureWord] using hfar.pow_right 2
    · simpa [pureWord, hk] using (hfar.mul_right (ih (by omega))).mul_right hfar.inv_right

theorem sigma_on_column {n s i k : ℕ} (hk : k < n) (hi : i < k) (hs : s + 1 < k) :
    conjugate (sigma n s) (pureWord n i k) =
      if i = s then pureWord n (s + 1) k
      else if i = s + 1 then conjugate (pureWord n (s + 1) k)⁻¹ (pureWord n s k)
      else pureWord n i k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hsk : s + 1 = k
    · subst k
      have hb : sigma n s * sigma n (s + 1) * sigma n s =
          sigma n (s + 1) * sigma n s * sigma n (s + 1) := sigma_braid (by omega)
      by_cases his : i = s
      · subst i
        rw [if_pos rfl, pureWord_succ (by omega : s < s + 1), pureWord_adjacent, pureWord_adjacent]
        exact (adjacent_pow_actions hb).1
      · rw [if_neg his]
        by_cases hi' : i = s + 1
        · subst i
          rw [if_pos rfl, pureWord_adjacent, pureWord_succ (by omega : s < s + 1), pureWord_adjacent]
          exact (adjacent_pow_actions hb).2
        · rw [if_neg hi', pureWord_succ (by omega : i < s + 1), pureWord_succ (by omega : i < s)]
          simp only [← conjugate_prod, ← mul_assoc]
          rw [hb, mul_assoc, conjugate_prod (sigma n (s + 1)), conjugate_prod]
          rw [conjugate_fixed (sigma_commute_word (by omega : s < s + 1))]
          rw [conjugate_prod]
    · have hh : s + 1 < k := by omega
      have hc : Commute (sigma n s) (sigma n k) := sigma_commute (Or.inl hh)
      by_cases hik : i = k
      · subst i
        rw [if_neg (by omega : k ≠ s), if_neg (by omega : k ≠ s + 1), pureWord_adjacent]
        exact conjugate_fixed (hc.pow_right 2)
      · rw [pureWord_succ (by omega : i < k), ← conjugate_prod, hc.eq, conjugate_prod,
          ih (by omega) (by omega) hh]
        split_ifs with his his'
        · exact (pureWord_succ hh).symm
        · rw [pureWord_succ hh, pureWord_succ (by omega : s < k)]
          rw [conjugate_conjugate, conjugate_inv]
        · rfl

theorem sigma_at_column_end {n i s : ℕ} (hi : i < s) :
    conjugate (sigma n s) (pureWord n i (s + 1)) =
      conjugate (pureWord n s (s + 1)) (pureWord n i s) := by
  rw [pureWord_succ hi, ← conjugate_prod, pureWord_adjacent, pow_two]

theorem sigma_at_adjacent_word (n s : ℕ) :
    conjugate (sigma n s) (pureWord n s (s + 1)) = pureWord n s (s + 1) := by
  rw [pureWord_adjacent]
  exact conjugate_fixed ((Commute.refl _).pow_right 2)

end OMA.S_mo_181932

namespace OMA.S_mo_181932

open scoped commutatorElement

theorem inverse_hurwitz {G : Type*} [Group G] {s u v : G}
    (hu : conjugate s u = v) (hv : conjugate s v = conjugate v⁻¹ u) :
    conjugate (s ^ 2)⁻¹ u = conjugate (u * v) u ∧
      conjugate (s ^ 2)⁻¹ v = conjugate (u * v) v := by
  have hu' : conjugate s⁻¹ v = u := by rw [← hu, undo_conjugate]
  have hv' : conjugate s⁻¹ u = conjugate u v := by
    apply (MulAut.conj s).injective
    change conjugate s (conjugate s⁻¹ u) = conjugate s (conjugate u v)
    rw [conjugate_undo, conjugate_conjugate, hu, hv, conjugate_undo]
  have twice (z : G) :
      conjugate (s ^ 2)⁻¹ z = conjugate s⁻¹ (conjugate s⁻¹ z) := by
    rw [pow_two, mul_inv_rev, conjugate_prod]
  constructor
  · rw [twice, hv', conjugate_conjugate s⁻¹ u v, hv', hu']
    simp only [MulAut.conj_apply]
    group
  · rw [twice, hu', hv', conjugate_prod]
    simp [MulAut.conj_apply, mul_assoc]

theorem sigma_on_column_first {n s k : ℕ} (hk : k < n) (hs : s + 1 < k) :
    conjugate (sigma n s) (pureWord n s k) = pureWord n (s + 1) k := by
  rw [sigma_on_column hk (by omega) hs, if_pos rfl]

theorem sigma_on_column_second {n s k : ℕ} (hk : k < n) (hs : s + 1 < k) :
    conjugate (sigma n s) (pureWord n (s + 1) k) =
      conjugate (pureWord n (s + 1) k)⁻¹ (pureWord n s k) := by
  rw [sigma_on_column hk hs hs, if_neg (by omega : s + 1 ≠ s), if_pos rfl]

theorem sigma_on_column_other {n s i k : ℕ} (hk : k < n) (hi : i < k) (hs : s + 1 < k)
    (h₁ : i ≠ s) (h₂ : i ≠ s + 1) :
    conjugate (sigma n s) (pureWord n i k) = pureWord n i k := by
  rw [sigma_on_column hk hi hs, if_neg h₁, if_neg h₂]

theorem conjugate_conjugate_swap {G : Type*} [Group G] (s g z : G) :
    conjugate (conjugate s g)⁻¹ (conjugate s z) = conjugate s (conjugate g⁻¹ z) := by
  rw [conjugate_conjugate s g⁻¹ z, conjugate_inv]

theorem conjugate_commutator {G : Type*} [Group G] (g a b : G) :
    conjugate g ⁅a, b⁆ = ⁅conjugate g a, conjugate g b⁆ :=
  map_commutatorElement (MulAut.conj g).toMonoidHom a b

theorem commutator_conjugates {G : Type*} [Group G] (x a z : G) :
    conjugate (conjugate (x * a) a) (conjugate a⁻¹ z) = conjugate ⁅x, a⁆ z := by
  simp only [MulAut.conj_apply, commutatorElement_def]
  group

def actionConjugator {G : Type*} [Group G] (x : ℕ → G) (i t j : ℕ) : G :=
  if j = i ∨ j = t then x i * x t
  else if i < j ∧ j < t then ⁅x i, x t⁆
  else 1

/-- The action of a lower-column generator on a higher column. The induction moves
the upper endpoint of the lower generator by one adjacent Hurwitz action. -/
theorem pureWord_inverse_action {n i t k j : ℕ} (hk : k < n) (hit : i < t)
    (htk : t < k) (hj : j < k) :
    conjugate (pureWord n i t)⁻¹ (pureWord n j k) =
      conjugate (actionConjugator (fun j => pureWord n j k) i t j) (pureWord n j k) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    by_cases ht : i = t
    · subst t
      rw [pureWord_adjacent]
      have hu := sigma_on_column_first hk htk
      have hv := sigma_on_column_second hk htk
      have hor := inverse_hurwitz hu hv
      by_cases hji : j = i
      · subst j
        simpa [actionConjugator] using hor.1
      · by_cases hjt : j = i + 1
        · subst j
          simpa [actionConjugator] using hor.2
        · have hfix := sigma_on_column_other hk hj htk hji hjt
          have hinv : conjugate (sigma n i)⁻¹ (pureWord n j k) = pureWord n j k := by
            nth_rewrite 1 [← hfix]
            exact undo_conjugate _ _
          rw [actionConjugator, if_neg (by omega), if_neg (by omega), conjugate_one_left,
            pow_two, mul_inv_rev, conjugate_prod, hinv, hinv]
    · have hi' : i < t := by omega
      have ht' : t < k := by omega
      have move (z : Braid n) :
          conjugate (pureWord n i (t + 1))⁻¹ (conjugate (sigma n t) z) =
            conjugate (sigma n t) (conjugate (pureWord n i t)⁻¹ z) := by
        rw [pureWord_succ hi', conjugate_conjugate_swap]
      have xi := sigma_on_column_other hk (show i < k by omega) htk
        (show i ≠ t by omega) (show i ≠ t + 1 by omega)
      have xt := sigma_on_column_first hk htk
      have xt' := sigma_on_column_second hk htk
      have hnext :
          conjugate (pureWord n i (t + 1))⁻¹ (pureWord n (t + 1) k) =
            conjugate (pureWord n i k * pureWord n (t + 1) k) (pureWord n (t + 1) k) := by
        calc
          _ = conjugate (pureWord n i (t + 1))⁻¹ (conjugate (sigma n t) (pureWord n t k)) := by rw [xt]
          _ = _ := by
            rw [move, ih hi' ht' ht', actionConjugator, if_pos (Or.inr rfl),
              conjugate_conjugate, conjugate_mul, xi, xt]
      by_cases hjt : j = t + 1
      · subst j
        simpa [actionConjugator] using hnext
      · by_cases hjt' : j = t
        · subst j
          have hfix := ih hi' ht' htk
          rw [actionConjugator, if_neg (by omega), if_neg (by omega),
            conjugate_one_left] at hfix
          have he := move (pureWord n (t + 1) k)
          rw [hfix, xt', conjugate_conjugate, conjugate_inv, hnext] at he
          rw [actionConjugator, if_neg (by omega), if_pos (by omega)]
          rw [← commutator_conjugates (pureWord n i k) (pureWord n (t + 1) k)]
          rw [← he, conjugate_undo]
        · have xj := sigma_on_column_other hk hj htk hjt' hjt
          calc
            _ = conjugate (pureWord n i (t + 1))⁻¹ (conjugate (sigma n t) (pureWord n j k)) := by rw [xj]
            _ = _ := by
              rw [move, ih hi' ht' hj, conjugate_conjugate, xj]
              congr 1
              unfold actionConjugator
              by_cases hji : j = i
              · simp only [hji, true_or, if_true, conjugate_mul, xi, xt]
              · have hiff : (i < j ∧ j < t + 1) ↔ (i < j ∧ j < t) := by omega
                simp only [hji, hjt, hjt', or_self, if_false, hiff]
                split_ifs
                · rw [conjugate_commutator, xi, xt]
                · exact (MulAut.conj (sigma n t)).map_one

end OMA.S_mo_181932

namespace OMA.S_mo_181932

open scoped commutatorElement Pointwise
open Subgroup

section RelativeNormal

variable {G H : Type*} [Group G] [Group H]

/-- The subgroup generated by the conjugates of an element under a specified subgroup. -/
def relativeNormal (L : Subgroup G) (x : G) : Subgroup G :=
  closure (Set.range fun l : L => conjugate (l : G) x)

theorem conjugate_mem_relativeNormal {L : Subgroup G} (x : G) {l : G} (hl : l ∈ L) :
    conjugate l x ∈ relativeNormal L x :=
  subset_closure ⟨⟨l, hl⟩, rfl⟩

theorem mem_relativeNormal (L : Subgroup G) (x : G) : x ∈ relativeNormal L x := by
  simpa only [conjugate_one_left] using conjugate_mem_relativeNormal x L.one_mem

theorem relativeNormal_le {L : Subgroup G} {x : G} (hx : x ∈ L) : relativeNormal L x ≤ L :=
  closure_le _ |>.2 (by rintro _ ⟨l, rfl⟩; exact L.mul_mem (L.mul_mem l.property hx) (L.inv_mem l.property))

theorem map_relativeNormal (f : G →* H) (L : Subgroup G) (x : G) :
    (relativeNormal L x).map f = relativeNormal (L.map f) (f x) := by
  unfold relativeNormal
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨⟨f l, ⟨l, l.property, rfl⟩⟩, (map_conjugate f l x).symm⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := ha
    exact ⟨_, ⟨⟨l, hl⟩, rfl⟩, map_conjugate f l x⟩

theorem relativeNormal_conjugate {L : Subgroup G} (x : G) {g : G} (hg : g ∈ L) :
    relativeNormal L (conjugate g x) = relativeNormal L x := by
  unfold relativeNormal
  congr 1
  ext y
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨⟨(l : G) * g, L.mul_mem l.property hg⟩, conjugate_prod _ _ _⟩
  · rintro ⟨l, rfl⟩
    refine ⟨⟨(l : G) * g⁻¹, L.mul_mem l.property (L.inv_mem hg)⟩, ?_⟩
    change conjugate ((l : G) * g⁻¹) (conjugate g x) = conjugate (l : G) x
    rw [conjugate_prod, undo_conjugate]

theorem normalizes_relativeNormal {L : Subgroup G} {x g w : G}
    (hg : g ∈ normalizer L) (hw : w ∈ L) (he : conjugate g x = conjugate w x) :
    g ∈ normalizer (relativeNormal L x) := by
  rw [mem_normalizer_iff_map_conj_eq] at hg ⊢
  rw [map_relativeNormal, hg]
  change relativeNormal L (conjugate g x) = relativeNormal L x
  rw [he, relativeNormal_conjugate x hw]

theorem le_normalizer_relativeNormal (L : Subgroup G) (x : G) :
    L ≤ normalizer (relativeNormal L x) :=
  fun _g hg => normalizes_relativeNormal (L.le_normalizer hg) hg rfl

theorem conj_mem_of_mem_normalizer {L : Subgroup G} {g x : G}
    (hg : g ∈ normalizer L) (hx : x ∈ L) : conjugate g x ∈ L :=
  (mem_normalizer_iff.mp hg x).mp hx

theorem relativeNormal_abelian {L : Subgroup G} {x : G}
    (h : ∀ g ∈ L, Commute x (conjugate g x)) :
    relativeNormal L x ≤ centralizer (relativeNormal L x : Set G) := by
  unfold relativeNormal
  rw [centralizer_closure, closure_le]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  have hc := (h ((b : G)⁻¹ * a) (L.mul_mem (L.inv_mem b.property) a.property)).conj b
  change Commute (conjugate (b : G) x) (conjugate (b : G) (conjugate ((b : G)⁻¹ * a) x)) at hc
  rw [← conjugate_prod, ← mul_assoc, mul_inv_cancel, one_mul] at hc
  exact hc.eq

theorem self_commutes_of_abelian {L : Subgroup G} (hL : L ≤ centralizer (L : Set G))
    {a b : G} (ha : a ∈ L) (hb : b ∈ L) : Commute a b :=
  hL hb a ha

theorem conj_mem_closure {g : G} {S : Set G} (h : ∀ x ∈ S, conjugate g x ∈ closure S)
    {x : G} (hx : x ∈ closure S) : conjugate g x ∈ closure S :=
  (closure_le (K := (closure S).comap (MulAut.conj g).toMonoidHom)).mpr h hx

theorem normalizes_closure_of_generators {g : G} {S : Set G}
    (hp : ∀ x ∈ S, conjugate g x ∈ closure S)
    (hm : ∀ x ∈ S, conjugate g⁻¹ x ∈ closure S) : g ∈ normalizer (closure S) := by
  refine mem_normalizer_iff.mpr fun x => ⟨conj_mem_closure hp, fun hx => ?_⟩
  have this := conj_mem_closure hm hx
  change conjugate g⁻¹ (conjugate g x) ∈ closure S at this
  rwa [undo_conjugate] at this

theorem normalizes_commutator {I A : Subgroup G} {g : G}
    (hi : g ∈ normalizer I) (ha : g ∈ normalizer A) : g ∈ normalizer (↑(⁅I, A⁆ : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq] at hi ha ⊢
  rw [map_commutator, hi, ha]

theorem commutator_eq_conj_mul_inv (g x : G) : ⁅g, x⁆ = conjugate g x * x⁻¹ := rfl

theorem conjugate_eq_commutator_mul (g x : G) : conjugate g x = ⁅g, x⁆ * x :=
  conj_eq_commutatorElement_mul

theorem commutator_mem_closure {y : G} {S : Set G} {D : Subgroup G}
    (hn : closure S ≤ normalizer D) (h : ∀ x ∈ S, ⁅y, x⁆ ∈ D) {x : G}
    (hx : x ∈ closure S) : ⁅y, x⁆ ∈ D := by
  induction hx using closure_induction with
  | mem x hx => exact h x hx
  | one => rw [commutatorElement_one_right]; exact D.one_mem
  | mul a b ha _ hya hyb =>
    rw [commutatorElement_mul_right_eq_mul_conj]
    simpa only [MulAut.conj_apply, mul_assoc] using
      D.mul_mem hya (conj_mem_of_mem_normalizer (hn ha) hyb)
  | inv a ha hya =>
    rw [commutatorElement_inv_right, ← commutatorElement_inv]
    simpa only [MulAut.conj_apply, inv_inv] using
      conj_mem_of_mem_normalizer (hn ((closure S).inv_mem ha)) (D.inv_mem hya)

theorem commutator_mul_left_of_commutes {a u v : G} (hu : Commute a u) (hv : Commute a v) :
    ⁅a * u, v⁆ = ⁅u, v⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_commute.mpr hv,
    mul_one, ← MulAut.conj_apply]
  exact conjugate_fixed (hu.mul_right hv |>.mul_right hu.inv_right |>.mul_right hv.inv_right)

theorem commutator_mul_right_of_commutes {b u v : G} (hu : Commute b u) (hv : Commute b v) :
    ⁅u, b * v⁆ = ⁅u, v⁆ := by
  apply inv_injective
  rw [commutatorElement_inv, commutatorElement_inv, commutator_mul_left_of_commutes hv hu]

end RelativeNormal

section Boundary

variable {G : Type*} [Group G]

/-- Adjoining the last generator of the upper column preserves self-commutation
of each lower-column generator. The error terms lie in the commutator subgroup
of two abelian relative normal closures. -/
theorem boundary_commutes {L V : Subgroup G} {x a y h : G}
    (hx : x ∈ L) (ha : a ∈ L) (hy : y ∈ V)
    (hVI : V ≤ normalizer (relativeNormal L x)) (hVA : V ≤ normalizer (relativeNormal L a))
    (hI : relativeNormal L x ≤ centralizer (relativeNormal L x : Set G))
    (hA : relativeNormal L a ≤ centralizer (relativeNormal L a : Set G))
    (hyi : ∀ l ∈ L, ⁅y⁻¹, l⁆ ∈ relativeNormal L x)
    (hya : ∀ l ∈ L, ⁅y⁻¹, l⁆ ∈ relativeNormal L a)
    (hyax : conjugate y⁻¹ a = conjugate (x * a) a)
    (hyv : ∀ v ∈ V, Commute y (conjugate v y))
    (hh : h ∈ relativeNormal L a ⊔ V) :
    Commute y (conjugate h y) ∧ Commute a (conjugate h a) := by
  let I := relativeNormal L x
  let A := relativeNormal L a
  let D := ⁅I, A⁆
  have hLI : L ≤ normalizer I := le_normalizer_relativeNormal L x
  have hLA : L ≤ normalizer A := le_normalizer_relativeNormal L a
  have hIL : I ≤ L := relativeNormal_le hx
  have hAL : A ≤ L := relativeNormal_le ha
  have hDA : D ≤ A := le_normalizer_iff_commutator_le_right.mp (hIL.trans hLA)
  have hDI : D ≤ I := le_normalizer_iff_commutator_le_left.mp (hAL.trans hLI)
  have hVD : V ≤ normalizer D := fun _ hb => normalizes_commutator (hVI hb) (hVA hb)
  have hAt : a ∈ A := mem_relativeNormal L a
  -- Replacing either input in the commutator changes it by an element
  -- of the intersection of the two abelian subgroups.
  have hfix : y ∈ centralizer (D : Set G) := by
    have hinv : y⁻¹ ∈ centralizer (D : Set G) := by
      suffices hfix' : D ≤ (MulAut.conj y⁻¹).toMonoidHom.eqLocus (MonoidHom.id G) by
        exact fun d hd => ((commutatorElement_eq_one_iff_commute.mp
          (show ⁅y⁻¹, d⁆ = 1 from by
            rw [commutator_eq_conj_mul_inv, show conjugate y⁻¹ d = d from hfix' hd, mul_inv_cancel])).symm).eq
      apply commutator_le.mpr
      intro u hu v hv
      change conjugate y⁻¹ ⁅u, v⁆ = ⁅u, v⁆
      let p := ⁅y⁻¹, u⁆
      let q := ⁅y⁻¹, v⁆
      have hpu : conjugate y⁻¹ u = p * u := conjugate_eq_commutator_mul _ _
      have hqv : conjugate y⁻¹ v = q * v := conjugate_eq_commutator_mul _ _
      have hpI : p ∈ I := hyi u (hIL hu)
      have hpA : p ∈ A := hya u (hIL hu)
      have hqI : q ∈ I := hyi v (hAL hv)
      have hqA : q ∈ A := hya v (hAL hv)
      rw [conjugate_commutator, hpu, hqv, commutator_mul_left_of_commutes
        (self_commutes_of_abelian hI hpI hu)
        (self_commutes_of_abelian hA hpA (A.mul_mem hqA hv)),
        commutator_mul_right_of_commutes (self_commutes_of_abelian hI hqI hu)
          (self_commutes_of_abelian hA hqA hv)]
    exact (centralizer (D : Set G)).inv_mem_iff.mp hinv
  -- On a conjugate of a, the action of y⁻¹ on the conjugating element
  -- contributes an element of A, which acts trivially on A.
  have hyA_inv : ∀ b ∈ A, ⁅y⁻¹, b⁆ ∈ D := by
    have hAD : A ≤ normalizer D := le_normalizer_iff.mpr fun b hb d hd => by
      change conjugate b d ∈ D
      rw [conjugate_fixed (self_commutes_of_abelian hA hb (hDA hd))]
      exact hd
    apply fun b hb => commutator_mem_closure hAD ?_ hb
    rintro _ ⟨l, rfl⟩
    have hlx := conjugate_mem_relativeNormal x l.property
    have hla := conjugate_mem_relativeNormal a l.property
    have hd : ⁅y⁻¹, (l : G)⁆ ∈ A := hya l l.property
    have hax : conjugate y⁻¹ a = conjugate x a := by
      rw [hyax, conjugate_prod, conjugate_fixed (Commute.refl a)]
    have hLxa := conj_mem_of_mem_normalizer (hLA hx) hAt
    have he : conjugate y⁻¹ (conjugate (l : G) a) =
        conjugate (conjugate (l : G) x) (conjugate (l : G) a) := by
      rw [conjugate_conjugate, hax, conjugate_eq_commutator_mul y⁻¹ (l : G), conjugate_prod,
        conjugate_fixed (self_commutes_of_abelian hA hd
          (conj_mem_of_mem_normalizer (hLA l.property) hLxa))]
      exact conjugate_conjugate (l : G) x a
    rw [commutator_eq_conj_mul_inv, he, ← commutator_eq_conj_mul_inv]
    exact commutator_mem_commutator hlx hla
  have hyA : ∀ b ∈ A, ⁅y, b⁆ ∈ D := by
    intro b hb
    have hd := conj_mem_of_mem_normalizer (hVD hy) (D.inv_mem (hyA_inv b hb))
    rw [commutatorElement_inv, commutatorElement_inv_right] at hd
    have he : conjugate y (y⁻¹ * ⁅y, b⁆ * y) = ⁅y, b⁆ := by
      simp only [MulAut.conj_apply]
      group
    rwa [he] at hd
  have hvA : ∀ v ∈ V, ∀ b ∈ A, ⁅conjugate v y, b⁆ ∈ D := by
    intro v hv b hb
    have hmem := conj_mem_of_mem_normalizer (hVD hv)
      (hyA _ (conj_mem_of_mem_normalizer (hVA (V.inv_mem hv)) hb))
    rwa [conjugate_commutator, conjugate_undo] at hmem
  have hh' : h ∈ (A : Set G) * (V : Set G) := by
    rw [← coe_mul_of_right_le_normalizer_left A V hVA]
    exact hh
  obtain ⟨b, hb, v, hv, rfl⟩ := hh'
  rw [conjugate_prod, conjugate_prod]
  constructor
  · have hd := D.inv_mem (hvA v hv b hb)
    rw [commutatorElement_inv] at hd
    rw [conjugate_eq_commutator_mul b]
    exact (show Commute y ⁅b, conjugate v y⁆ from (hfix _ hd).symm).mul_right (hyv v hv)
  · exact self_commutes_of_abelian hA hAt
      (conj_mem_of_mem_normalizer (A.le_normalizer hb) (conj_mem_of_mem_normalizer (hVA hv) hAt))

end Boundary

end OMA.S_mo_181932

namespace OMA.S_mo_181932

open scoped commutatorElement
open Subgroup

section ColumnAction

variable {G H : Type*} [Group G] [Group H]

theorem map_actionConjugator (f : G →* H) (x : ℕ → G) (i t j : ℕ) :
    f (actionConjugator x i t j) = actionConjugator (fun j => f (x j)) i t j := by
  unfold actionConjugator
  split_ifs
  · exact map_mul f _ _
  · exact map_commutatorElement f _ _
  · exact map_one f

/-- The column spanned by the first k members of a family. -/
def familyColumn (x : ℕ → G) (k : ℕ) : Subgroup G := closure (Set.range fun j : Fin k => x j)

theorem mem_familyColumn (x : ℕ → G) {j k : ℕ} (hj : j < k) :
    x j ∈ familyColumn x k := subset_closure ⟨⟨j, hj⟩, rfl⟩

theorem actionConjugator_mem (x : ℕ → G) {i t k : ℕ} (hi : i < k) (ht : t < k) (j : ℕ) :
    actionConjugator x i t j ∈ familyColumn x k := by
  have hx := mem_familyColumn x hi
  have ha := mem_familyColumn x ht
  unfold actionConjugator
  split_ifs
  · exact mul_mem hx ha
  · exact mul_mem (conj_mem_of_mem_normalizer ((familyColumn x k).le_normalizer hx) ha) (inv_mem ha)
  · exact one_mem _

theorem conjugate_prod_pair_right (x a : G) : conjugate (x * a) a = conjugate x a := by
  rw [conjugate_prod, conjugate_fixed (Commute.refl a)]

theorem normalizes_familyColumn {x : ℕ → G} {i t k : ℕ} {y : G} (hit : i < t) (ht : t < k)
    (h : ∀ j < k, conjugate y⁻¹ (x j) = conjugate (actionConjugator x i t j) (x j)) :
    y ∈ normalizer (familyColumn x k) := by
  let L := familyColumn x k
  let p := x i * x t
  let c := ⁅x i, x t⁆
  have hi : i < k := hit.trans ht
  have hxi := h i hi
  have hxt := h t ht
  simp only [actionConjugator, true_or, if_true, or_true] at hxi hxt
  have hp : conjugate y⁻¹ p = p := by
    change conjugate y⁻¹ (x i * x t) = x i * x t
    rw [conjugate_mul, hxi, hxt, ← conjugate_mul, conjugate_fixed (Commute.refl (x i * x t))]
  have hc : conjugate y⁻¹ c = conjugate p c := by
    change conjugate y⁻¹ ⁅x i, x t⁆ = conjugate p ⁅x i, x t⁆
    rw [conjugate_commutator, hxi, hxt, ← conjugate_commutator]
  have hpL : p ∈ L := L.mul_mem (mem_familyColumn x hi) (mem_familyColumn x ht)
  have hcL : c ∈ L := L.mul_mem (conj_mem_of_mem_normalizer
    (L.le_normalizer (mem_familyColumn x hi)) (mem_familyColumn x ht))
    (L.inv_mem (mem_familyColumn x ht))
  have hpre (j : ℕ) : ∃ w ∈ L, conjugate y⁻¹ w = actionConjugator x i t j := by
    unfold actionConjugator
    split_ifs
    · exact ⟨p, hpL, hp⟩
    · refine ⟨conjugate p⁻¹ c, conj_mem_of_mem_normalizer (L.le_normalizer (L.inv_mem hpL)) hcL, ?_⟩
      rw [conjugate_conjugate, conjugate_inv, hp, hc, undo_conjugate]
    · exact ⟨1, L.one_mem, map_one (MulAut.conj y⁻¹)⟩
  apply normalizes_closure_of_generators
  · rintro _ ⟨j, rfl⟩
    obtain ⟨w, hw, he⟩ := hpre j
    have he' : conjugate y⁻¹ (conjugate w⁻¹ (x j)) = x j := by
      rw [conjugate_conjugate, conjugate_inv, he, h j j.isLt, undo_conjugate]
    change conjugate y (x j) ∈ L
    rw [← he', conjugate_undo]
    exact conj_mem_of_mem_normalizer (L.le_normalizer (L.inv_mem hw)) (mem_familyColumn x j.isLt)
  · rintro _ ⟨j, rfl⟩
    rw [h j j.isLt]
    exact conj_mem_of_mem_normalizer (L.le_normalizer (actionConjugator_mem x hi ht j))
      (mem_familyColumn x j.isLt)

theorem pureAction_commutator_mem {x : ℕ → G} {i t k : ℕ} {y : G}
    (hit : i < t) (ht : t < k)
    (h : ∀ j < k, conjugate y⁻¹ (x j) = conjugate (actionConjugator x i t j) (x j))
    {l : G} (hl : l ∈ familyColumn x k) :
    ⁅y⁻¹, l⁆ ∈ relativeNormal (familyColumn x k) (x i) ⊓
      relativeNormal (familyColumn x k) (x t) := by
  let L := familyColumn x k
  let I := relativeNormal L (x i)
  let A := relativeNormal L (x t)
  have hiL : x i ∈ L := mem_familyColumn x (hit.trans ht)
  have htL : x t ∈ L := mem_familyColumn x ht
  have hni : L ≤ normalizer I := le_normalizer_relativeNormal L _
  have hna : L ≤ normalizer A := le_normalizer_relativeNormal L _
  have hni' : ⁅I, L⁆ ≤ I := le_normalizer_iff_commutator_le_left.mp hni
  have hna' : ⁅L, A⁆ ≤ A := le_normalizer_iff_commutator_le_right.mp hna
  have hcI : ⁅x i, x t⁆ ∈ I := hni' (commutator_mem_commutator (mem_relativeNormal L _) htL)
  have hcA : ⁅x i, x t⁆ ∈ A := hna' (commutator_mem_commutator hiL (mem_relativeNormal L _))
  have hj (j : Fin k) : ⁅y⁻¹, x j⁆ ∈ I ⊓ A := by
    rw [commutator_eq_conj_mul_inv, h j j.isLt, ← commutator_eq_conj_mul_inv]
    by_cases hji : (j : ℕ) = i
    · simp only [actionConjugator, hji, true_or, if_true]
      rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_self, mul_one,
        ← commutatorElement_inv]
      exact ⟨conj_mem_of_mem_normalizer (hni hiL) (I.inv_mem hcI),
        conj_mem_of_mem_normalizer (hna hiL) (A.inv_mem hcA)⟩
    · by_cases hjt : (j : ℕ) = t
      · simp only [actionConjugator, hjt, or_true, if_true]
        rw [commutator_eq_conj_mul_inv, conjugate_prod_pair_right, ← commutator_eq_conj_mul_inv]
        exact ⟨hcI, hcA⟩
      · simp only [actionConjugator, hji, hjt, or_self, if_false]
        split_ifs
        · exact ⟨hni' (commutator_mem_commutator hcI (mem_familyColumn x j.isLt)),
            le_normalizer_iff_commutator_le_left.mp hna
              (commutator_mem_commutator hcA (mem_familyColumn x j.isLt))⟩
        · rw [commutatorElement_one_left]
          exact (I ⊓ A).one_mem
  exact ⟨commutator_mem_closure hni (by rintro _ ⟨j, rfl⟩; exact (hj j).1) hl,
    commutator_mem_closure hna (by rintro _ ⟨j, rfl⟩; exact (hj j).2) hl⟩

end ColumnAction

end OMA.S_mo_181932

namespace OMA.S_mo_181932

open scoped commutatorElement
open Subgroup

abbrev PureReduced (n : ℕ) := PureBraid n ⧸ pureRestrictedKernel n

abbrev pureQuot (n : ℕ) : PureBraid n →* PureReduced n :=
  QuotientGroup.mk' (pureRestrictedKernel n)

abbrev reducedGenerator (n i k : ℕ) := pureQuot n (pureGenerator n i k)

abbrev reducedColumn (n k : ℕ) := familyColumn (fun i => reducedGenerator n i k) k

theorem map_familyColumn {G H : Type*} [Group G] [Group H]
    (f : G →* H) (x : ℕ → G) (k : ℕ) :
    (familyColumn x k).map f = familyColumn (fun i => f (x i)) k := by
  unfold familyColumn
  rw [MonoidHom.map_closure, ← Set.range_comp]
  rfl

theorem map_pure_column {G : Type*} [Group G] {n : ℕ} (f : PureBraid n →* G) (k : ℕ) :
    (column n k).map f = familyColumn (fun i => f (pureGenerator n i k)) k :=
  map_familyColumn f (fun i => pureGenerator n i k) k

theorem reducedColumn_eq_map (n k : ℕ) :
    reducedColumn n k = (column n k).map (pureQuot n) :=
  (map_pure_column (pureQuot n) k).symm

theorem pureGenerator_mem_column {n i k : ℕ} (h : i < k) :
    pureGenerator n i k ∈ column n k := mem_familyColumn (fun j => pureGenerator n j k) h

theorem column_relator_mem {n k i : ℕ} (hk : k < n) (hi : i < k) {g : PureBraid n}
    (hg : g ∈ column n k) :
    ⁅pureGenerator n i k, conjugate g (pureGenerator n i k)⁆ ∈ restrictedRelations n :=
  ⟨⟨k, hk⟩, ⟨i, hi⟩, ⟨g, hg⟩, rfl⟩

theorem map_restricted_commutes {G : Type*} [Group G] {n : ℕ} (f : PureBraid n →* G)
    (hf : ∀ r ∈ restrictedRelations n, f r = 1) {k i : ℕ} (hk : k < n) (hi : i < k)
    {g : G} (hg : g ∈ familyColumn (fun j => f (pureGenerator n j k)) k) :
    Commute (f (pureGenerator n i k)) (conjugate g (f (pureGenerator n i k))) := by
  rw [← map_pure_column] at hg
  obtain ⟨u, hu, rfl⟩ := hg
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [map_commutatorElement, map_conjugate] using
    hf _ (column_relator_mem hk hi hu)

theorem pureQuot_kills {n : ℕ} {r : PureBraid n} (hr : r ∈ restrictedRelations n) :
    pureQuot n r = 1 :=
  (QuotientGroup.eq_one_iff _).2 (subset_normalClosure hr)

theorem reduced_column_commutes {n k i : ℕ} (hk : k < n) (hi : i < k)
    {g : PureReduced n} (hg : g ∈ reducedColumn n k) :
    Commute (reducedGenerator n i k) (conjugate g (reducedGenerator n i k)) :=
  map_restricted_commutes (pureQuot n) (fun _ => pureQuot_kills) hk hi hg

theorem reduced_normal_abelian {n k i : ℕ} (hk : k < n) (hi : i < k) :
    let N := relativeNormal (reducedColumn n k) (reducedGenerator n i k)
    N ≤ centralizer (N : Set (PureReduced n)) :=
  relativeNormal_abelian (fun _ => reduced_column_commutes hk hi)

theorem reduced_pure_inverse_action {n i t k j : ℕ} (hk : k < n) (hit : i < t)
    (htk : t < k) (hj : j < k) :
    conjugate (reducedGenerator n i t)⁻¹ (reducedGenerator n j k) =
      conjugate (actionConjugator (fun z => reducedGenerator n z k) i t j)
        (reducedGenerator n j k) := by
  let x := fun z => pureGenerator n z k
  have he : conjugate (pureGenerator n i t)⁻¹ (x j) =
      conjugate (actionConjugator x i t j) (x j) := by
    apply Subtype.ext
    change (PureBraid n).subtype (conjugate (pureGenerator n i t)⁻¹ (x j)) =
      (PureBraid n).subtype (conjugate (actionConjugator x i t j) (x j))
    simp only [map_conjugate, map_inv, map_actionConjugator]
    exact pureWord_inverse_action hk hit htk hj
  simpa only [map_conjugate, map_inv, map_actionConjugator] using congrArg (pureQuot n) he

theorem reduced_lower_normalizes {n k t j : ℕ} (hk : k < n) (ht : t < k) (hj : j < k) :
    reducedColumn n t ≤ normalizer
      (relativeNormal (reducedColumn n k) (reducedGenerator n j k)) := by
  apply closure_le _ |>.mpr
  rintro _ ⟨i, rfl⟩
  change reducedGenerator n i t ∈ normalizer
    (relativeNormal (reducedColumn n k) (reducedGenerator n j k))
  let x := fun a => reducedGenerator n a k
  have hy : reducedGenerator n i t ∈ normalizer (reducedColumn n k) :=
    normalizes_familyColumn (x := x) i.isLt ht
    (fun _ => reduced_pure_inverse_action hk i.isLt ht)
  let M : Subgroup (PureReduced n) := normalizer (reducedColumn n k)
  have hy' : (reducedGenerator n i t)⁻¹ ∈ M := M.inv_mem hy
  have hn := normalizes_relativeNormal hy'
    (actionConjugator_mem x (i.isLt.trans ht) ht j)
    (reduced_pure_inverse_action hk i.isLt ht hj)
  exact inv_mem_iff.mp hn

def conjugatePure {n : ℕ} (b : Braid n) : PureBraid n →* PureBraid n :=
  ((MulAut.conj b).toMonoidHom.comp (PureBraid n).subtype).codRestrict _
    (fun x => (show (PureBraid n).Normal by infer_instance).conj_mem (x : Braid n) x.property b)

theorem conjugatePure_coe {n : ℕ} (b : Braid n) (x : PureBraid n) :
    ((conjugatePure b x : PureBraid n) : Braid n) = conjugate b (x : Braid n) := rfl

theorem conjugatePure_of_pure {n : ℕ} (u x : PureBraid n) :
    conjugatePure (u : Braid n) x = conjugate u x := rfl

theorem conjugatePure_at_end {n i s : ℕ} (hi : i < s) :
    conjugatePure (sigma n s) (pureGenerator n i (s + 1)) =
      conjugate (pureGenerator n s (s + 1)) (pureGenerator n i s) :=
  Subtype.ext (sigma_at_column_end hi)

theorem conjugatePure_at_adjacent (n s : ℕ) :
    conjugatePure (sigma n s) (pureGenerator n s (s + 1)) = pureGenerator n s (s + 1) :=
  Subtype.ext (sigma_at_adjacent_word n s)

theorem boundary_relator_stable {n s : ℕ} (hs : s + 1 < n) (i : Fin (s + 1))
    {g : PureBraid n} (hg : g ∈ column n (s + 1)) :
    let F := conjugatePure (sigma n s)
    Commute (pureQuot n (F (pureGenerator n i (s + 1))))
      (conjugate (pureQuot n (F g)) (pureQuot n (F (pureGenerator n i (s + 1))))) := by
  let x := fun j => reducedGenerator n j (s + 1)
  let L := reducedColumn n (s + 1)
  let V := reducedColumn n s
  let a := x s
  let A := relativeNormal L a
  let F := conjugatePure (sigma n s)
  let T := (MulAut.conj a⁻¹).toMonoidHom.comp ((pureQuot n).comp F)
  have hVA : V ≤ normalizer A := reduced_lower_normalizes hs (by omega) (by omega)
  have haL : a ∈ L := mem_familyColumn x (by omega)
  have haA : a ∈ A := mem_relativeNormal L a
  have hA := reduced_normal_abelian hs (by omega : s < s + 1)
  have hT_low {j : ℕ} (hj : j < s) : T (pureGenerator n j (s + 1)) = reducedGenerator n j s := by
    change conjugate a⁻¹ (pureQuot n (F (pureGenerator n j (s + 1)))) = _
    rw [conjugatePure_at_end hj, map_conjugate, undo_conjugate]
  have hT_last : T (pureGenerator n s (s + 1)) = a := by
    change conjugate a⁻¹ (pureQuot n (F (pureGenerator n s (s + 1)))) = _
    rw [conjugatePure_at_adjacent]
    exact conjugate_fixed (Commute.refl a).inv_left
  have hTg : T g ∈ A ⊔ V := by
    have hh : column n (s + 1) ≤ (A ⊔ V).comap T := by
      apply closure_le _ |>.mpr
      rintro _ ⟨j, rfl⟩
      change T (pureGenerator n j (s + 1)) ∈ A ⊔ V
      by_cases hj : (j : ℕ) = s
      · rw [hj, hT_last]
        exact (show A ≤ A ⊔ V from le_sup_left) haA
      · have hjlt : (j : ℕ) < s := by have := j.isLt; omega
        rw [hT_low hjlt]
        exact (show V ≤ A ⊔ V from le_sup_right) (mem_familyColumn (fun b => reducedGenerator n b s) hjlt)
    exact hh hg
  have hc : Commute (T (pureGenerator n i (s + 1)))
      (conjugate (T g) (T (pureGenerator n i (s + 1)))) := by
    by_cases hi : (i : ℕ) = s
    · rw [hi, hT_last]
      exact self_commutes_of_abelian hA haA
        (conj_mem_of_mem_normalizer (sup_le A.le_normalizer hVA hTg) haA)
    · have hil : (i : ℕ) < s := by have := i.isLt; omega
      rw [hT_low hil]
      let y := reducedGenerator n i s
      have hyV : y ∈ V := mem_familyColumn (fun j => reducedGenerator n j s) hil
      have hxL : x i ∈ L := mem_familyColumn x i.isLt
      have hact (j : ℕ) (hj : j < s + 1) :
          conjugate y⁻¹ (x j) = conjugate (actionConjugator x i s j) (x j) :=
        reduced_pure_inverse_action hs hil (by omega) hj
      have hya := hact s (by omega)
      simp only [actionConjugator, or_true, if_true] at hya
      have hd (l : PureReduced n) (hl : l ∈ L) :=
        pureAction_commutator_mem hil (by omega : s < s + 1) hact hl
      exact (boundary_commutes hxL haL hyV (reduced_lower_normalizes hs (by omega) i.isLt) hVA
        (reduced_normal_abelian hs i.isLt) hA (fun l hl => (hd l hl).1) (fun l hl => (hd l hl).2)
        hya (fun _ => reduced_column_commutes (by omega) hil) hTg).1
  have he (w : PureBraid n) : conjugate a (T w) = pureQuot n (F w) :=
    conjugate_undo _ _
  have hd := hc.conj a
  change Commute (conjugate a (T (pureGenerator n i (s + 1))))
    (conjugate a (conjugate (T g) (T (pureGenerator n i (s + 1))))) at hd
  rwa [conjugate_conjugate a, he, he] at hd

theorem easy_relator_stable {n k l : ℕ} {F : PureBraid n →* PureBraid n}
    (hl : l < n) (i : Fin k) {g : PureBraid n} (hg : g ∈ column n k)
    (hF : ∀ j : Fin k, ∃ (p : Fin l) (u : PureBraid n), u ∈ column n l ∧
      F (pureGenerator n j k) = conjugate u (pureGenerator n p l)) :
    Commute (pureQuot n (F (pureGenerator n i k)))
      (conjugate (pureQuot n (F g)) (pureQuot n (F (pureGenerator n i k)))) := by
  have hmap : column n k ≤ (column n l).comap F := by
    apply closure_le _ |>.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨p, u, hu, he⟩ := hF j
    change F (pureGenerator n j k) ∈ column n l
    rw [he]
    exact conj_mem_of_mem_normalizer ((column n l).le_normalizer hu) (pureGenerator_mem_column p.isLt)
  have hFg : pureQuot n (F g) ∈ reducedColumn n l := by
    rw [reducedColumn_eq_map]
    exact ⟨F g, hmap hg, rfl⟩
  obtain ⟨p, u, hu, he⟩ := hF i
  have hu' : pureQuot n u ∈ reducedColumn n l := by
    rw [reducedColumn_eq_map]
    exact ⟨u, hu, rfl⟩
  rw [he, map_conjugate]
  rw [← conjugate_prod]
  exact self_commutes_of_abelian (reduced_normal_abelian hl p.isLt)
    (conjugate_mem_relativeNormal (reducedGenerator n p l) hu')
    (conjugate_mem_relativeNormal (reducedGenerator n p l) ((reducedColumn n l).mul_mem hFg hu'))

theorem artin_stabilizes_relators {n s : ℕ} (hs : s < n - 1) {r : PureBraid n}
    (hr : r ∈ restrictedRelations n) :
    conjugatePure (sigma n s) r ∈ pureRestrictedKernel n := by
  obtain ⟨⟨k, hk⟩, i, g, rfl⟩ := hr
  let F := conjugatePure (sigma n s)
  apply (QuotientGroup.eq_one_iff (N := pureRestrictedKernel n) _).1
  change pureQuot n (F ⁅pureGenerator n i k, conjugate (g : PureBraid n) (pureGenerator n i k)⁆) = 1
  simp only [map_commutatorElement, map_conjugate]
  apply commutatorElement_eq_one_iff_commute.mpr
  by_cases hin : s + 1 < (k : ℕ)
  · apply easy_relator_stable hk i g.property
    intro j
    have he := sigma_on_column hk j.isLt hin
    by_cases hj : (j : ℕ) = s
    · refine ⟨⟨s + 1, hin⟩, 1, (column n k).one_mem, Subtype.ext ?_⟩
      simp only [if_pos hj] at he
      simpa only [F, conjugatePure_coe, conjugate_one_left, Subgroup.coe_one, pureGenerator] using he
    · by_cases hj' : (j : ℕ) = s + 1
      · refine ⟨⟨s, by omega⟩, (pureGenerator n (s + 1) k)⁻¹,
          (column n k).inv_mem (pureGenerator_mem_column hin), Subtype.ext ?_⟩
        change conjugate (sigma n s) (pureWord n j k) =
          conjugate (pureWord n (s + 1) k)⁻¹ (pureWord n s k)
        simpa only [if_neg hj, if_pos hj'] using he
      · refine ⟨j, 1, (column n k).one_mem, Subtype.ext ?_⟩
        simp only [if_neg hj, if_neg hj'] at he
        simpa only [F, conjugatePure_coe, conjugate_one_left, Subgroup.coe_one, pureGenerator] using he
  · by_cases hend : (k : ℕ) = s + 1
    · subst k
      exact boundary_relator_stable hk i g.property
    · by_cases hnxt : (k : ℕ) = s
      · subst s
        apply easy_relator_stable (l := k + 1) (by omega) i g.property
        intro j
        have hj : (j : ℕ) < k := j.isLt
        refine ⟨⟨j, by omega⟩, 1, (column n (k + 1)).one_mem, Subtype.ext ?_⟩
        have he := (pureWord_succ (n := n) hj).symm
        simpa only [F, conjugatePure_coe, conjugate_one_left, Subgroup.coe_one, pureGenerator] using he
      · apply easy_relator_stable hk i g.property
        intro j
        refine ⟨j, 1, (column n k).one_mem, Subtype.ext ?_⟩
        have he := conjugate_fixed (sigma_commute_word (n := n) (i := j) (by omega : (k : ℕ) < s))
        simpa only [F, conjugatePure_coe, conjugate_one_left, Subgroup.coe_one, pureGenerator] using he

end OMA.S_mo_181932

namespace OMA.S_mo_181932

open Subgroup

theorem artin_stabilizes_pure_kernel {n s : ℕ} (hs : s < n - 1) :
    pureRestrictedKernel n ≤ (pureRestrictedKernel n).comap (conjugatePure (sigma n s)) :=
  normalClosure_le_normal (fun _ => artin_stabilizes_relators hs)

abbrev pureKernelInBraid (n : ℕ) := (pureRestrictedKernel n).map (PureBraid n).subtype

theorem forward_artin_kernel {n s : ℕ} (hs : s < n - 1) {x : Braid n}
    (hx : x ∈ pureKernelInBraid n) : conjugate (sigma n s) x ∈ pureKernelInBraid n := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨conjugatePure (sigma n s) u, artin_stabilizes_pure_kernel hs hu, rfl⟩

/-- An inverse Artin generator is its positive generator times the inverse
of its square. The square is pure, so normality in the pure group suffices. -/
theorem inverse_artin_kernel {n s : ℕ} (hs : s < n - 1) {x : Braid n}
    (hx : x ∈ pureKernelInBraid n) : conjugate (sigma n s)⁻¹ x ∈ pureKernelInBraid n := by
  have h := forward_artin_kernel hs hx
  obtain ⟨u, hu, hux⟩ := h
  let v : PureBraid n := ⟨(sigma n s ^ 2)⁻¹, (PureBraid n).inv_mem (strandPerm_sigma_sq n s)⟩
  refine ⟨conjugate v u,
    (show (pureRestrictedKernel n).Normal from inferInstance).conj_mem u hu v, ?_⟩
  change conjugate (sigma n s ^ 2)⁻¹ ((PureBraid n).subtype u) = _
  rw [hux, ← conjugate_prod]
  congr 1
  rw [pow_two]
  group

theorem pureKernelInBraid_normal (n : ℕ) : (pureKernelInBraid n).Normal := by
  apply normalizer_eq_top_iff.mp
  apply eq_top_iff.mpr
  intro b _
  apply PresentedGroup.generated_by (artinRelations n) (normalizer (pureKernelInBraid n)) _ b
  intro i
  rw [← sigma_eq_of_lt i.isLt]
  refine mem_normalizer_iff.2 fun x => ⟨forward_artin_kernel i.isLt, fun hx => ?_⟩
  have h := inverse_artin_kernel i.isLt hx
  change conjugate (sigma n i)⁻¹ (conjugate (sigma n i) x) ∈ pureKernelInBraid n at h
  rwa [undo_conjugate] at h

theorem homotopyKernel_eq_pure_image (n : ℕ) : homotopyKernel n = pureKernelInBraid n := by
  let : (pureKernelInBraid n).Normal := pureKernelInBraid_normal n
  apply le_antisymm
  · apply normalClosure_le_normal
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, subset_normalClosure hr, rfl⟩
  · exact map_normalClosure_le _ _

theorem pureToHomotopyPure_ker (n : ℕ) :
    (pureToHomotopyPure n).ker = pureRestrictedKernel n := by
  ext u
  change pureToHomotopyPure n u = 1 ↔ u ∈ pureRestrictedKernel n
  have he : pureToHomotopyPure n u = 1 ↔
      QuotientGroup.mk' (homotopyKernel n) (u : Braid n) = 1 := Subtype.ext_iff
  rw [he]
  change ((u : Braid n) : HomotopyBraid n) = 1 ↔ u ∈ pureRestrictedKernel n
  rw [QuotientGroup.eq_one_iff, homotopyKernel_eq_pure_image]
  constructor
  · rintro ⟨v, hv, h⟩
    exact Subtype.ext h ▸ hv
  · exact fun hu => ⟨u, hu, rfl⟩

theorem pureToHomotopyPure_surjective (n : ℕ) : Function.Surjective (pureToHomotopyPure n) := by
  intro y
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (homotopyKernel n) (y : HomotopyBraid n)
  have hperm : b ∈ PureBraid n := by
    change strandPerm n b = 1
    change homotopyStrandPerm n (QuotientGroup.mk' (homotopyKernel n) b) = 1
    rw [hb]
    exact y.property
  exact ⟨⟨b, hperm⟩, Subtype.ext hb⟩

theorem pure_homotopy_equivalence (n : ℕ) :
    ∃ e : (PureBraid n ⧸ pureRestrictedKernel n) ≃* HomotopyPure n,
      ∀ x : PureBraid n,
        e (QuotientGroup.mk' (pureRestrictedKernel n) x) = pureToHomotopyPure n x := by
  let e₁ := QuotientGroup.quotientMulEquivOfEq (pureToHomotopyPure_ker n).symm
  let e₂ := QuotientGroup.quotientKerEquivOfSurjective
    (pureToHomotopyPure n) (pureToHomotopyPure_surjective n)
  refine ⟨e₁.trans e₂, fun x => ?_⟩
  change e₂ (e₁ (QuotientGroup.mk x)) = _
  rw [show e₁ (QuotientGroup.mk x) = QuotientGroup.mk x from QuotientGroup.quotientMulEquivOfEq_mk _ _]
  rfl

end OMA.S_mo_181932

namespace OMA.S_mo_181932

open scoped commutatorElement
open Subgroup

section FiniteColumn

variable {G H ι : Type*} [Group G] [Group H]

def signedGenerator (x : ι → G) (s : ι × Bool) : G :=
  if s.2 then x s.1 else (x s.1)⁻¹

/-- The left-normed commutator with starting element `u` and the given signed entries. -/
def iteratedBracket (x : ι → G) (u : G) (l : List (ι × Bool)) : G :=
  l.foldl (fun a s => ⁅a, signedGenerator x s⁆) u

theorem iteratedBracket_append (x : ι → G) (u : G) (l : List (ι × Bool)) (s : ι × Bool) :
    iteratedBracket x u (l ++ [s]) = ⁅iteratedBracket x u l, signedGenerator x s⁆ := by
  simp [iteratedBracket, List.foldl_append]

theorem iteratedBracket_one (x : ι → G) (l : List (ι × Bool)) :
    iteratedBracket x 1 l = 1 := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change iteratedBracket x ⁅1, signedGenerator x s⁆ l = 1
    rw [commutatorElement_one_left, ih]

theorem map_signedGenerator (f : G →* H) (x : ι → G) (s : ι × Bool) :
    f (signedGenerator x s) = signedGenerator (fun j => f (x j)) s := by
  unfold signedGenerator
  split_ifs
  · rfl
  · exact map_inv f _

theorem map_iteratedBracket (f : G →* H) (x : ι → G) (u : G) (l : List (ι × Bool)) :
    f (iteratedBracket x u l) = iteratedBracket (fun j => f (x j)) (f u) l := by
  induction l generalizing u with
  | nil => rfl
  | cons s l ih =>
    change f (iteratedBracket x ⁅u, signedGenerator x s⁆ l) =
      iteratedBracket (fun j => f (x j)) ⁅f u, signedGenerator (fun j => f (x j)) s⁆ l
    rw [ih, map_commutatorElement, map_signedGenerator]

theorem signedGenerator_mem {x : ι → G} {N : Subgroup G} {s : ι × Bool}
    (h : x s.1 ∈ N) : signedGenerator x s ∈ N := by
  unfold signedGenerator
  split_ifs
  · exact h
  · exact N.inv_mem h

theorem iteratedBracket_mem {x : ι → G} {L N : Subgroup G} {u : G}
    (hn : L ≤ normalizer N) (hx : ∀ i, x i ∈ L) (hu : u ∈ N) (l : List (ι × Bool)) :
    iteratedBracket x u l ∈ N := by
  induction l generalizing u with
  | nil => exact hu
  | cons s l ih =>
    apply ih
    exact le_normalizer_iff_commutator_le_left.mp hn
      (commutator_mem_commutator hu (signedGenerator_mem (hx s.1)))

theorem iteratedBracket_eq_one_of_repeat {x : ι → G} {L : Subgroup G} {N : ι → Subgroup G}
    (hnorm : ∀ i, L ≤ normalizer (N i))
    (habel : ∀ i, N i ≤ centralizer (N i : Set G))
    (hx : ∀ i, x i ∈ L) (hxN : ∀ i, x i ∈ N i)
    {u : G} (hu : u ∈ L) {previous : List ι} (hprevious : previous.Nodup)
    (hprev : ∀ i ∈ previous, u ∈ N i) (l : List (ι × Bool))
    (hrepeat : ¬ ((l.map Prod.fst).reverse ++ previous).Nodup) :
    iteratedBracket x u l = 1 := by
  classical
  induction l generalizing u previous with
  | nil =>
    exact False.elim (hrepeat hprevious)
  | cons s l ih =>
    change iteratedBracket x ⁅u, signedGenerator x s⁆ l = 1
    have hsN : signedGenerator x s ∈ N s.1 := signedGenerator_mem (hxN s.1)
    by_cases hs : s.1 ∈ previous
    · rw [commutatorElement_eq_one_iff_commute.mpr
        (self_commutes_of_abelian (habel s.1) (hprev s.1 hs) hsN), iteratedBracket_one]
    · have hsL : signedGenerator x s ∈ L := signedGenerator_mem (hx s.1)
      apply ih (previous := s.1 :: previous)
      · exact le_normalizer_iff_commutator_le_right.mp L.le_normalizer
          (commutator_mem_commutator hu hsL)
      · exact List.nodup_cons.mpr ⟨hs, hprevious⟩
      · intro j hj
        rcases List.mem_cons.mp hj with h | h
        · subst j
          exact le_normalizer_iff_commutator_le_right.mp (hnorm _)
            (commutator_mem_commutator hu hsN)
        · exact le_normalizer_iff_commutator_le_left.mp (hnorm _)
            (commutator_mem_commutator (hprev j h) hsL)
      · simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hrepeat

def shortBracketWords {k : ℕ} (x : Fin k → G) (i : Fin k) : Set G :=
  iteratedBracket x (x i) '' {l | l.length < k}

def longBracketWords {k : ℕ} (x : Fin k → G) (i : Fin k) : Set G :=
  iteratedBracket x (x i) '' {l | l.length = k}

def finiteColumnRelators {k : ℕ} (x : Fin k → G) : Set G :=
  ⋃ i, longBracketWords x i ∪
    (fun p : G × G => ⁅p.1, p.2⁆) '' (shortBracketWords x i ×ˢ shortBracketWords x i)

theorem finiteColumnRelators_finite {k : ℕ} (x : Fin k → G) : (finiteColumnRelators x).Finite := by
  apply Set.finite_iUnion
  intro i
  have hshort : (shortBracketWords x i).Finite :=
    (List.finite_length_lt (Fin k × Bool) k).image _
  exact ((List.finite_length_eq (Fin k × Bool) k).image _).union ((hshort.prod hshort).image _)

theorem map_bracketWords {k : ℕ} (f : G →* H) (x : Fin k → G) (i : Fin k)
    (S : Set (List (Fin k × Bool))) :
    f '' (iteratedBracket x (x i) '' S) =
      iteratedBracket (fun j => f (x j)) (f (x i)) '' S := by
  rw [Set.image_image]
  congr 1
  funext l
  exact map_iteratedBracket f x (x i) l

theorem map_finiteColumnRelators {k : ℕ} (f : G →* H) (x : Fin k → G) :
    f '' finiteColumnRelators x = finiteColumnRelators (fun j => f (x j)) := by
  unfold finiteColumnRelators
  rw [Set.image_iUnion]
  apply congrArg (fun S : Fin k → Set H => ⋃ i, S i)
  funext i
  have hlong : f '' longBracketWords x i = longBracketWords (fun j => f (x j)) i :=
    map_bracketWords f x i _
  have hshort : f '' shortBracketWords x i = shortBracketWords (fun j => f (x j)) i :=
    map_bracketWords f x i _
  rw [Set.image_union, hlong, ← hshort, Set.image_image]
  apply congrArg (fun S : Set H => longBracketWords (fun j => f (x j)) i ∪ S)
  ext w
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨(f u, f v), ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, (map_commutatorElement f u v).symm⟩
  · rintro ⟨⟨_, _⟩, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, rfl⟩
    exact ⟨(u, v), ⟨hu, hv⟩, map_commutatorElement f u v⟩

/-- Long words have a repeated index, and each short pair lies in one
abelian relative normal closure. -/
theorem finiteColumnRelators_killed {k : ℕ} (x : Fin k → G)
    (h : ∀ i g, g ∈ closure (Set.range x) → Commute (x i) (conjugate g (x i)))
    {r : G} (hr : r ∈ finiteColumnRelators x) : r = 1 := by
  let L := closure (Set.range x)
  let N := fun i => relativeNormal L (x i)
  have habel (i : Fin k) : N i ≤ centralizer (N i : Set G) := relativeNormal_abelian (h i)
  have hL (i : Fin k) : x i ∈ L := subset_closure ⟨i, rfl⟩
  have hN (i : Fin k) : x i ∈ N i := mem_relativeNormal L _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
  rcases hi with ⟨l, hl, rfl⟩ | ⟨⟨u, v⟩, ⟨⟨lu, _, rfl⟩, ⟨lv, _, rfl⟩⟩, rfl⟩
  · have hlen : l.length = k := hl
    refine iteratedBracket_eq_one_of_repeat (fun j => le_normalizer_relativeNormal L (x j))
      habel hL hN (hL i) (List.nodup_singleton i) ?_ l ?_
    · intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact hN j
    · intro hn
      have hcard := hn.length_le_card
      simp [hlen] at hcard
  · exact commutatorElement_eq_one_iff_commute.mpr (self_commutes_of_abelian (habel i)
      (iteratedBracket_mem (le_normalizer_relativeNormal L (x i)) hL (hN i) lu)
      (iteratedBracket_mem (le_normalizer_relativeNormal L (x i)) hL (hN i) lv))

/-- Appending a signed generator either gives another short word or a killed
long word. Thus the short words generate an abelian normalized subgroup. -/
theorem finiteColumnRelators_suffice {k : ℕ} (x : Fin k → G)
    (h : ∀ r ∈ finiteColumnRelators x, r = 1)
    (i : Fin k) {g : G} (hg : g ∈ closure (Set.range x)) :
    Commute (x i) (conjugate g (x i)) := by
  let S := shortBracketWords x i
  let D := closure S
  have hx : x i ∈ D := by
    apply Subgroup.subset_closure
    exact ⟨[], Nat.zero_lt_of_lt i.isLt, rfl⟩
  have hpair : ∀ u ∈ S, ∀ v ∈ S, ⁅u, v⁆ = 1 := by
    intro u hu v hv
    exact h _ (Set.mem_iUnion.mpr ⟨i, Or.inr ⟨(u, v), ⟨hu, hv⟩, rfl⟩⟩)
  have hab : D ≤ centralizer (D : Set G) := by
    change closure S ≤ centralizer (closure S : Set G)
    rw [centralizer_closure, closure_le]
    exact fun u hu => mem_centralizer_iff_commutator_eq_one'.mpr (hpair u hu)
  have hstep (s : Fin k × Bool) : ∀ u ∈ S, conjugate (signedGenerator x s) u ∈ D := by
    rintro _ ⟨l, hl, rfl⟩
    have hlen : l.length < k := hl
    have hcomm : ⁅iteratedBracket x (x i) l, signedGenerator x s⁆ ∈ D := by
      rw [← iteratedBracket_append]
      by_cases hshort : (l ++ [s]).length < k
      · exact subset_closure ⟨l ++ [s], hshort, rfl⟩
      · have hlong : (l ++ [s]).length = k := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hshort ⊢
          omega
        rw [h _ (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨l ++ [s], hlong, rfl⟩⟩)]
        exact D.one_mem
    rw [conjugate_eq_commutator_mul, ← commutatorElement_inv]
    exact D.mul_mem (D.inv_mem hcomm) (subset_closure ⟨l, hl, rfl⟩)
  have hnorm : closure (Set.range x) ≤ normalizer D := by
    apply closure_le _ |>.mpr
    rintro _ ⟨j, rfl⟩
    apply normalizes_closure_of_generators
    · simpa only [signedGenerator, if_true] using hstep (j, true)
    · simpa only [signedGenerator, Bool.false_eq_true, if_false] using hstep (j, false)
  exact self_commutes_of_abelian hab hx (conj_mem_of_mem_normalizer (hnorm hg) hx)

end FiniteColumn

end OMA.S_mo_181932

namespace OMA.S_mo_181932

open scoped commutatorElement
open Subgroup

def finiteHomotopyRelators (n : ℕ) : Set (Braid n) :=
  ⋃ k : Fin n, finiteColumnRelators (fun i : Fin k.val => pureWord n i k)

theorem finiteHomotopyRelators_finite (n : ℕ) : (finiteHomotopyRelators n).Finite :=
  Set.finite_iUnion fun _ => finiteColumnRelators_finite _

theorem finite_relators_in_homotopyKernel {n : ℕ} {r : Braid n}
    (hr : r ∈ finiteHomotopyRelators n) : r ∈ homotopyKernel n := by
  let f := QuotientGroup.mk' (homotopyKernel n)
  let fPure := f.comp (PureBraid n).subtype
  obtain ⟨k, hkr⟩ := Set.mem_iUnion.mp hr
  let x := fun i : Fin k.val => pureWord n i k
  have hlocal : f r ∈ finiteColumnRelators (fun i => f (x i)) := by
    rw [← map_finiteColumnRelators f x]
    exact ⟨r, hkr, rfl⟩
  apply (QuotientGroup.eq_one_iff (N := homotopyKernel n) r).mp
  apply finiteColumnRelators_killed (fun i => f (x i)) _ hlocal
  intro i g hg
  apply map_restricted_commutes fPure _ k.isLt i.isLt hg
  intro u hu
  exact (QuotientGroup.eq_one_iff (N := homotopyKernel n) (u : Braid n)).mpr
    (subset_normalClosure ⟨u, hu, rfl⟩)

theorem restricted_relators_in_finite_normalClosure {n : ℕ} {r : PureBraid n}
    (hr : r ∈ restrictedRelations n) :
    (r : Braid n) ∈ normalClosure (finiteHomotopyRelators n) := by
  obtain ⟨k, i, g, rfl⟩ := hr
  let M := normalClosure (finiteHomotopyRelators n)
  let f := QuotientGroup.mk' M
  let fPure := f.comp (PureBraid n).subtype
  let x := fun j : Fin k.val => pureWord n j k
  apply (QuotientGroup.eq_one_iff (N := M) _).mp
  change fPure ⁅pureGenerator n i k, conjugate (g : PureBraid n) (pureGenerator n i k)⁆ = 1
  rw [map_commutatorElement, map_conjugate]
  apply commutatorElement_eq_one_iff_commute.mpr
  have hg : fPure (g : PureBraid n) ∈ closure (Set.range (fun j : Fin k.val => f (x j))) := by
    have hg' : fPure (g : PureBraid n) ∈ (column n k).map fPure := ⟨g, g.property, rfl⟩
    rw [map_pure_column] at hg'
    exact hg'
  apply finiteColumnRelators_suffice (fun j => f (x j)) _ i hg
  intro u hu
  rw [← map_finiteColumnRelators f x] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  exact (QuotientGroup.eq_one_iff (N := M) v).mpr
    (subset_normalClosure (Set.mem_iUnion.mpr ⟨k, hv⟩))

theorem finite_normalClosure_eq_homotopyKernel (n : ℕ) :
    normalClosure (finiteHomotopyRelators n) = homotopyKernel n := by
  apply le_antisymm
  · exact normalClosure_le_normal fun _ => finite_relators_in_homotopyKernel
  · apply normalClosure_le_normal
    rintro _ ⟨r, hr, rfl⟩
    exact restricted_relators_in_finite_normalClosure hr

theorem artinRelations_finite (n : ℕ) : (artinRelations n).Finite := by
  let a : Fin (n - 1) × Fin (n - 1) → FreeGroup (Fin (n - 1)) :=
    fun ij => (FreeGroup.of ij.1 * FreeGroup.of ij.2 * FreeGroup.of ij.1) *
      (FreeGroup.of ij.2 * FreeGroup.of ij.1 * FreeGroup.of ij.2)⁻¹
  let b : Fin (n - 1) × Fin (n - 1) → FreeGroup (Fin (n - 1)) :=
    fun ij => (FreeGroup.of ij.1 * FreeGroup.of ij.2) * (FreeGroup.of ij.2 * FreeGroup.of ij.1)⁻¹
  refine ((Set.finite_range a).union (Set.finite_range b)).subset ?_
  rintro _ ⟨i, j, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact Or.inl ⟨(i, j), rfl⟩
  · exact Or.inr ⟨(i, j), rfl⟩

theorem homotopy_braid_finitely_presented (n : ℕ) :
    Group.IsFinitelyPresented (HomotopyBraid n) := by
  let : Finite (artinRelations n) := artinRelations_finite n
  exact Group.IsFinitelyPresented.quotient (homotopyKernel n)
    ⟨finiteHomotopyRelators n, finiteHomotopyRelators_finite n, finite_normalClosure_eq_homotopyKernel n⟩

end OMA.S_mo_181932

theorem OMA.solution : type_of% @OMA.S_mo_181932.main :=
  fun n => ⟨OMA.S_mo_181932.pure_homotopy_equivalence n, OMA.S_mo_181932.homotopy_braid_finitely_presented n⟩

