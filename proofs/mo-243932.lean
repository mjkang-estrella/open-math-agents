import OMAStatements.S_mo_243932
import Mathlib

open Set

namespace OMA.X_mo_243932

private def digit (n : ℕ) (x : ℤ) := x.bmod n.factorial

private def encode (x : ℤ) : Lex (ℕ → ℤ) := toLex (fun n => digit n x)

private lemma digit_eq (n : ℕ) (x y : ℤ) : digit n x = digit n y ↔ (n.factorial:ℤ) ∣ x-y := by
  rw [digit,digit,Int.bmod_eq_bmod_iff_bmod_sub_eq_zero,← Int.dvd_iff_bmod_eq_zero]

private lemma agree (n : ℕ) {x y : ℤ} (h : (n.factorial:ℤ) ∣ x-y) (i : ℕ) (hi : i ≤ n) :
    digit i x = digit i y := by
  apply (digit_eq i x y).mpr
  exact dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hi) h

private lemma inject : Function.Injective encode := by
  intro x y h
  let n := 2*(x.natAbs + y.natAbs)+3
  have hs : (n:ℤ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
  have bx : -(x.natAbs:ℤ) ≤ x ∧ x ≤ x.natAbs := by omega
  have by' : -(y.natAbs:ℤ) ≤ y ∧ y ≤ y.natAbs := by omega
  have h' := congrArg (fun f : Lex (ℕ → ℤ) => ofLex f n) h
  change x.bmod n.factorial = y.bmod n.factorial at h'
  have hx' : 2*x.natAbs+1 ≤ n.factorial := le_trans (by dsimp [n]; omega) (Nat.self_le_factorial n)
  have hy' : 2*y.natAbs+1 ≤ n.factorial := le_trans (by dsimp [n]; omega) (Nat.self_le_factorial n)
  rwa [Int.bmod_eq_of_le_mul_two (by omega) (by omega),Int.bmod_eq_of_le_mul_two (by omega) (by omega)] at h'

private lemma neighbors (x : ℤ) (n : ℕ) : ∃ l r : ℤ, encode l < encode x ∧ encode x < encode r ∧
    (∀ i ≤ n, digit i l = digit i x) ∧ (∀ i ≤ n, digit i r = digit i x) := by
  let m := n + x.natAbs + 5
  let v : ℤ := m.factorial
  have hv : 0 < v := by dsimp [v]; exact_mod_cast Nat.factorial_pos m
  have hm : (m:ℤ) ≤ v := by dsimp [v]; exact_mod_cast Nat.self_le_factorial m
  have hx : -v ≤ x ∧ x ≤ v := by
    have : (x.natAbs:ℤ) ≤ v := le_trans (by exact_mod_cast (show x.natAbs ≤ m by dsimp [m]; omega)) hm
    omega
  have hnext : ((m+1).factorial : ℤ) = ((m:ℤ)+1)*v := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  have hbig : 4*v < ((m+1).factorial : ℤ) := by
    rw [hnext]; have : 5 ≤ m := by dsimp [m]; omega
    have hm' : (5:ℤ) ≤ m := by exact_mod_cast this
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hv.le]
  have hd (u : ℤ) (hu : -2*v ≤ u ∧ u ≤ 2*v) : digit (m+1) u = u :=
    Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  have left (i) (hi : i ≤ m) : digit i (x-v) = digit i x :=
    agree m (by change v ∣ x-v-x; simp) i hi
  have right (i) (hi : i ≤ m) : digit i (x+v) = digit i x :=
    agree m (by change v ∣ x+v-x; simp) i hi
  have hn : n ≤ m := by dsimp [m]; omega
  refine ⟨x-v,x+v,⟨m+1,fun i hi => left i (by omega),?_⟩,
    ⟨m+1,fun i hi => (right i (by omega)).symm,?_⟩,
    fun i hi => left i (hi.trans hn),fun i hi => right i (hi.trans hn)⟩
  · change digit (m+1) (x-v) < digit (m+1) x
    rw [hd _ (by omega),hd _ (by omega)]; omega
  · change digit (m+1) x < digit (m+1) (x+v)
    rw [hd _ (by omega),hd _ (by omega)]; omega

private lemma between (n : ℕ) {l x z r : ℤ} (h₁ : encode l < encode z) (h₂ : encode z < encode r)
    (hl : ∀ i ≤ n, digit i l = digit i x) (hr : ∀ i ≤ n, digit i r = digit i x) :
    digit n z = digit n x := by
  obtain ⟨i,hi,hi'⟩ := h₁
  obtain ⟨j,hj,hj'⟩ := h₂
  change digit i l < digit i z at hi'
  change digit j z < digit j r at hj'
  by_cases hni : n < i
  · exact (hi n hni).symm.trans (hl n le_rfl)
  by_cases hnj : n < j
  · exact (hj n hnj).trans (hr n le_rfl)
  have hil := hl i (by omega)
  have hir := hr i (by omega)
  have hjl := hl j (by omega)
  have hjr := hr j (by omega)
  rcases lt_trichotomy i j with hij|rfl|hji
  · have he : digit i z = digit i r := hj i hij; omega
  · omega
  · have he : digit j l = digit j z := hi j hji; omega

end OMA.X_mo_243932
open OMA.X_mo_243932
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_243932.main := by
  classical
  let E := Set.range encode
  let e : ℤ ≃ E := Equiv.ofInjective encode inject
  letI : Countable E := e.symm.injective.countable
  letI : Nonempty E := ⟨e 0⟩
  have cmp (x y : ℤ) : e x < e y ↔ encode x < encode y := Iff.rfl
  letI : NoMinOrder E := ⟨fun x => by
    obtain ⟨z,rfl⟩ := e.surjective x
    obtain ⟨a,b,ha,_,_,_⟩ := neighbors z 0
    exact ⟨e a,(cmp _ _).2 ha⟩⟩
  letI : NoMaxOrder E := ⟨fun x => by
    obtain ⟨z,rfl⟩ := e.surjective x
    obtain ⟨a,b,_,hb,_,_⟩ := neighbors z 0
    exact ⟨e b,(cmp _ _).2 hb⟩⟩
  letI : DenselyOrdered E := ⟨fun x y h => by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨n,hxy,hlt⟩ := (cmp _ _).1 h
    obtain ⟨a,b,_,hb,_,hp⟩ := neighbors x n
    exact ⟨e b,(cmp _ _).2 hb,(cmp _ _).2 ⟨n,fun j hj => (hp j hj.le).trans (hxy j hj),
      (hp n le_rfl).trans_lt hlt⟩⟩⟩
  letI : TopologicalSpace E := Preorder.topology E
  letI : OrderTopology E := ⟨rfl⟩
  obtain ⟨o⟩ := Order.iso_of_countable_dense E ℚ
  let G := {S : Set ℤ | ∃ a b : ℤ, 0 < b ∧ S = {n : ℤ | b ∣ n-a}}
  letI : TopologicalSpace ℤ := TopologicalSpace.generateFrom G
  have basic (x : ℤ) (k : ℕ) : IsOpen {z : ℤ | (k.factorial:ℤ) ∣ z-x} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨x,k.factorial,by exact_mod_cast Nat.factorial_pos k,rfl⟩
  have forward : Continuous e := by
    apply OrderTopology.continuous_iff.mpr
    intro t
    obtain ⟨a,rfl⟩ := e.surjective t
    constructor
    · apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨n,hpre,hlt⟩ := (cmp _ _).1 hx
      refine ⟨_,?_,basic x n,by simp⟩
      intro z hz
      have he := agree n hz
      exact (cmp _ _).2 ⟨n,fun i hi => (hpre i hi).trans (he i hi.le).symm,
        hlt.trans_eq (he n le_rfl).symm⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨n,hpre,hlt⟩ := (cmp _ _).1 hx
      refine ⟨_,?_,basic x n,by simp⟩
      intro z hz
      have he := agree n hz
      exact (cmp _ _).2 ⟨n,fun i hi => (he i hi.le).trans (hpre i hi),
        (he n le_rfl).trans_lt hlt⟩
  have backward : Continuous e.symm := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨a,b,hb,rfl⟩
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    change b ∣ e.symm (e x)-a at hy
    rw [e.symm_apply_apply] at hy
    let n := b.toNat
    have hn : (n:ℤ) = b := Int.toNat_of_nonneg hb.le
    have hd : b ∣ (n.factorial:ℤ) := by
      rw [← hn]; exact_mod_cast Nat.dvd_factorial (show 0 < n by omega) le_rfl
    obtain ⟨l,r,hl,hr,hl',hr'⟩ := neighbors x n
    refine ⟨Set.Ioo (e l) (e r),?_,isOpen_Ioo,(cmp _ _).2 hl,(cmp _ _).2 hr⟩
    intro y hy'
    obtain ⟨z,rfl⟩ := e.surjective y
    have hpre := between n ((cmp _ _).1 hy'.1) ((cmp _ _).1 hy'.2) hl' hr'
    have hz := hd.trans ((digit_eq n z x).mp hpre)
    change b ∣ e.symm (e z)-a
    rw [e.symm_apply_apply,show z-a = (z-x)+(x-a) by ring]
    exact dvd_add hz hy
  exact ⟨(show ℤ ≃ₜ E from ⟨e,forward,backward⟩).trans o.toHomeomorph⟩
