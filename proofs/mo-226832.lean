import OMAStatements.S_mo_226832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226832.main := by
  intro a b c ha hb hc hab hac
  have ha' := Nat.odd_iff.mp ha
  have hb' := Nat.odd_iff.mp hb
  have hc' := Nat.dvd_iff_mod_eq_zero.mp hc.two_dvd
  let n := b-c-1
  let k := a-2*c
  have hn : n%2=0 := by dsimp [n]; omega
  have hk : k%2=1 := by dsimp [k]; omega
  have hk0 : 0 < k := by omega
  have he := Nat.choose_succ_right_eq n (k-1)
  rw [show k-1+1=k by omega] at he
  have hh : (n-(k-1))%2=0 := by omega
  have hm := congrArg (· % 2) he
  simp [Nat.mul_mod, hk, hh] at hm
  exact Nat.dvd_iff_mod_eq_zero.mpr hm
