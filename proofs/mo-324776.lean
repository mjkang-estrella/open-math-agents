import OMAStatements.S_mo_324776
import Mathlib.Data.Finsupp.Encodable

open Filter Set PowerSeries OMA.S_mo_324776
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_324776.main := by
  classical
  intro p hp
  let : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro x
    unfold HasMu
    simp only [image_singleton, ncard_singleton, Nat.cast_one, one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : (1 : ℝ) < p))
  · haveI : Countable (Polynomial (ZMod p)) := (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
    let S : Set (PowerSeries (ZMod p)) := range fun f : Polynomial (ZMod p) => (f : PowerSeries (ZMod p))
    refine ⟨S, countable_range _, ?_⟩
    have hc (d : ℕ) : (trunc d '' S).ncard = p ^ d := by
      let s (x : Fin d → ZMod p) : PowerSeries (ZMod p) :=
        PowerSeries.mk fun i => if h : i < d then x ⟨i, h⟩ else 0
      let F (x : Fin d → ZMod p) := trunc d (s x)
      have hF (x : Fin d → ZMod p) (i : ℕ) :
          (F x).coeff i = if h : i < d then x ⟨i, h⟩ else 0 := by
        change (trunc d (s x)).coeff i = _
        simp only [coeff_trunc, s, coeff_mk]
        split <;> simp_all
      have hS : trunc d '' S = range F := by
        ext f
        constructor
        · rintro ⟨u, hu, rfl⟩
          refine ⟨fun i => coeff i.val u, ?_⟩
          ext i
          rw [hF (fun i : Fin d => coeff i.val u) i, coeff_trunc]
          split <;> simp_all
        · rintro ⟨x, rfl⟩
          refine ⟨(F x : PowerSeries (ZMod p)), mem_range_self _, ?_⟩
          ext i
          rw [coeff_trunc, Polynomial.coeff_coe, hF]
          split <;> simp_all
      have hinj : Function.Injective F := by
        intro x y h
        funext i
        have he := congrArg (fun f : Polynomial (ZMod p) => f.coeff i.val) h
        simpa only [hF, dif_pos i.isLt] using he
      rw [hS, ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
    unfold HasMu
    have hpos (d : ℕ) : (p : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    simp only [hc, Nat.cast_pow, div_self (hpos _)]
    exact tendsto_const_nhds
