import OMAStatements.S_mo_123122

open Polynomial

namespace OMA.X_mo_123122

private lemma separate (g : ℚ[X]) : ∃ a b : ℚ[X],
    g = a.comp (X ^ 2) + X * b.comp (X ^ 2) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, ha⟩ := hp
    obtain ⟨c, d, hc⟩ := hq
    refine ⟨a + c, b + d, ?_⟩
    rw [ha, hc, add_comp, add_comp]
    ring
  | monomial n c =>
    by_cases h : n % 2 = 0
    · refine ⟨C c * X ^ (n / 2), 0, ?_⟩
      simp only [zero_comp, mul_zero, add_zero, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
      rw [show 2 * (n / 2) = n by omega, C_mul_X_pow_eq_monomial]
    · refine ⟨0, C c * X ^ (n / 2), ?_⟩
      simp only [zero_comp, zero_add, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
      calc
        _ = C c * X ^ (2 * (n / 2) + 1) := by
          rw [C_mul_X_pow_eq_monomial, show 2 * (n / 2) + 1 = n by omega]
        _ = _ := by rw [pow_succ]; ring

private lemma product (a b : ℚ[X]) :
    let g := a.comp (X ^ 2) + X * b.comp (X ^ 2)
    g * g.comp (-X) = (a ^ 2 - X * b ^ 2).comp (X ^ 2) := by
  dsimp only
  have hx : ((X : ℚ[X]) ^ 2).comp (-X) = X ^ 2 := by rw [pow_comp, X_comp, neg_sq]
  simp only [add_comp, mul_comp, comp_assoc, X_comp, hx, sub_comp, pow_comp]
  ring

end OMA.X_mo_123122

open OMA.X_mo_123122

theorem OMA.solution : type_of% @OMA.S_mo_123122.main := by
  intro f
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, hab⟩ := separate g
    refine ⟨a, b, ?_⟩
    have hinj : Function.Injective (fun u : ℚ[X] => u.comp (X ^ 2)) :=
      Polynomial.expand_injective (R := ℚ) (by decide : 0 < (2 : ℕ))
    apply hinj
    change f.comp (X ^ 2) = (a ^ 2 - X * b ^ 2).comp (X ^ 2)
    rw [hg, hab, product]
  · rintro ⟨a, b, rfl⟩
    exact ⟨a.comp (X ^ 2) + X * b.comp (X ^ 2), (product a b).symm⟩
