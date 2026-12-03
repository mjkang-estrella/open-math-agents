import OMAStatements.S_mo_390602
import Mathlib

open Finset MvPolynomial OMA.S_mo_390602

namespace OMA.X_mo_390602

private theorem degree_subst_monomial {d n : ℕ} (M : Mat d) (e : Exponents d n) :
    (substitute M (monomial e.val 1)).totalDegree ≤ n := by
  let f (i : Fin d) : Poly d := ∑ j, C (M i j) * X j
  have hf (i : Fin d) : (f i).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  change (aeval f (monomial e.val 1)).totalDegree ≤ n
  rw [aeval_monomial,map_one,one_mul,Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum ?_).trans e.property)
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e.val i) (hf i))

private theorem eval_subst {d : ℕ} (M : Mat d) (v : Fin d → ℂ) (p : Poly d) :
    eval v (substitute M p) = eval (M.mulVec v) p := by
  have h : (aeval v).comp (substitute M) = aeval (M.mulVec v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [substitute,Matrix.mulVec,dotProduct]
  exact AlgHom.congr_fun h p

private theorem eval_average {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) (v : Fin d → ℂ) :
    eval v (reynolds ρ p) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, eval ((ρ g).mulVec v) p := by
  change aeval v (reynolds ρ p) = _
  simp only [reynolds,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,smul_eq_mul,map_sum,
    AlgHom.toLinearMap_apply]
  congr 1
  exact sum_congr rfl fun g _ => eval_subst (ρ g) v p

private theorem average_invariant {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) (h : G) (v : Fin d → ℂ) :
    eval ((ρ h).mulVec v) (reynolds ρ p) = eval v (reynolds ρ p) := by
  rw [eval_average,eval_average]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight h)
  intro g
  change eval ((ρ g).mulVec ((ρ h).mulVec v)) p = eval ((ρ (g*h)).mulVec v) p
  rw [map_mul,Matrix.mulVec_mulVec]

end OMA.X_mo_390602

open OMA.X_mo_390602 in
theorem OMA.solution : type_of% @OMA.S_mo_390602.main := by
  classical
  intro G _ _ d n ρ
  have hbound (e : Exponents d n) (i : Fin d) : e.val i ≤ n := by
    by_cases hi : e.val i = 0
    · simp [hi]
    · exact (single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)).trans
        e.property
  have hf : Finite (Exponents d n) :=
    Finite.of_injective (fun (e : Exponents d n) (i : Fin d) => (⟨e.val i,Nat.lt_succ_of_le (hbound e i)⟩ : Fin (n+1)))
      (fun a b hab => Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun hab i))))
  let r : Poly d →ₗ[ℂ] Poly d := reynolds ρ
  let m (e : Exponents d n) : Poly d := monomial e.val 1
  let D := restrictTotalDegree (Fin d) ℂ n
  have hD : D = Submodule.span ℂ (Set.range m) := by
    unfold D restrictTotalDegree
    rw [restrictSupport_eq_span]
    congr 1
    ext p
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨⟨e,he⟩,rfl⟩
    · rintro ⟨e,rfl⟩
      exact ⟨e.val,e.property,rfl⟩
  have hspan : D.map r = Submodule.span ℂ (Set.range (averagedMonomial ρ :
      Exponents d n → Poly d)) := by
    rw [hD,Submodule.map_span,← Set.range_comp]
    rfl
  obtain ⟨B,e,he,hB,hLin⟩ := exists_linearIndependent' ℂ
    (averagedMonomial ρ : Exponents d n → Poly d)
  refine ⟨B,Finite.of_injective e he,e,he,hLin,?_⟩
  intro p
  change p ∈ Submodule.span ℂ (Set.range ((averagedMonomial ρ : Exponents d n → Poly d) ∘ e)) ↔ _
  rw [hB,← hspan]
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨?_,average_invariant ρ q⟩
    change q ∈ D at hq
    rw [hD] at hq
    have hle : Submodule.span ℂ (Set.range m) ≤ D.comap r := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change r (m a) ∈ D
      apply (mem_restrictTotalDegree (Fin d) n _).mpr
      simp only [r,reynolds,LinearMap.smul_apply,LinearMap.sum_apply,AlgHom.toLinearMap_apply]
      apply (totalDegree_smul_le _ _).trans
      exact totalDegree_finsetSum_le fun g _ => degree_subst_monomial (ρ g) a
    exact (mem_restrictTotalDegree (Fin d) n _).mp (hle hq)
  · rintro ⟨hd,hp⟩
    refine ⟨p,(mem_restrictTotalDegree (Fin d) n _).mpr hd,?_⟩
    apply MvPolynomial.funext
    intro v
    change eval v (reynolds ρ p) = eval v p
    rw [eval_average]
    simp_rw [hp]
    have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
