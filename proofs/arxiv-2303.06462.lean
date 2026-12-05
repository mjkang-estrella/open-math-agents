import OMAStatements.S_arxiv_2303_06462
import Mathlib.Tactic.Abel

open OMA.S_arxiv_2303_06462 CliffordAlgebra

namespace OMA.X_arxiv_2303_06462

variable {H : Type*} [AddCommGroup H]

abbrev Ext (H : Type*) [AddCommGroup H] := ExteriorAlgebra ℤ H
abbrev gen (a : H) : Ext H := ExteriorAlgebra.ι ℤ a

lemma left_involute (e : Module.Dual ℤ H) (x : Ext H) :
    contractLeft e (involute x) = -involute (contractLeft e x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [involute.commutes, contractLeft_algebraMap, map_zero, neg_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy, neg_add]
  | ι_mul x a hx =>
    simp only [map_mul, involute_ι, neg_mul, map_neg, contractLeft_ι_mul,
      map_sub, map_smul, hx, mul_neg]

lemma right_left_mul (e : Module.Dual ℤ H) (a : H) (x : Ext H) :
    contractRight (gen a * x) e = gen a * contractRight x e + e a • involute x := by
  induction x using CliffordAlgebra.right_induction with
  | algebraMap r =>
    change contractRight (gen a * algebraMap ℤ (Ext H) r) e =
      gen a * contractRight (algebraMap ℤ (Ext H) r) e + e a • involute (algebraMap ℤ (Ext H) r)
    rw [← Algebra.commutes, contractRight_mul_ι]
    simp only [contractRight_algebraMap, zero_mul, sub_zero, mul_zero, zero_add, involute.commutes]
  | add x y hx hy =>
    simp only [mul_add, map_add, LinearMap.add_apply, hx, hy, smul_add]
    abel
  | mul_ι b x hx =>
    change contractRight (gen a * (x * gen b)) e =
      gen a * contractRight (x * gen b) e + e a • involute (x * gen b)
    have hc (y : Ext H) : contractRight (y * gen b) e =
        e b • y - contractRight y e * gen b := contractRight_mul_ι _ _ _
    rw [← mul_assoc (gen a) x (gen b), hc, hc, hx]
    simp only [map_mul, involute_ι, mul_neg, smul_neg, add_mul,
      mul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel

lemma left_right_mul (e : Module.Dual ℤ H) (a : H) (x : Ext H) (ha : e a = 0) :
    contractLeft e (x * gen a) = contractLeft e x * gen a := by
  have hr : contractRight (gen a * reverse x) e = gen a * contractRight (reverse x) e := by
    rw [right_left_mul, ha, zero_smul, add_zero]
  have he := congrArg (fun y : Ext H => reverse y) hr
  simpa only [contractRight_eq, reverse_reverse, reverse.map_mul, reverse_ι] using he

lemma left_right_contraction (e f : Module.Dual ℤ H) (x : Ext H) :
    contractLeft e (contractRight x f) = contractRight (contractLeft e x) f := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [contractRight_algebraMap, contractLeft_algebraMap, map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
  | ι_mul x a hx =>
    change contractLeft e (contractRight (gen a * x) f) =
      contractRight (contractLeft e (gen a * x)) f
    simp only [right_left_mul, map_add, contractLeft_ι_mul, map_smul,
      left_involute, smul_neg, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, hx]
    abel

end OMA.X_arxiv_2303_06462

open OMA.X_arxiv_2303_06462

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_06462.main := by
  intro H _ a b
  constructor
  · intro x
    cases a with
    | inl e => exact ⟨contractLeft_contractLeft _ _, contractRight_contractRight _ _⟩
    | inr c =>
      constructor
      · change ExteriorAlgebra.ι ℤ c * (ExteriorAlgebra.ι ℤ c * x) = 0
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      · change (x * ExteriorAlgebra.ι ℤ c) * ExteriorAlgebra.ι ℤ c = 0
        rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]
  · intro h x
    cases a with
    | inl e =>
      cases b with
      | inl f =>
        exact ⟨contractLeft_comm _ _ _, contractRight_comm _ _ _, left_right_contraction _ _ _⟩
      | inr c =>
        change e c = 0 at h
        simp only [outgoing, incoming, contractLeft_ι_mul, contractRight_mul_ι, h,
          zero_smul, zero_sub, left_right_mul e c x h, and_self, eq_self]
    | inr c =>
      cases b with
      | inl e =>
        change e c = 0 at h
        simp only [outgoing, incoming, contractLeft_ι_mul, contractRight_mul_ι, h,
          zero_smul, zero_sub, neg_neg, right_left_mul, add_zero, and_self, eq_self]
      | inr d =>
        have hskew : ExteriorAlgebra.ι ℤ c * ExteriorAlgebra.ι ℤ d =
            -(ExteriorAlgebra.ι ℤ d * ExteriorAlgebra.ι ℤ c) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap c d)
        refine ⟨?_, ?_, ?_⟩
        · simp only [outgoing, ← mul_assoc, hskew, neg_mul]
        · change (x * ExteriorAlgebra.ι ℤ d) * ExteriorAlgebra.ι ℤ c =
              -((x * ExteriorAlgebra.ι ℤ c) * ExteriorAlgebra.ι ℤ d)
          rw [mul_assoc, mul_assoc, hskew, mul_neg, neg_neg]
        · exact (mul_assoc _ _ _).symm
