import OMAStatements.S_mo_331944

open Finset MeasureTheory SimpleGraph OMA.S_mo_331944
open scoped BigOperators Classical

namespace OMA.X_mo_331944

private theorem card_class_le {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (degreeClass G k).card ≤ Fintype.card V := by
  classical
  exact (card_filter_le _ _).trans_eq card_univ

private theorem mass_norm {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ‖degreeMass G k‖ ≤ 1 := by
  unfold degreeMass
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases h : Fintype.card V = 0
  · simp [h]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr (by
      exact_mod_cast card_class_le G k)

private theorem degree_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) :
    ∑ v, G.degree v = 2*(Fintype.card V-1) := by
  classical
  rw [G.sum_degrees_eq_twice_card_edges]
  have h := hG.card_edgeFinset
  omega

private theorem mean_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (N : ℕ) (hN : Fintype.card V ≤ N) :
    ∑ j ∈ range N, (j:ℝ)*degreeMass G j = 2-2/(Fintype.card V:ℝ) := by
  classical
  letI : Nonempty V := hG.connected.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hm : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hmaps (v : V) (_ : v ∈ (univ : Finset V)) : G.degree v ∈ range N :=
    mem_range.mpr ((G.degree_lt_card_verts v).trans_le hN)
  have hf := sum_fiberwise_of_maps_to' hmaps (fun d : ℕ => (d:ℝ))
  simp only [sum_const,nsmul_eq_mul] at hf
  have hsum : ∑ v, (G.degree v : ℝ) = 2*((Fintype.card V:ℝ)-1) := by
    have hh := congrArg (fun m : ℕ => (m:ℝ)) (degree_sum G hG)
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (Nat.succ_le_iff.mpr hpos),
      Nat.cast_one] using hh
  unfold degreeMass
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  have he : (∑ j ∈ range N, (j:ℝ)*((degreeClass G j).card : ℝ)) =
      ∑ v, (G.degree v:ℝ) := by
    simpa only [degreeClass,mul_comm] using hf
  rw [he,hsum]
  field_simp
  <;> ring

private theorem class_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (k : ℕ) (hn : 2 < Fintype.card V) : (degreeClass G k).card < Fintype.card V := by
  classical
  by_contra! h
  have hfull : degreeClass G k = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa only [card_univ] using h)
  have hconst : ∀ v, G.degree v = k := by
    intro v
    have hv : v ∈ degreeClass G k := by rw [hfull]; exact mem_univ v
    exact (mem_filter.mp hv).2
  have hsum := degree_sum G hG
  simp only [hconst,sum_const,card_univ,nsmul_eq_mul] at hsum
  change Fintype.card V*k = 2*(Fintype.card V-1) at hsum
  by_cases hk : 2 ≤ k
  · have hle := Nat.mul_le_mul_left (Fintype.card V) hk
    rw [Nat.mul_comm _ 2,hsum] at hle
    omega
  · interval_cases k <;> simp at hsum <;> omega

private theorem degree_small {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (hn : Fintype.card V ≤ 2) (v : V) : G.degree v = Fintype.card V-1 := by
  classical
  have hle := G.degree_lt_card_verts v
  by_cases h : 1 < Fintype.card V
  · letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h
    have hp := hG.connected.preconnected.degree_pos_of_nontrivial v
    omega
  · omega

private theorem mass_small {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (hn : Fintype.card V ≤ 2) (j : ℕ) :
    degreeMass G j = if Fintype.card V-1=j then 1 else 0 := by
  classical
  letI : Nonempty V := hG.connected.nonempty
  have hc : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos.ne' : Fintype.card V ≠ 0)
  have he (v : V) : v ∈ degreeClass G j ↔ Fintype.card V-1=j := by
    unfold degreeClass
    rw [mem_filter,degree_small G hG hn]
    simp
  by_cases h : Fintype.card V-1=j
  · have hclass : degreeClass G j = univ := by
      ext v
      simp only [he,h,mem_univ]
    simp [degreeMass,hclass,h,hc]
  · have hclass : degreeClass G j = ∅ := by
      ext v
      simp only [he,h,notMem_empty]
    simp [degreeMass,hclass,h]

end OMA.X_mo_331944

open OMA.X_mo_331944

theorem OMA.solution : type_of% @OMA.S_mo_331944.main := by
  classical
  intro Ω _ μ ν _ _ n k w hw T hT S hS hμ hν
  have htree ω := (hT ω).1.1
  have hcard ω : Fintype.card ↥(degreeClass (T ω) k) ≤ n := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using card_class_le (T ω) k
  constructor
  · intro he
    by_contra! hn
    have hleft j : Integrable (fun ω => degreeMass (T ω) j) μ :=
      Integrable.of_bound (hμ j) 1 (Filter.Eventually.of_forall fun ω => mass_norm (T ω) j)
    have hright j : Integrable (fun ω => degreeMass (S ω) j) ν :=
      Integrable.of_bound (hν j) 1 (Filter.Eventually.of_forall fun ω => mass_norm (S ω) j)
    let L (ω : Ω) := ∑ j ∈ range n, (j:ℝ)*degreeMass (T ω) j
    let R (ω : Ω) := ∑ j ∈ range n, (j:ℝ)*degreeMass (S ω) j
    have hLR : (∫ ω, L ω ∂μ) = ∫ ω, R ω ∂ν := by
      dsimp only [L,R]
      rw [integral_finsetSum _ (fun j _ => (hleft j).const_mul _),
        integral_finsetSum _ (fun j _ => (hright j).const_mul _)]
      simp only [integral_const_mul,he]
    have hL (ω : Ω) : L ω = 2-2/(n:ℝ) := by
      simpa only [Fintype.card_fin] using mean_degree (T ω) (htree ω) n (by simp)
    have hRa : ∀ᵐ ω ∂ν, R ω ≤ 2-2/((n-1:ℕ):ℝ) := by
      filter_upwards [hS] with ω hω
      have hr := mean_degree (S ω) hω.2.1 n (hcard ω)
      change R ω = _ at hr
      rw [hr]
      apply sub_le_sub_left
      have hm : 0 < Fintype.card ↥(degreeClass (T ω) k) := by
        simpa only [Fintype.card_coe] using card_pos.mpr hω.1
      apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm)
      exact_mod_cast Nat.le_sub_one_of_lt (by
        simpa only [Fintype.card_coe,Fintype.card_fin] using
          class_lt (T ω) (htree ω) k (by simpa using hn))
    have hRi : Integrable R ν := integrable_finsetSum _ (fun j _ => (hright j).const_mul _)
    have hineq := integral_mono_ae hRi (integrable_const _) hRa
    have hstrict : (2:ℝ)-2/((n-1:ℕ):ℝ) < 2-2/(n:ℝ) := by
      apply sub_lt_sub_left
      apply div_lt_div_of_pos_left (by norm_num)
      · exact_mod_cast (by omega : 0 < n-1)
      · exact_mod_cast (by omega : n-1 < n)
    simp only [hL,integral_const,probReal_univ,one_smul] at hLR hineq
    exact (not_le_of_gt hstrict) (hLR.trans_le hineq)
  · intro hn j
    let c : ℝ := if n-1=j then 1 else 0
    have hL (ω : Ω) : degreeMass (T ω) j = c := by
      simpa only [c,Fintype.card_fin] using mass_small (T ω) (htree ω) (by simpa using hn) j
    have hR : ∀ᵐ ω ∂ν, degreeMass (S ω) j = c := by
      filter_upwards [hS] with ω hω
      obtain ⟨v,hv⟩ := hω.1
      have hk : n-1 = k := by
        have hh := (mem_filter.mp (show v ∈ degreeClass (T ω) k from hv)).2
        rw [degree_small (T ω) (htree ω) (by simpa using hn),Fintype.card_fin] at hh
        exact hh
      have hfull : degreeClass (T ω) k = univ := by
        ext u
        simp only [degreeClass,mem_filter,mem_univ,true_and]
        exact iff_true_intro ((degree_small (T ω) (htree ω) (by simpa using hn) u).trans (by simpa using hk))
      have hsz : Fintype.card ↥(degreeClass (T ω) k) = n := by
        rw [Fintype.card_coe,hfull,card_univ,Fintype.card_fin]
      simpa only [c,hsz] using mass_small (S ω) hω.2.1 (by simpa only [hsz] using hn) j
    rw [integral_congr_ae hR]
    simp only [hL,integral_const,probReal_univ,one_smul]
