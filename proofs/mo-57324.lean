import OMAStatements.S_mo_57324

namespace OMA.X_mo_57324

open OMA.S_mo_57324 Polynomial
open scoped BigOperators

variable {F : Type*} [Field F]

private theorem value_unique {n d : VarPoly F} (hd : d ≠ 0)
    {x : I → AlgebraicClosure F} {v w : AlgebraicClosure F}
    (hv : hasValue n d x v) (hw : hasValue n d x w) : v = w := by
  let ev := MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x
  obtain ⟨p, q, hpq, hq, hv⟩ := hv
  obtain ⟨p', q', hpq', hq', hw⟩ := hw
  change ev q ≠ 0 at hq
  change ev q' ≠ 0 at hq'
  change ev p = v * ev q at hv
  change ev p' = w * ev q' at hw
  have hcross : p * q' = p' * q := by
    apply mul_right_cancel₀ hd
    calc
      p * q' * d = (p * d) * q' := by ring
      _ = (n * q) * q' := by rw [hpq]
      _ = (n * q') * q := by ring
      _ = (p' * d) * q := by rw [hpq']
      _ = p' * q * d := by ring
  have h := congrArg ev hcross
  rw [map_mul, map_mul, hv, hw] at h
  apply mul_right_cancel₀ (mul_ne_zero hq hq')
  linear_combination h

private theorem value_rename {n d : VarPoly F} (hd : d ≠ 0)
    (g : G) (hg : fixesFraction n d g)
    (x : I → AlgebraicClosure F) (w : AlgebraicClosure F)
    (hw : hasValue n d (fun j => x (g j)) w) : hasValue n d x w := by
  let R := MvPolynomial.rename (R := F) (fun j => g j)
  change R n * d = n * R d at hg
  obtain ⟨p, q, hpq, hq, hw⟩ := hw
  refine ⟨R p, R q, ?_, ?_, ?_⟩
  · have hRd : R d ≠ 0 := fun h => hd (MvPolynomial.rename_injective (fun j => g j) g.injective
      (show R d = R 0 by simpa only [map_zero] using h))
    have h := congrArg R hpq
    rw [map_mul, map_mul] at h
    apply mul_right_cancel₀ hRd
    calc
      n * R q * R d = (n * R d) * R q := by ring
      _ = (R n * d) * R q := by rw [hg]
      _ = (R n * R q) * d := by ring
      _ = (R p * R d) * d := by rw [h]
      _ = R p * d * R d := by ring
  · simpa only [R, MvPolynomial.eval₂Hom_rename, Function.comp_def] using hq
  · simpa only [R, MvPolynomial.eval₂Hom_rename, Function.comp_def] using hw

private theorem single_root {c : AlgebraicClosure F} (hc : c ≠ 0)
    {b : I → AlgebraicClosure F} (hb : ∀ i, b i = b 0)
    (z : AlgebraicClosure F) (h : (rootPoly c b).eval z = 0) : z = b 0 := by
  have heq : b = fun _ => b 0 := funext hb
  rw [heq] at h
  simpa [rootPoly, eval_prod, hc, sub_eq_zero] using h

theorem result (F : Type*) [Field F] : ¬ hasInvolution F := by
  classical
  rintro ⟨n, d, H, r, T, hd, hfix, _, htrans, _, _, hT⟩
  let aF : I → F := fun j => if j = 0 then 1 else 0
  let P := ∏ j : I, (X - C (aF j))
  let a : I → AlgebraicClosure F := fun j => if j = 0 then 1 else 0
  let ι := algebraMap F (AlgebraicClosure F)
  have hMonic : P.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (aF j)
  have hDeg : P.natDegree = 6 := by
    dsimp only [P]
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (aF j))]
    simp
  have hMap : P.map ι = rootPoly (ι P.leadingCoeff) a := by
    simp only [hMonic.leadingCoeff, map_one, rootPoly, one_mul, P, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [a, aF]
    split <;> simp
  obtain ⟨hTDeg, hInv, hFirst⟩ := hT P hDeg
  obtain ⟨b, hb, hB⟩ := hFirst a hMap
  have hbConst : ∀ i, b i = b 0 := by
    intro i
    obtain ⟨g, hg⟩ := htrans ((r i).symm 0) ((r 0).symm 0)
    have hInput : (fun j => a (r i j)) = fun j => a (r 0 ((g : G) j)) := by
      funext j
      have heq : r i j = 0 ↔ r 0 ((g : G) j) = 0 := by
        constructor
        · intro h
          have hj : j = (r i).symm 0 := (r i).injective (by simpa using h)
          rw [hj, hg, Equiv.apply_symm_apply]
        · intro h
          have hj : (g : G) j = (r 0).symm 0 := (r 0).injective (by simpa using h)
          rw [← hg] at hj
          rw [(g : G).injective hj, Equiv.apply_symm_apply]
      simp [a, heq]
    apply value_unique hd (hw := hb 0)
    have hv := hb i
    rw [hInput] at hv
    exact value_rename hd (g : G) ((hfix _).mp g.property) _ _ hv
  obtain ⟨b', hb', hB'⟩ := (hT (T P) hTDeg).2.2 b hB
  have hbConst' : ∀ i, b' i = b' 0 := by
    intro i
    have hInput : (fun j => b (r i j)) = fun j => b (r 0 j) := by
      funext j
      rw [hbConst (r i j), hbConst (r 0 j)]
    apply value_unique hd (hw := hb' 0)
    simpa only [hInput] using hb' i
  rw [hInv] at hB'
  have hcoeff : ι P.leadingCoeff ≠ 0 := by simp [hMonic.leadingCoeff]
  have hroot (j : I) : (rootPoly (ι P.leadingCoeff) b').eval (a j) = 0 := by
    rw [← hB', hMap]
    simp only [rootPoly, eval_mul, eval_C, eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp)]
    simp
  have hz := single_root hcoeff hbConst' (a 0) (hroot 0)
  have ho := single_root hcoeff hbConst' (a 1) (hroot 1)
  have : (1 : AlgebraicClosure F) = 0 := by
    simpa [a] using hz.trans ho.symm
  exact one_ne_zero this

end OMA.X_mo_57324

theorem OMA.solution : type_of% @OMA.S_mo_57324.main := by
  rintro ⟨F, hF, h⟩
  exact OMA.X_mo_57324.result F h
