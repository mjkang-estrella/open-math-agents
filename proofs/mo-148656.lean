import OMAStatements.S_mo_148656

open OMA.S_mo_148656
open scoped BigOperators

namespace OMA.BrauerDegreeTwo

variable {K : Type} [Field K]

private abbrev a : Index := Sum.inl 0
private abbrev b : Index := Sum.inl 1
private abbrev c : Index := Sum.inr 0

private theorem contract_single (i j : Index) :
    (∑ p, ∑ q, form K p q * Matrix.single i j (1 : K) p q) = form K i j := by
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j]
    · simp
    · intro q hq
      simp [Matrix.single, Ne.symm hq]
  · intro p hp
    apply Finset.sum_eq_zero
    intro q _
    simp [Matrix.single, Ne.symm hp]

private theorem action_single (d : Fin 3 → K) (i j : Index) :
    brauerAction d (Matrix.single i j 1) =
      d 0 • Matrix.single i j 1 - d 1 • Matrix.single j i 1 -
        (d 2 * form K i j) • form K := by
  rw [brauerAction, contract_single, Matrix.transpose_single]

private theorem faithful : Function.Injective (brauerAction (K := K)) := by
  intro s t h
  have hab := congrFun h (Matrix.single a b 1)
  have hac := congrFun h (Matrix.single a c 1)
  rw [action_single, action_single] at hab hac
  have h0 := congrArg (fun X : Tensor K => X a b) hab
  have h1 := congrArg (fun X : Tensor K => X b a) hab
  have h2 := congrArg (fun X : Tensor K => X a c) hac
  simp [a, b, form, Matrix.J, Matrix.fromBlocks, Matrix.single] at h0 h1
  simp [a, c, form, Matrix.J, Matrix.fromBlocks, Matrix.single, h0] at h2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private def signAt (K : Type) [Field K] (i : Index) : K :=
  Sum.elim (fun k : Fin 3 => if k = 0 then -1 else 1)
    (fun k : Fin 3 => if k = 0 then -1 else 1) i

private def flip (K : Type) [Field K] : Matrix.symplecticGroup (Fin 3) K :=
  ⟨Matrix.diagonal (signAt K), SymplecticGroup.mem_iff.mpr (by
    ext i j
    simp only [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [signAt, Matrix.J, Matrix.fromBlocks])⟩

private theorem flip_highest : cong (flip K) (highest K) = -highest K := by
  ext i j
  simp only [cong, flip, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;> simp [signAt, highest, Matrix.single]

private def topVector (K : Type) [Field K] : weyl K :=
  ⟨highest K, Submodule.subset_span ⟨1, by simp [cong]⟩⟩

private theorem trivial_hom [CharP K 3] (f : weyl K →ₗ[K] K)
    (hf : ∀ (g : Matrix.symplecticGroup (Fin 3) K) (x y : weyl K),
      y.val = cong g x.val → f y = f x) : f = 0 := by
  have hneg := hf (flip K) (topVector K) (-topVector K) (by
    simpa [topVector] using (flip_highest (K := K)).symm)
  have htop : f (topVector K) = 0 := by
    rw [map_neg] at hneg
    have htwo : (2 : K) ≠ 0 := by
      have h := (CharP.cast_eq_zero_iff K 3 2).not.mpr (by decide : ¬ 3 ∣ (2 : ℕ))
      simpa using h
    have hz : (2 : K) * f (topVector K) = 0 := by linear_combination -hneg
    exact (mul_eq_zero.mp hz).resolve_left htwo
  ext x
  change f ⟨x.val, x.property⟩ = 0
  have hx : x.val ∈ Submodule.span K
      (Set.range fun g : Matrix.symplecticGroup (Fin 3) K => cong g (highest K)) := x.property
  refine Submodule.span_induction
    (p := fun X h => f ⟨X, h⟩ = 0) ?_ ?_ ?_ ?_ hx
  · intro v hv
    obtain ⟨g, rfl⟩ := hv
    exact (hf g (topVector K) _ rfl).trans htop
  · exact f.map_zero
  · intro u v hu hv hfu hfv
    rw [show (⟨u + v, _⟩ : weyl K) = ⟨u, hu⟩ + ⟨v, hv⟩ from rfl, map_add, hfu, hfv,
      add_zero]
  · intro r v hv hfv
    rw [show (⟨r • v, _⟩ : weyl K) = r • ⟨v, hv⟩ from rfl, map_smul, hfv, smul_zero]

end OMA.BrauerDegreeTwo

theorem OMA.solution : type_of% @OMA.S_mo_148656.main := by
  intro K _ _ _
  refine ⟨OMA.BrauerDegreeTwo.faithful, ⟨LinearMap.id, ?_, ?_⟩,
    OMA.BrauerDegreeTwo.trivial_hom⟩
  · intro h
    have he := DFunLike.congr_fun h (1 : K)
    simpa using he
  · intro d x
    have hs : (6 : K) = 0 := by
      have h := (CharP.cast_eq_zero_iff K 3 6).2 (by decide : 3 ∣ (6 : ℕ))
      simpa using h
    simp [columnCell, emptyCell, hs]
