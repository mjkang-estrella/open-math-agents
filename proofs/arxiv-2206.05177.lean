import OMAStatements.S_arxiv_2206_05177

open MvPolynomial OMA.S_arxiv_2206_05177

namespace OMA.X_arxiv_2206_05177

theorem sub_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a : Kqt) :
    emb N (C a * X i - X j) ≠ 0 := by
  intro h
  have hpoly : C a * X i - X j = 0 :=
    (IsFractionRing.injective (MvPolynomial (Fin N) Kqt) (FractionRing (MvPolynomial (Fin N) Kqt)))
      (show emb N (C a * X i - X j) = emb N 0 from h.trans (map_zero _).symm)
  classical
  have he := congrArg (eval fun k : Fin N => if k = j then (1 : Kqt) else 0) hpoly
  simpa [hij] using he

end OMA.X_arxiv_2206_05177

open OMA.X_arxiv_2206_05177

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05177.main := by
  intro N i hi f hf
  let a : Fin N := ⟨i, by omega⟩
  let b : Fin N := ⟨i + 1, hi⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  change emb N (C tpar * f) +
    emb N (C tpar * X a - X b) / emb N (X a - X b) *
      (emb N (rename (Equiv.swap a b) f) - emb N f) = emb N (C tpar * f) at hf
  have hden : emb N (X a - X b) ≠ 0 := by
    simpa using sub_ne hab (1 : Kqt)
  have hprod := add_left_cancel (hf.trans (add_zero _).symm)
  have hdiff := (mul_eq_zero.mp hprod).resolve_left (div_ne_zero (sub_ne hab tpar) hden)
  exact (IsFractionRing.injective (MvPolynomial (Fin N) Kqt) _) (sub_eq_zero.mp hdiff)
