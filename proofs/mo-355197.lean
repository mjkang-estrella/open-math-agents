import OMAStatements.S_mo_355197

open LieAlgebra.SpecialLinear
open scoped Matrix
theorem OMA.solution : type_of% @OMA.S_mo_355197.main := by
  intro α ha
  let L := sl (Fin 2) ℂ
  let H : L := ⟨!![1,0;0,-1], by change Matrix.trace (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℂ) = 0; norm_num [Matrix.trace,Fin.sum_univ_two]⟩
  let E : L := ⟨!![0,1;0,0], by change Matrix.trace (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℂ) = 0; norm_num [Matrix.trace,Fin.sum_univ_two]⟩
  let F : L := ⟨!![0,0;1,0], by change Matrix.trace (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ) = 0; norm_num [Matrix.trace,Fin.sum_univ_two]⟩
  have tr (X : L) : X.1 0 0 + X.1 1 1 = 0 := by
    have h : Matrix.trace X.1 = 0 := X.property
    simpa [Matrix.trace, Fin.sum_univ_two] using h
  have atEntry (X Y : L) (i j : Fin 2) :
      ((α X).1 * Y.1 - Y.1 * (α X).1 + (X.1 * (α Y).1 - (α Y).1 * X.1)) i j = 0 :=
    congrArg (fun t : L => t.1 i j) (ha X Y)
  have tH := tr (α H)
  have tE := tr (α E)
  have tF := tr (α F)
  have qHE00 := atEntry H E 0 0
  have qHE01 := atEntry H E 0 1
  have qHE10 := atEntry H E 1 0
  have qHE11 := atEntry H E 1 1
  have qHF00 := atEntry H F 0 0
  have qHF01 := atEntry H F 0 1
  have qHF10 := atEntry H F 1 0
  have qHF11 := atEntry H F 1 1
  have qEF00 := atEntry E F 0 0
  have qEF01 := atEntry E F 0 1
  have qEF10 := atEntry E F 1 0
  have qEF11 := atEntry E F 1 1
  norm_num [H,E,F,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at qHE00 qHE01 qHE10 qHE11 qHF00 qHF01 qHF10 qHF11 qEF00 qEF01 qEF10 qEF11
  have zeroH : α H = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · change (α H).1 0 0 = 0
      linear_combination (2/4 : ℂ) * tH + (1/4 : ℂ) * qHE01 + (-1/4 : ℂ) * qHF10 + (-2/4 : ℂ) * qEF00
    · change (α H).1 0 1 = 0
      linear_combination (4/4 : ℂ) * qHF00
    · change (α H).1 1 0 = 0
      exact qHE00
    · change (α H).1 1 1 = 0
      linear_combination (2/4 : ℂ) * tH + (-1/4 : ℂ) * qHE01 + (1/4 : ℂ) * qHF10 + (2/4 : ℂ) * qEF00
  have zeroE : α E = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · change (α E).1 0 0 = 0
      linear_combination (2/4 : ℂ) * tE + (-2/4 : ℂ) * qEF10
    · change (α E).1 0 1 = 0
      linear_combination (1/4 : ℂ) * qHE01 + (1/4 : ℂ) * qHF10 + (2/4 : ℂ) * qEF00
    · change (α E).1 1 0 = 0
      linear_combination (-2/4 : ℂ) * qHE10
    · change (α E).1 1 1 = 0
      linear_combination (2/4 : ℂ) * tE + (2/4 : ℂ) * qEF10
  have zeroF : α F = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · change (α F).1 0 0 = 0
      linear_combination (2/4 : ℂ) * tF + (-2/4 : ℂ) * qEF01
    · change (α F).1 0 1 = 0
      exact qHF01
    · change (α F).1 1 0 = 0
      linear_combination (-1/4 : ℂ) * qHE01 + (-1/4 : ℂ) * qHF10 + (2/4 : ℂ) * qEF00
    · change (α F).1 1 1 = 0
      linear_combination (2/4 : ℂ) * tF + (2/4 : ℂ) * qEF01
  apply LinearMap.ext
  intro X
  have decomp : X = X.1 0 0 • H + X.1 0 1 • E + X.1 1 0 • F := by
    apply Subtype.ext
    ext i j
    change X.1 i j = (X.1 0 0 • H.1 + X.1 0 1 • E.1 + X.1 1 0 • F.1) i j
    fin_cases i <;> fin_cases j <;> norm_num [H,E,F] <;> linear_combination tr X
  calc α X = α (X.1 0 0 • H + X.1 0 1 • E + X.1 1 0 • F) := congrArg α decomp
       _ = 0 := by simp [zeroH,zeroE,zeroF]
