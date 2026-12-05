import OMAStatements.S_mo_430298

open OMA.S_mo_430298 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_430298.main := by
  intro V _ _ _ K hK r _
  let S := MatrixAffineMaps K hK ℂ
  let T := MatrixAffineMaps K hK (Matrix (Fin (r:ℕ)) (Fin (r:ℕ)) ℂ)
  let into (F : Matrix (Fin (r:ℕ)) (Fin (r:ℕ)) S) : T :=
    ⟨fun n x i j => Matrix.of fun a b => (F a b).val n x i j,by
      constructor
      · exact continuous_matrix fun i j => continuous_matrix fun a b =>
          ((F a b).property.1).matrix_elem i j
      · intro k m n A ha x
        funext i j a b
        have h := congrFun (congrFun ((F a b).property.2 k m n A ha x) i) j
        simpa only [BlockCombine,Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,Pi.smul_apply] using h⟩
  let out (F : T) : Matrix (Fin (r:ℕ)) (Fin (r:ℕ)) S :=
    fun a b => ⟨fun n x i j => F.val n x i j a b,by
      constructor
      · exact continuous_matrix fun i j => (F.property.1.matrix_elem i j).matrix_elem a b
      · intro k m n A ha x
        funext i j
        have h := congrFun (congrFun (congrFun (congrFun (F.property.2 k m n A ha x) i) j) a) b
        simpa only [BlockCombine,Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,Pi.smul_apply] using h⟩
  refine ⟨⟨into,out,?_,?_⟩,?_⟩
  · intro F
    funext a b
    apply Subtype.ext
    rfl
  · intro F
    apply Subtype.ext
    rfl
  · intros
    rfl
