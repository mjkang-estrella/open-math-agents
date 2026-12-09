import OMAStatements.S_mo_475363

open scoped MonoidAlgebra

namespace OMA.S_mo_475363

private def generator (i : Fin 3) : Demazure :=
  ⟨step i, Submonoid.subset_closure ⟨i, rfl⟩⟩

private def normalWord : Fin 24 → List (Fin 3) :=
  ![[], [2], [1], [1, 2], [2, 1], [1, 2, 1], [0], [2, 0], [0, 1], [0, 1, 2], [2, 0, 1], [0, 1, 2, 1], [1, 0], [1, 2, 0], [0, 1, 0], [0, 1, 2, 0], [1, 2, 0, 1], [0, 1, 2, 0, 1], [2, 1, 0], [1, 2, 1, 0], [2, 0, 1, 0], [0, 1, 2, 1, 0], [1, 2, 0, 1, 0], [0, 1, 2, 0, 1, 0]]

private def wordProduct (w : List (Fin 3)) : Demazure := (w.map generator).prod

private def normal (i : Fin 24) : Demazure := wordProduct (normalWord i)

private def act (d : Demazure) (w : Fin 24) : Fin 24 := d.val.unop w

private lemma act_mul (d e : Demazure) (w : Fin 24) :
    act (d * e) w = act e (act d w) := rfl

private lemma act_word (s : List (Fin 3)) (w : Fin 24) :
    act (wordProduct s) w = s.foldl stepTable w := by
  induction s generalizing w with
  | nil => rfl
  | cons i s ih =>
    change act (generator i * wordProduct s) w = _
    rw [act_mul, ih]
    rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma normal_at_identity : ∀ i : Fin 24, (normalWord i).foldl stepTable 0 = i := by
  decide

private lemma normal_injective : Function.Injective normal := by
  intro i j hij
  have h := congrArg (fun d => act d 0) hij
  simpa only [normal, act_word, normal_at_identity] using h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma step_certificate :
    ∀ (i : Fin 24) (j : Fin 3) (w : Fin 24),
      stepTable ((normalWord i).foldl stepTable w) j =
        (normalWord (stepTable i j)).foldl stepTable w := by
  decide

private lemma normal_step (i : Fin 24) (j : Fin 3) :
    normal i * generator j = normal (stepTable i j) := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  funext w
  change act (normal i * generator j) w = act (normal (stepTable i j)) w
  rw [act_mul]
  change stepTable (act (wordProduct (normalWord i)) w) j =
    act (wordProduct (normalWord (stepTable i j))) w
  simpa only [act_word] using step_certificate i j w

private lemma normal_word_mul (i : Fin 24) (s : List (Fin 3)) :
    normal i * wordProduct s = normal (s.foldl stepTable i) := by
  induction s generalizing i with
  | nil => exact mul_one _
  | cons j s ih =>
    change normal i * (generator j * wordProduct s) =
      normal (s.foldl stepTable (stepTable i j))
    rw [← mul_assoc, normal_step, ih]

private lemma normal_surjective : Function.Surjective normal := by
  rintro ⟨d, hd⟩
  induction hd using Submonoid.closure_induction_right with
  | one => exact ⟨0, rfl⟩
  | mul_right x hx y hy ih =>
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨i, hi⟩ := ih
    exact ⟨stepTable i j, (normal_step i j).symm.trans (congrArg (· * generator j) hi)⟩

private abbrev Coefficients := List (Fin 24 × ℤ)

private def multiply (s t : Coefficients) : Coefficients :=
  s.flatMap fun (i, x) => t.map fun (j, y) =>
    ((normalWord j).foldl stepTable i, x * y)

private def negate (s : Coefficients) : Coefficients :=
  s.map fun (i, z) => (i, -z)

private def weight (s : Coefficients) (i : Fin 24) : ℤ :=
  (s.map fun (j, z) => if j = i then z else 0).sum

section Field

variable (K : Type) [Field K]

private noncomputable def evaluate (s : Coefficients) : Hecke K :=
  (s.map fun (i, z) => MonoidAlgebra.single (normal i) (z : K)).sum

private lemma evaluate_cons (i : Fin 24) (z : ℤ) (s : Coefficients) :
    evaluate K ((i, z) :: s) = MonoidAlgebra.single (normal i) (z : K) + evaluate K s := rfl

private lemma evaluate_append (s t : Coefficients) :
    evaluate K (s ++ t) = evaluate K s + evaluate K t := by
  simp only [evaluate, List.map_append, List.sum_append]

private lemma evaluate_negate (s : Coefficients) : evaluate K (negate s) = -evaluate K s := by
  induction s with
  | nil => simp [negate, evaluate]
  | cons a s ih =>
    obtain ⟨i, z⟩ := a
    change evaluate K ((i, -z) :: negate s) = -evaluate K ((i, z) :: s)
    rw [evaluate_cons, evaluate_cons, ih, Int.cast_neg, MonoidAlgebra.single_neg, neg_add]

private lemma evaluate_multiply_single (i : Fin 24) (z : ℤ) (t : Coefficients) :
    evaluate K (t.map fun (j, y) => ((normalWord j).foldl stepTable i, z * y)) =
      MonoidAlgebra.single (normal i) (z : K) * evaluate K t := by
  induction t with
  | nil => simp [evaluate]
  | cons a t ih =>
    obtain ⟨j, y⟩ := a
    simp only [List.map_cons, evaluate_cons, mul_add, MonoidAlgebra.single_mul_single,
      Int.cast_mul, ih]
    rw [show normal i * normal j = _ from normal_word_mul i (normalWord j)]

private lemma evaluate_multiply (s t : Coefficients) :
    evaluate K (multiply s t) = evaluate K s * evaluate K t := by
  induction s with
  | nil => simp [multiply, evaluate]
  | cons a s ih =>
    obtain ⟨i, z⟩ := a
    change evaluate K ((t.map fun (j, y) => ((normalWord j).foldl stepTable i, z * y)) ++
      multiply s t) = _
    rw [evaluate_append, evaluate_multiply_single, ih, evaluate_cons, add_mul]

private lemma evaluate_coeff (s : Coefficients) (i : Fin 24) :
    (evaluate K s).coeff (normal i) = (weight s i : K) := by
  classical
  induction s with
  | nil => simp [evaluate, weight]
  | cons a s ih =>
    obtain ⟨j, z⟩ := a
    rw [evaluate_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    change _ = (((if j = i then z else 0) + weight s i : ℤ) : K)
    simp [Finsupp.single_apply, normal_injective.eq_iff]

private lemma evaluate_eq {s t : Coefficients} (h : ∀ i, weight s i = weight t i) :
    evaluate K s = evaluate K t := by
  ext d
  obtain ⟨i, rfl⟩ := normal_surjective d
  rw [evaluate_coeff, evaluate_coeff, h]

end Field

private def vertexVector : Fin 8 → Coefficients :=
  ![
    [(0, 1), (1, -1), (2, -1), (3, 1), (4, 1), (5, -1), (6, -1), (7, 1), (8, 1), (9, -1), (10, -1), (11, 1), (12, 1), (13, -1), (14, -1), (15, 1), (16, 1), (17, -1), (18, -1), (19, 1), (20, 1), (21, -1), (22, -1), (23, 1)],
    [(6, 1), (7, -1), (8, -1), (9, 1), (10, 1), (11, -1)],
    [(2, 1), (3, -1), (10, -1), (11, 1), (12, -1), (13, 1), (16, -1), (17, 1), (20, 1), (21, -1), (22, 1), (23, -1)],
    [(14, 1), (15, -1)],
    [(1, 1), (4, -1), (7, -1), (10, 1), (18, 1), (20, -1)],
    [(7, 1), (11, -1), (20, -1), (21, 2), (23, -1)],
    [(5, 1), (19, -1)],
    [(23, 1)]
  ]

private def arrowVector : Fin 10 → Coefficients :=
  ![
    [(8, 1), (9, -1), (10, -1), (11, 1), (14, -1), (15, 1), (20, 1), (21, -1)],
    [(12, 1), (13, -1), (14, -1), (15, 1), (16, 1), (17, -1)],
    [(3, 1), (5, -1), (13, -1), (16, 1), (19, 1), (22, -1)],
    [(4, 1), (5, -1), (10, -1), (11, 1), (18, -1), (19, 1), (20, 1), (21, -1)],
    [(15, 1), (17, -1)],
    [(20, 1), (21, -1)],
    [(11, 1), (21, -1)],
    [(19, 1), (22, -1)],
    [(13, 1), (15, -1), (19, -1), (21, 1)],
    [(10, 1), (11, -1), (20, -1), (21, 1)]
  ]

private def pathVector : Fin 6 → Coefficients :=
  ![
    [(9, 1), (11, -1), (15, -1), (17, 1), (21, 1), (23, -1)],
    [(18, 1), (19, -1), (20, -1), (21, 1), (22, 1), (23, -1)],
    [(17, 1), (23, -1)],
    [(22, 1), (23, -1)],
    [(16, -1), (17, 1), (22, 1), (23, -1)],
    [(21, 1), (23, -1)]
  ]

private def permutationCoordinates : Fin 24 → Coefficients :=
  ![
    [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)],
    [(4, 1), (5, 1), (6, 1), (7, 1), (11, 1), (13, 1)],
    [(2, 1), (3, 1), (6, 1), (7, 1), (9, 1), (10, 1), (12, 1), (15, 1), (16, 1), (17, 1), (22, 1), (23, -1)],
    [(6, 1), (7, 1), (10, 1), (12, 1), (15, 1), (16, 1), (21, 1), (22, 1), (23, -1)],
    [(6, 1), (7, 1), (11, 1), (13, 1), (15, 1), (17, 1), (19, 1)],
    [(6, 1), (7, 1), (15, 1), (21, 1)],
    [(1, 1), (3, 1), (5, 1), (7, 1), (8, 1), (14, 1)],
    [(5, 1), (7, 1), (13, 1), (14, 1)],
    [(3, 1), (7, 1), (8, 1), (12, 1), (14, 1), (17, 1), (18, 1)],
    [(7, 1), (12, 1), (14, 1), (18, 1)],
    [(7, 1), (13, 1), (14, 1), (17, 1), (23, 1)],
    [(7, 1), (14, 1), (23, 1)],
    [(3, 1), (7, 1), (9, 1), (12, 1), (15, 1), (16, 1), (20, 1), (22, 1), (23, -1)],
    [(7, 1), (12, 1), (15, 1), (16, 1), (20, 1), (21, 1), (23, -1)],
    [(3, 1), (7, 1), (12, 1), (20, 1)],
    [(7, 1), (12, 1), (20, 1)],
    [(7, 1), (20, 1), (21, 1), (22, -1)],
    [(7, 1), (20, 1)],
    [(7, 1), (13, 1), (15, 1), (19, 1)],
    [(7, 1), (15, 1), (21, 1)],
    [(7, 1), (13, 1), (23, 1)],
    [(7, 1), (23, 1)],
    [(7, 1), (21, 1)],
    [(7, 1)]
  ]

private abbrev PathIndex := Fin 8 ⊕ (Fin 10 ⊕ Fin 6)

private def pathIndex : PathIndex ≃ Fin 24 :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

private def basisVector : PathIndex → Coefficients
  | .inl i => vertexVector i
  | .inr (.inl i) => arrowVector i
  | .inr (.inr i) => pathVector i

private def scale (z : ℤ) (s : Coefficients) : Coefficients :=
  s.map fun (i, a) => (i, z * a)

private def linearCombination (s : Coefficients) : Coefficients :=
  s.flatMap fun (i, z) => scale z (basisVector (pathIndex.symm i))

private def allVertices : Coefficients := (List.finRange 8).flatMap vertexVector

private def arrowResult (i j : Fin 10) : Coefficients :=
  match arrowProduct i j with
  | none => []
  | some (positive, k) => if positive then pathVector k else negate (pathVector k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma vertex_sum_certificate :
    ∀ i : Fin 24, weight allVertices i = weight [(0, 1)] i := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma vertex_product_certificate : ∀ (i j : Fin 8) (k : Fin 24),
    weight (multiply (vertexVector i) (vertexVector j)) k =
      weight (if i = j then vertexVector i else []) k := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma source_certificate : ∀ (i : Fin 10) (k : Fin 24),
    weight (multiply (vertexVector (src i)) (arrowVector i)) k = weight (arrowVector i) k := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma target_certificate : ∀ (i : Fin 10) (k : Fin 24),
    weight (multiply (arrowVector i) (vertexVector (dst i))) k = weight (arrowVector i) k := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma path_certificate : ∀ (i : Fin 6) (k : Fin 24),
    weight (multiply (arrowVector (firstArrow i)) (arrowVector (secondArrow i))) k =
      weight (pathVector i) k := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma quadratic_certificate : ∀ (i j : Fin 10) (k : Fin 24),
    weight (multiply (arrowVector i) (arrowVector j)) k = weight (arrowResult i j) k := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cubic_certificate : ∀ (i : Fin 6) (j : Fin 10) (k : Fin 24),
    weight (multiply (pathVector i) (arrowVector j)) k = weight [] k := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma spanning_certificate : ∀ (i k : Fin 24),
    weight (linearCombination (permutationCoordinates i)) k = weight [(i, 1)] k := by
  decide

section Field

variable (K : Type) [Field K]

private lemma evaluate_flatMap {ι : Type} (s : List ι) (f : ι → Coefficients) :
    evaluate K (s.flatMap f) = (s.map fun i => evaluate K (f i)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons, evaluate_append, ih, List.map_cons, List.sum_cons]

private lemma evaluate_scale (z : ℤ) (s : Coefficients) :
    evaluate K (scale z s) = (z : K) • evaluate K s := by
  induction s with
  | nil => simp [scale, evaluate]
  | cons a s ih =>
    obtain ⟨i, y⟩ := a
    change evaluate K ((i, z * y) :: scale z s) = (z : K) • evaluate K ((i, y) :: s)
    rw [evaluate_cons, evaluate_cons, ih, smul_add, MonoidAlgebra.smul_single', Int.cast_mul]

private lemma combination_mem (s : Coefficients) :
    evaluate K (linearCombination s) ∈
      Submodule.span K (Set.range (evaluate K ∘ basisVector)) := by
  induction s with
  | nil => exact Submodule.zero_mem _
  | cons a s ih =>
    obtain ⟨i, z⟩ := a
    change evaluate K (scale z (basisVector (pathIndex.symm i)) ++ linearCombination s) ∈ _
    rw [evaluate_append, evaluate_scale]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨pathIndex.symm i, rfl⟩)) ih

private lemma basis_spans :
    ⊤ ≤ Submodule.span K (Set.range (evaluate K ∘ basisVector)) := by
  rw [← (MonoidAlgebra.basis Demazure K).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨d, rfl⟩
  obtain ⟨i, rfl⟩ := normal_surjective d
  rw [MonoidAlgebra.basis_apply]
  have h := evaluate_eq K (spanning_certificate i)
  have hsingle : evaluate K [(i, 1)] = MonoidAlgebra.single (normal i) (1 : K) := by
    simp [evaluate]
  rw [← hsingle, ← h]
  exact combination_mem K _

private noncomputable def quiverBasis : Module.Basis PathIndex K (Hecke K) := by
  classical
  let e := Equiv.ofBijective normal ⟨normal_injective, normal_surjective⟩
  letI := Fintype.ofEquiv (Fin 24) e
  apply basisOfTopLeSpanOfCardEqFinrank (evaluate K ∘ basisVector) (basis_spans K)
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis Demazure K)]
  exact Fintype.card_congr (pathIndex.trans e)

private lemma quiverBasis_apply (i : PathIndex) :
    quiverBasis K i = evaluate K (basisVector i) := by
  simp [quiverBasis]

private lemma vertex_sum :
    (∑ i, evaluate K (vertexVector i)) = 1 := by
  have h := evaluate_eq K vertex_sum_certificate
  have h1 : evaluate K [(0, 1)] = 1 := by
    simp [evaluate, show normal 0 = 1 from rfl, MonoidAlgebra.one_def]
  rw [h1] at h
  rw [← h, allVertices, evaluate_flatMap, ← List.sum_ofFn]
  simp [List.finRange]

private lemma vertex_mul (i j : Fin 8) :
    evaluate K (vertexVector i) * evaluate K (vertexVector j) =
      if i = j then evaluate K (vertexVector i) else 0 := by
  rw [← evaluate_multiply]
  have h := evaluate_eq K (vertex_product_certificate i j)
  by_cases hij : i = j <;> simpa [hij, evaluate] using h

private lemma vertex_arrow (i : Fin 10) :
    evaluate K (vertexVector (src i)) * evaluate K (arrowVector i) *
      evaluate K (vertexVector (dst i)) = evaluate K (arrowVector i) := by
  rw [← evaluate_multiply, evaluate_eq K (source_certificate i),
    ← evaluate_multiply, evaluate_eq K (target_certificate i)]

private lemma path_evaluation (i : Fin 6) :
    twoStep (evaluate K ∘ arrowVector) i = evaluate K (pathVector i) := by
  change evaluate K (arrowVector (firstArrow i)) * evaluate K (arrowVector (secondArrow i)) = _
  rw [← evaluate_multiply]
  exact evaluate_eq K (path_certificate i)

private lemma arrowResult_eval (i j : Fin 10) :
    evaluate K (arrowResult i j) = arrowValue (evaluate K ∘ arrowVector) i j := by
  unfold arrowResult arrowValue
  cases h : arrowProduct i j with
  | none => rfl
  | some data =>
    obtain ⟨positive, k⟩ := data
    cases positive <;> simp [evaluate_negate, path_evaluation]

private lemma arrow_mul (i j : Fin 10) :
    evaluate K (arrowVector i) * evaluate K (arrowVector j) =
      arrowValue (evaluate K ∘ arrowVector) i j := by
  rw [← evaluate_multiply, evaluate_eq K (quadratic_certificate i j), arrowResult_eval]

private lemma arrow_cubic (i j k : Fin 10) :
    evaluate K (arrowVector i) * evaluate K (arrowVector j) *
      evaluate K (arrowVector k) = 0 := by
  rw [← evaluate_multiply, evaluate_eq K (quadratic_certificate i j)]
  unfold arrowResult
  cases h : arrowProduct i j with
  | none => simp [evaluate]
  | some data =>
    obtain ⟨positive, p⟩ := data
    have hp : evaluate K (pathVector p) * evaluate K (arrowVector k) = 0 := by
      rw [← evaluate_multiply, evaluate_eq K (cubic_certificate p k)]
      rfl
    cases positive <;> simp [evaluate_negate, hp]

end Field

end OMA.S_mo_475363

open OMA.S_mo_475363

theorem OMA.solution : type_of% @OMA.S_mo_475363.main := by
  intro K _
  exact ⟨evaluate K ∘ vertexVector, evaluate K ∘ arrowVector, quiverBasis K,
    fun i => quiverBasis_apply K (.inl i),
    fun i => quiverBasis_apply K (.inr (.inl i)),
    fun i => (quiverBasis_apply K (.inr (.inr i))).trans (path_evaluation K i).symm,
    vertex_sum K, vertex_mul K, vertex_arrow K, arrow_mul K, arrow_cubic K⟩
