import OMAStatements.S_mo_457987

open scoped BigOperators

namespace HS

abbrev V := ZMod 5 × ZMod 5 × ZMod 4

def scale (k : ZMod 4) : ZMod 5 := 3 ^ k.val

theorem scale_add (a b : ZMod 4) : scale (a + b) = scale a * scale b := by
  revert a b
  decide

theorem scale_zero : scale 0 = 1 := by decide

def move (t x : V) : V :=
  (t.1 + scale t.2.2 * x.1, t.2.1 + x.2.1, t.2.2 + x.2.2)

def diff (x y : V) : V :=
  (scale (-x.2.2) * (y.1 - x.1), y.2.1 - x.2.1, y.2.2 - x.2.2)

theorem move_assoc (t x y : V) : move t (move x y) = move (move t x) y := by
  rcases t with ⟨a,b,c⟩
  rcases x with ⟨u,v,w⟩
  rcases y with ⟨l,m,n⟩
  simp only [move, scale_add, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem move_zero (x : V) : move 0 x = x := by
  rcases x with ⟨a,b,c⟩
  simp [move, scale_zero]

theorem move_diff (x y : V) : move x (diff x y) = y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨u,v,w⟩
  have hs : scale c * scale (-c) = 1 := by rw [← scale_add, add_neg_cancel, scale_zero]
  simp only [move, diff, ← mul_assoc, hs, one_mul, add_sub_cancel]

theorem diff_move (x y : V) : diff x (move x y) = y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨u,v,w⟩
  have hs : scale (-c) * scale c = 1 := by rw [← scale_add, neg_add_cancel, scale_zero]
  simp [move, diff, ← mul_assoc, hs]

theorem move_self (x : V) : move x 0 = x := by
  rcases x with ⟨a,b,c⟩
  simp [move]

def shift (x : V) : V ≃ V where
  toFun := move x
  invFun := diff x
  left_inv := diff_move x
  right_inv := move_diff x

theorem diff_zero (x : V) : diff 0 x = x := by
  simpa only [move_zero] using diff_move 0 x

theorem diff_self (x : V) : diff x x = 0 := by
  simpa only [move_self] using diff_move x 0

theorem diff_shift (t x y : V) : diff (move t x) (move t y) = diff x y := by
  apply (shift (move t x)).injective
  change move (move t x) (diff (move t x) (move t y)) = move (move t x) (diff x y)
  rw [move_diff, ← move_assoc, move_diff]

def neighbors : List V :=
  [(1,0,0), (4,0,0), (0,1,1), (0,4,1), (2,0,1), (4,2,1), (4,3,1),
   (0,1,2), (0,4,2), (1,2,2), (1,3,2), (2,0,2), (3,1,2), (3,2,2),
   (3,3,2), (3,4,2), (4,0,2), (0,1,3), (0,4,3), (1,0,3), (2,2,3), (2,3,3)]

def isNeighbor (x : V) : Bool :=
  Nat.testBit 44721879409003216450019655698 (x.1.val + 5 * x.2.1.val + 25 * x.2.2.val)

theorem isNeighbor_iff : ∀ x : V, isNeighbor x = true ↔ x ∈ neighbors := by decide

def color (x y : V) : Fin 3 :=
  if x = y then 0 else if isNeighbor (diff x y) then 1 else 2

theorem color_shift (t x y : V) : color (move t x) (move t y) = color x y := by
  have he : move t x = move t y ↔ x = y := (shift t).injective.eq_iff
  simp [color, he, diff_shift]

theorem color_normalize (x y : V) : color x y = color 0 (diff x y) := by
  simpa only [move_self, move_diff] using color_shift x 0 (diff x y)

theorem color_diag (x y : V) : color x y = 0 ↔ x = y := by
  by_cases h : x = y
  · simp [color, h]
  · simp only [color, h, ↓reduceIte, iff_false]
    split <;> decide

theorem color_symm_at_zero : ∀ t : V, color 0 t = color t 0 := by decide

theorem color_symm (x y : V) : color x y = color y x := by
  have h := color_shift x (diff x y) 0
  rw [move_diff, move_self] at h
  rw [color_normalize, h, color_symm_at_zero]

def localCounts (i j : Fin 3) (v : V) : ℕ :=
  (Finset.univ.filter (fun z => color 0 z = i ∧ color z v = j)).card

def counts : Fin 3 → Fin 3 → Fin 3 → ℕ := fun k =>
  (![![![1,0,0], ![0,22,0], ![0,0,77]],
      ![![0,1,0], ![1,0,21], ![0,21,56]],
      ![![0,0,1], ![0,6,16], ![1,16,60]]] :
    Fin 3 → Fin 3 → Fin 3 → ℕ) k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem counts_correct (i j : Fin 3) :
    ∀ v : V, localCounts i j v = counts (color 0 v) i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem counts_swap (i j k : Fin 3) : counts k i j = counts k j i := by
  revert i j k
  decide

theorem translateCounts (i j : Fin 3) (x y : V) :
    (Finset.univ.filter (fun z => color x z = i ∧ color z y = j)).card =
      localCounts i j (diff x y) := by
  unfold localCounts
  apply Finset.card_bij (fun z _ => diff x z)
  · intro z hz
    simpa [Finset.mem_filter, ← color_normalize,
      ← color_shift x (diff x z) (diff x y), move_diff] using hz
  · intro a _ b _ h
    exact (shift x).symm.injective h
  · intro b hb
    refine ⟨move x b, ?_, diff_move x b⟩
    simpa [Finset.mem_filter, ← color_shift x 0 b,
      ← color_shift x b (diff x y), move_self, move_diff] using hb
def vindex (x : V) : ℕ :=
  x.1.val + 5 * x.2.1.val + 25 * x.2.2.val

def fromIndex (i : ℕ) : V := ((i % 5 : ℕ), (i / 5 % 5 : ℕ), (i / 25 : ℕ))

def permTable : Fin 2 → Array ℕ := ![#[0, 52, 40, 57, 58, 34, 64, 23, 72, 71, 36, 62, 25, 67, 90, 33, 96, 49, 69, 65, 29, 74, 48, 86, 50, 98, 94, 68, 35, 91, 73, 82, 89, 12, 59, 97, 60, 56, 17, 76, 75, 85, 77, 41, 54, 63, 51, 83, 8, 81, 93, 6, 45, 88, 1, 95, 24, 20, 87, 32, 78, 27, 22, 92, 16, 99, 4, 3, 66, 19, 70, 14, 10, 80, 9, 15, 44, 53, 42, 5, 39, 7, 84, 37, 46, 31, 38, 61, 11, 18, 2, 13, 55, 47, 43, 30, 26, 79, 21, 28], #[0, 66, 67, 41, 95, 89, 69, 99, 35, 38, 56, 20, 74, 16, 57, 51, 10, 62, 42, 81, 33, 91, 28, 60, 88, 53, 32, 54, 5, 18, 55, 82, 22, 43, 31, 46, 14, 7, 72, 70, 3, 47, 79, 64, 45, 39, 29, 78, 93, 26, 19, 15, 58, 13, 68, 1, 96, 37, 92, 40, 25, 80, 36, 87, 11, 97, 61, 8, 30, 21, 4, 86, 24, 44, 65, 59, 27, 23, 90, 85, 76, 34, 6, 71, 98, 2, 49, 63, 94, 83, 84, 50, 73, 17, 12, 52, 77, 9, 75, 48]]
def invTable : Fin 2 → Array ℕ := ![#[0, 54, 90, 67, 66, 79, 51, 81, 48, 74, 72, 88, 33, 91, 71, 75, 64, 38, 89, 69, 57, 98, 62, 7, 56, 12, 96, 61, 99, 20, 95, 85, 59, 15, 5, 28, 10, 83, 86, 80, 2, 43, 78, 94, 76, 52, 84, 93, 22, 17, 24, 46, 1, 77, 44, 92, 37, 3, 4, 34, 36, 87, 11, 45, 6, 19, 68, 13, 27, 18, 70, 9, 8, 30, 21, 40, 39, 42, 60, 97, 73, 49, 31, 47, 82, 41, 23, 58, 53, 32, 14, 29, 63, 50, 26, 55, 16, 35, 25, 65], #[0, 55, 85, 40, 70, 28, 82, 37, 67, 97, 16, 64, 94, 53, 36, 51, 13, 93, 29, 50, 11, 69, 32, 77, 72, 60, 49, 76, 22, 46, 68, 34, 26, 20, 81, 8, 62, 57, 9, 45, 59, 3, 18, 33, 73, 44, 35, 41, 99, 86, 91, 15, 95, 25, 27, 30, 10, 14, 52, 75, 23, 66, 17, 87, 43, 74, 1, 2, 54, 6, 39, 83, 38, 92, 12, 98, 80, 96, 47, 42, 61, 19, 31, 89, 90, 79, 71, 63, 24, 5, 78, 21, 58, 48, 88, 4, 56, 65, 84, 7]]

def permFn (i : Fin 2) (x : V) : V :=
  fromIndex ((permTable i).getD (vindex x) 0)

def invFn (i : Fin 2) (x : V) : V :=
  fromIndex ((invTable i).getD (vindex x) 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def perm (i : Fin 2) : V ≃ V where
  toFun := permFn i
  invFun := invFn i
  left_inv := by
    fin_cases i <;> (show ∀ x, invFn _ (permFn _ x) = x; decide)
  right_inv := by
    fin_cases i <;> (show ∀ x, permFn _ (invFn _ x) = x; decide)

theorem perm_zero (i : Fin 2) : perm i 0 = 0 := by revert i; decide

def permEdgeCheck (i : Fin 2) (x : V) : Bool :=
  neighbors.all (fun d => color (perm i x) (perm i (move x d)) == 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem permEdgeCheck_correct (i : Fin 2) : ∀ x : V, permEdgeCheck i x = true := by
  fin_cases i <;> decide

theorem perm_edges (i : Fin 2) (x y : V) (h : color x y = 1) :
    color (perm i x) (perm i y) = 1 := by
  have hd : diff x y ∈ neighbors := by
    unfold color at h
    split at h
    · contradiction
    split at h
    · exact isNeighbor_iff _ |>.1 (by assumption)
    · contradiction
  have hc := permEdgeCheck_correct i x
  unfold permEdgeCheck at hc
  simpa [move_diff] using (List.all_eq_true.mp hc _ hd)

def seed (x : V) : V := ![(0 : V), (1,0,0), (2,0,0)] (color 0 x)

def words : Array (List (Fin 2)) := #[[], [], [], [0, 1], [1, 0], [1, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0], [0, 1, 0, 1, 1], [1, 1], [1, 1, 1, 0, 1], [1, 1, 0, 0], [1, 1, 0, 1, 1, 0], [0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 1], [0, 0, 0], [0, 0, 0, 0, 1, 1, 0], [1, 1, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0, 0], [1, 1, 0, 1, 0, 1], [0, 1, 0, 0], [0, 0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0], [1, 1, 0, 1], [0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 1, 0], [1, 1, 0], [0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 0], [1, 0, 1, 0], [0, 1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0], [1, 1, 1], [1, 1, 0, 0, 0], [0, 1, 0, 1], [1, 1, 1, 0, 1, 1], [0, 0, 1], [0], [0, 1, 1], [0, 1, 1, 1, 1, 0], [0, 0, 0, 0, 1], [0, 0, 1, 0, 0], [0, 0], [1, 1, 1, 1], [0, 1, 1, 1], [0, 0, 1, 0, 1, 0], [0, 1, 0, 1, 1, 0, 0, 1], [1, 1, 0, 1, 0], [0, 0, 0, 1], [0], [0, 0, 0, 0, 0, 0, 1], [1, 1, 0, 1], [0, 1, 1, 0], [0, 1, 0, 1, 0], [0, 1, 0], [0, 1], [0, 0, 1], [1, 1, 0, 0, 0, 0], [1, 1], [1, 1, 0, 1, 1, 0, 0], [0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 1], [1], [1], [1, 1, 0, 0], [0, 0, 0, 1, 0, 1], [0, 0, 1, 1], [0, 1, 1, 1, 0, 1], [1, 1, 0], [0, 1, 1, 1], [0, 0, 0, 0, 0, 1], [0, 0], [0, 0, 1, 0], [0, 1, 0, 1, 0, 1, 1], [0, 1, 1, 1, 1], [1, 1, 1, 0, 0], [1, 1, 1], [1, 1, 0, 1, 0, 1, 1], [0, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0], [0, 1, 1, 0, 0, 0, 0], [0, 1, 1, 0], [0, 1, 0, 1, 1, 0, 0], [0, 1, 0], [1, 1, 0, 1, 1], [0, 0, 1, 0, 0], [0, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0], [0, 1, 1], [1, 1, 0, 1, 0, 0], [1, 1, 0, 1, 1, 1], [1, 0, 1], [0, 1, 0, 1, 0, 1], [1, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 1, 1]]

def reach (x : V) : V := ((words.getD (vindex x) []).foldl
  (fun y i => perm i y) (seed x))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reach_correct : ∀ x : V, reach x = x := by decide


open Matrix

abbrev Pair := ℤ × ℤ

def pmul (x y : Pair) : Pair :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def weight : Fin 3 → Pair := ![(-3,-5), (0,-1), (-1,1)]
def inverseWeight : Fin 3 → Pair := ![(8,-5), (1,-1), (0,1)]
def eigenvalue : Fin 3 → ℤ := ![22, -8, 2]

def coeff (x y : V) : Pair :=
  pmul (weight (color x y)) (inverseWeight (color x 0))

def spinCheck (x y : V) : Prop :=
  (∑ d ∈ neighbors.toFinset, coeff (move x d) y) =
    eigenvalue (color 0 y) • coeff x y

instance (x y : V) : Decidable (spinCheck x y) := by
  unfold spinCheck
  infer_instance

theorem neighborImage (x : V) :
    Finset.univ.filter (fun z => color x z = 1) =
    neighbors.toFinset.map (shift x).toEmbedding := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    List.mem_toFinset, Equiv.toEmbedding_apply]
  have h : color x z = 1 ↔ diff x z ∈ neighbors := by
    rw [color_normalize, color, diff_zero, ← isNeighbor_iff]
    by_cases hh : (0 : V) = diff x z
    · simp only [← hh]; decide
    · simp [hh]
  rw [h]
  constructor
  · exact fun hz => ⟨diff x z, hz, move_diff x z⟩
  · rintro ⟨a, ha, rfl⟩
    change diff x (move x a) ∈ neighbors
    rwa [diff_move]

theorem perm_neighbor (i : Fin 2) (x : V) :
    (Finset.univ.filter (fun z => color x z = 1)).map (perm i).toEmbedding =
      Finset.univ.filter (fun z => color (perm i x) z = 1) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply] at hy ⊢
    rcases hy with ⟨a, ha, rfl⟩
    exact perm_edges i x a ha
  · simp [neighborImage]

theorem perm_color (i : Fin 2) (x y : V) :
    color (perm i x) (perm i y) = color x y := by
  have h0 : color (perm i x) (perm i y) = 0 ↔ color x y = 0 := by
    simp only [color_diag, Equiv.apply_eq_iff_eq]
  have h1 : color (perm i x) (perm i y) = 1 ↔ color x y = 1 := by
    have he := Finset.ext_iff.mp (perm_neighbor i x) (perm i y)
    simpa [Finset.mem_filter, Finset.mem_map] using he.symm
  omega

theorem coeff_perm (i : Fin 2) (x y : V) :
    coeff (perm i x) (perm i y) = coeff x y := by
  have h := perm_color i x 0
  rw [perm_zero] at h
  simp only [coeff, perm_color, h]

theorem spinCheck_via_filter (x y : V) :
    spinCheck x y ↔ (∑ d ∈ Finset.univ.filter (fun z => color x z = 1), coeff d y) =
      eigenvalue (color 0 y) • coeff x y := by
  rw [neighborImage, Finset.sum_map]
  rfl

theorem spinCheck_perm (i : Fin 2) (x y : V) :
    spinCheck (perm i x) (perm i y) ↔ spinCheck x y := by
  have h := perm_color i 0 y
  rw [perm_zero] at h
  simp only [spinCheck_via_filter, ← perm_neighbor i x, Finset.sum_map,
    Equiv.toEmbedding_apply, coeff_perm, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem seed_spin (x : V) : ∀ y : V, spinCheck (seed x) y := by
  unfold seed
  generalize color 0 x = k
  fin_cases k <;> decide

theorem fold_spin (l : List (Fin 2)) (x : V) (h : ∀ y : V, spinCheck x y) :
    ∀ y : V, spinCheck (l.foldl (fun z i => perm i z) x) y := by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih =>
    apply ih (perm i x)
    intro y
    have he := (spinCheck_perm i x ((perm i).symm y)).2 (h _)
    simpa only [Equiv.apply_symm_apply] using he

theorem spinCheck_correct (x y : V) : spinCheck x y := by
  have h := fold_spin (words.getD (vindex x) []) (seed x) (seed_spin x) y
  change spinCheck (reach x) y at h
  rwa [reach_correct x] at h

def typeTwoCheck (v : V) : Prop :=
  (∑ z : V, pmul (weight (color 0 z)) (inverseWeight (color z v))) =
    if v = 0 then (100,0) else (0,0)

instance (v : V) : Decidable (typeTwoCheck v) := by
  unfold typeTwoCheck
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem typeTwoCheck_correct : ∀ v : V, typeTwoCheck v := by decide

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

noncomputable def evaluate : Pair →+ ℝ where
  toFun x := x.1 + x.2 * phi
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

theorem evaluate_mul (x y : Pair) :
    evaluate (pmul x y) = evaluate x * evaluate y := by
  change ((x.1 * y.1 + x.2 * y.2 : ℤ) : ℝ) +
    ((x.1 * y.2 + x.2 * y.1 + x.2 * y.2 : ℤ) : ℝ) * phi = _
  change _ = ((x.1 : ℝ) + (x.2 : ℝ) * phi) * ((y.1 : ℝ) + (y.2 : ℝ) * phi)
  push_cast
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * phi_sq

theorem weight_inverse (i : Fin 3) :
    evaluate (weight i) * evaluate (inverseWeight i) = 1 := by
  rw [← evaluate_mul]
  fin_cases i <;> norm_num [evaluate, pmul, weight, inverseWeight]

noncomputable def A : Matrix V V ℝ := fun x y => if color x y = 1 then 1 else 0
noncomputable def D : Matrix V V ℝ := diagonal fun y => eigenvalue (color 0 y)
noncomputable def T : Matrix V V ℝ := fun x y =>
  evaluate (coeff x y) * evaluate (pmul (weight 0) (inverseWeight (color 0 y)))

theorem T_apply (x y : V) :
    T x y =
      evaluate (weight (color x y)) * evaluate (inverseWeight (color 0 x)) *
      (evaluate (weight 0) * evaluate (inverseWeight (color 0 y))) := by
  simp [T, coeff, evaluate_mul, color_symm x 0]

theorem T_symm : T.transpose = T := by
  ext i j
  rw [transpose_apply, T_apply, T_apply, color_symm j i]
  ring

theorem T_zero (x : V) : T x 0 = 1 := by
  rw [T_apply, show color 0 0 = 0 by decide, color_symm x 0, weight_inverse, weight_inverse]
  norm_num

theorem A_mul_T : A * T = T * D := by
  ext x y
  unfold D
  rw [mul_diagonal, mul_apply]
  simp only [A, T, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    neighborImage, Finset.sum_map, Equiv.toEmbedding_apply, shift, Equiv.coe_fn_mk,
    ← Finset.sum_mul, ← map_sum]
  rw [show (∑ d ∈ neighbors.toFinset, coeff (move x d) y) =
      eigenvalue (color 0 y) • coeff x y from spinCheck_correct x y]
  rw [map_zsmul]
  ring

theorem A_symm : A.transpose = A := by
  ext i j
  simp [A, color_symm j i]

theorem D_symm : D.transpose = D := by simp [D]

theorem T_mul_A : T * A = D * T := by
  have h := congrArg Matrix.transpose A_mul_T
  simpa only [transpose_mul, A_symm, D_symm, T_symm] using h

noncomputable def W : Matrix V V ℝ := fun x y => evaluate (weight (color x y))
noncomputable def W' : Matrix V V ℝ := fun x y => evaluate (inverseWeight (color x y))

theorem W_mul_W' : W * W' = (100 : ℝ) • (1 : Matrix V V ℝ) := by
  ext x y
  rw [mul_apply, ← Fintype.sum_equiv (shift x) _ _ (fun z => rfl)]
  simp only [shift, Equiv.coe_fn_mk, W, W']
  have h1 (z : V) := color_shift x 0 z
  have h2 (z : V) := color_shift x z (diff x y)
  simp only [move_self, move_diff] at h1 h2
  simp only [h1, h2, ← evaluate_mul, ← map_sum]
  rw [show (∑ z : V, pmul (weight (color 0 z)) (inverseWeight (color z (diff x y)))) =
      if diff x y = 0 then (100,0) else (0,0) from typeTwoCheck_correct (diff x y)]
  have hh : diff x y = 0 ↔ x = y := by
    constructor
    · intro h
      rw [← move_diff x y, h, move_self]
    · rintro rfl
      exact diff_self _
  by_cases h : x = y <;> simp [hh, h, evaluate, diff_self]


theorem W_isUnit : IsUnit W := by
  have hprod : IsUnit (W * W') := by
    rw [W_mul_W']
    rw [Matrix.smul_eq_diagonal_mul, mul_one, isUnit_diagonal]
    exact Pi.isUnit_iff.mpr (fun _ => isUnit_iff_ne_zero.mpr (by norm_num))
  rw [isUnit_iff_isUnit_det, det_mul] at hprod
  exact (isUnit_iff_isUnit_det _).mpr (IsUnit.mul_iff.mp hprod).1

theorem T_isUnit : IsUnit T := by
  let L := diagonal (fun x : V => evaluate (inverseWeight (color 0 x)))
  let Q := diagonal (fun _ : V => evaluate (weight 0))
  have hL : IsUnit L := by
    rw [isUnit_diagonal]
    apply Pi.isUnit_iff.mpr
    intro x
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one (weight_inverse (color 0 x)))
  have hQ : IsUnit Q := by
    rw [isUnit_diagonal]
    apply Pi.isUnit_iff.mpr
    intro x
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (weight_inverse 0))
  have he : T = Q * (L * W * L) := by
    ext x y
    simp only [Q, L, diagonal_mul, mul_diagonal, T_apply, W]
    ring
  rw [he]
  exact hQ.mul ((hL.mul W_isUnit).mul hL)

end HS


namespace HS
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem polarize {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (A T : Matrix ι ι ℝ) (rates : ι → ℝ) (hT : IsUnit T) (ht : T.transpose = T)
    (hcol : ∀ x, T x e = 1) (hrates : ∀ x ≠ e, rates x ≠ rates e)
    (hat : A * T = T * diagonal rates) (hta : T * A = diagonal rates * T) :
    ∃ S : Matrix ι ι ℝ, S.transpose = S ∧
      S * S = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ) ∧
      (∀ x, S x e = 1) ∧ A * S = S * diagonal rates ∧ S * A = diagonal rates * S := by
  let D := diagonal rates
  let B := CFC.sqrt (T * T)
  have hnonneg : 0 ≤ T * T := Matrix.nonneg_iff_posSemidef.mpr <| by
    simpa only [conjTranspose_eq_transpose_of_trivial, ht] using
      posSemidef_conjTranspose_mul_self T
  have hBsq : B * B = T * T := CFC.sqrt_mul_sqrt_self _ hnonneg
  have htDet : T.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hT)
  have hbDet : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have hdet := congrArg Matrix.det hBsq
    simp only [det_mul, hzero, zero_mul] at hdet
    exact (mul_ne_zero htDet htDet) hdet.symm
  have hbl := B.nonsing_inv_mul hbDet
  have hbr := B.mul_nonsing_inv hbDet
  have hBsym : B.transpose = B := by
    have h := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (T * T))).star_eq
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have commute_inv (X : Matrix ι ι ℝ) (hX : Commute (T * T) X) : Commute B⁻¹ X := by
    have hbX : Commute B X := hX.cfcₙ_nnreal NNReal.sqrt
    change B⁻¹ * X = X * B⁻¹
    calc
      B⁻¹ * X = (B⁻¹ * X) * (B * B⁻¹) := by rw [hbr, mul_one]
      _ = B⁻¹ * (X * B) * B⁻¹ := by noncomm_ring
      _ = B⁻¹ * (B * X) * B⁻¹ := by rw [hbX.eq]
      _ = X * B⁻¹ := by rw [← mul_assoc B⁻¹ B X, hbl, one_mul]
  have hbinvA : Commute B⁻¹ A := commute_inv A <| by
    change (T * T) * A = A * (T * T)
    rw [mul_assoc, hta, ← mul_assoc, ← hat, mul_assoc]
  have hbinvD : Commute B⁻¹ D := commute_inv D <| by
    change (T * T) * diagonal rates = diagonal rates * (T * T)
    rw [mul_assoc, ← hat, ← mul_assoc, hta, mul_assoc]
  have hbinvT : Commute B⁻¹ T := commute_inv T (mul_assoc T T T)
  let U := T * B⁻¹
  have hUtr : U.transpose = U := by
    change (T * B⁻¹).transpose = T * B⁻¹
    rw [transpose_mul, transpose_nonsing_inv, hBsym, ht, hbinvT.eq]
  have hU2 : U * U = 1 := by
    calc
      U * U = T * (B⁻¹ * T) * B⁻¹ := by dsimp [U]; noncomm_ring
      _ = (T * T) * B⁻¹ * B⁻¹ := by rw [hbinvT.eq, ← mul_assoc]
      _ = 1 := by rw [← hBsq, mul_assoc B B B⁻¹, hbr, mul_one, hbr]
  have hU_A : A * U = U * D := by
    change A * (T * B⁻¹) = (T * B⁻¹) * diagonal rates
    rw [← mul_assoc, hat, mul_assoc, ← hbinvD.eq, ← mul_assoc]
  have hA_U : U * A = D * U := by
    change (T * B⁻¹) * A = diagonal rates * (T * B⁻¹)
    rw [mul_assoc, hbinvA.eq, ← mul_assoc, hta, mul_assoc]
  have hbEntry (i : ι) (hi : i ≠ e) : B⁻¹ i e = 0 := by
    have h := congrArg (fun m : Matrix ι ι ℝ => m i e) hbinvD.eq
    change (B⁻¹ * diagonal rates) i e = (diagonal rates * B⁻¹) i e at h
    rw [mul_diagonal, diagonal_mul] at h
    apply (mul_eq_zero.mp (show B⁻¹ i e * (rates i - rates e) = 0 by linarith)).resolve_right
    exact sub_ne_zero.mpr (hrates i hi)
  let c := B⁻¹ e e
  have hUc (x : ι) : U x e = c := by
    change (T * B⁻¹) x e = B⁻¹ e e
    rw [mul_apply, Finset.sum_eq_single e]
    · simp [hcol]
    · intro i _ hi
      rw [hbEntry i hi, mul_zero]
    · simp
  have hUc' (x : ι) : U e x = c := by
    rw [← hUtr]
    exact hUc x
  have hc2 : (Fintype.card ι : ℝ) * (c * c) = 1 := by
    have h := congrArg (fun m : Matrix ι ι ℝ => m e e) hU2
    simpa [mul_apply, hUc, hUc'] using h
  have hc : c ≠ 0 := by
    intro hn
    simp [hn] at hc2
  have hsc : c⁻¹ * c⁻¹ = (Fintype.card ι : ℝ) := by
    field_simp
    nlinarith [hc2]
  refine ⟨c⁻¹ • U, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hUtr]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsc, hU2]
  · intro x
    simp [hUc, hc]
  · rw [mul_smul_comm, smul_mul_assoc, hU_A]
  · rw [mul_smul_comm, smul_mul_assoc, hA_U]

end HS

namespace HS
open Matrix

noncomputable def shell (i : Fin 3) : Matrix V V ℝ :=
  diagonal (fun z => if color 0 z = i then 1 else 0)

noncomputable def classMatrix (i : Fin 3) : Matrix V V ℝ :=
  fun a b => if color a b = i then 1 else 0

noncomputable def J : Matrix V V ℝ := fun _ _ => 1

theorem classMatrix_zero : classMatrix 0 = 1 := by
  ext x y
  simp [classMatrix, color_diag, Matrix.one_apply]

theorem classMatrix_one : classMatrix 1 = A := rfl

theorem classMatrix_two : classMatrix 2 = J - 1 - A := by
  ext x y
  simp only [classMatrix, J, Matrix.sub_apply, Matrix.one_apply, A, ← color_diag]
  generalize color x y = i
  fin_cases i <;> norm_num <;> decide

theorem shell_sum : shell 0 + shell 1 + shell 2 = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.add_apply, shell, diagonal_apply_eq, one_apply_eq]
    generalize color 0 x = i
    fin_cases i <;> norm_num <;> decide
  · simp [shell, diagonal_apply_ne _ h, one_apply_ne h]

theorem eigen_shells :
    D = (22 : ℝ) • shell 0 + (-8 : ℝ) • shell 1 + (2 : ℝ) • shell 2 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, shell, D, diagonal_apply_eq]
    generalize color 0 x = i
    fin_cases i <;> norm_num [eigenvalue] <;> decide
  · simp [D, shell, diagonal_apply_ne _ h]

theorem V_card : Fintype.card V = 100 := by simp

theorem dual_data :
    ∃ S : Matrix V V ℝ, S.transpose = S ∧
      S * S = (100 : ℝ) • (1 : Matrix V V ℝ) ∧
      (∀ x, S x 0 = 1) ∧
      (∀ i x y, x ≠ y → (S * classMatrix i * S) x y = 0) ∧
      ∀ i x y u v, color x y = color u v → (S * shell i * S) x y = (S * shell i * S) u v := by
  have hdist (x : V) (hx : x ≠ 0) :
      (eigenvalue (color 0 x) : ℝ) ≠ eigenvalue (color 0 0) := by
    have hi : color 0 x ≠ 0 := fun h => hx ((color_diag _ _).mp h).symm
    rw [show color 0 0 = 0 by decide]
    generalize color 0 x = i at *
    fin_cases i
    · exact (hi rfl).elim
    · norm_num [eigenvalue]
    · norm_num [eigenvalue]
  obtain ⟨S, htr, hss, hcol, hAS, hSA⟩ :=
    polarize 0 A T (fun x => (eigenvalue (color 0 x) : ℝ)) T_isUnit T_symm T_zero hdist
      A_mul_T T_mul_A
  rw [V_card] at hss
  norm_num at hss
  change A * S = S * D at hAS
  change S * A = D * S at hSA
  have hrow (x : V) : S 0 x = 1 := by
    rw [← htr]
    exact hcol x
  have hp0 : S * shell 0 * S = J := by
    ext x y
    rw [mul_apply]
    simp [mul_diagonal, shell, color_diag, hrow, hcol, J]
  have hA : S * A * S = (100 : ℝ) • D := by
    rw [hSA, mul_assoc, hss, mul_smul_comm, mul_one]
  have hD : S * D * S = (100 : ℝ) • A := by
    rw [← hAS, mul_assoc, hss, mul_smul_comm, mul_one]
  have hJ : S * J * S = (100 ^ 2 : ℝ) • shell 0 := by
    calc
      S * J * S = (S * S) * shell 0 * (S * S) := by rw [← hp0]; noncomm_ring
      _ = _ := by simp [hss, mul_smul_comm, smul_mul_assoc, smul_smul, pow_two]
  refine ⟨S, htr, hss, hcol, ?_, ?_⟩
  · intro i x y hxy
    fin_cases i
    · simpa [classMatrix_zero, hss, one_apply_ne hxy]
    · simpa [classMatrix_one, hA, D, diagonal_apply_ne _ hxy]
    · simp [classMatrix_two, mul_sub, sub_mul, hA, hJ, hss, D, shell,
        diagonal_apply_ne _ hxy, one_apply_ne hxy]
  · intro i x y u v he
    have h00 (a b : V) : (S * shell 0 * S) a b = 1 := by rw [hp0]; rfl
    have hsum (a b : V) :
        (S * shell 0 * S) a b + (S * shell 1 * S) a b + (S * shell 2 * S) a b =
          100 * (1 : Matrix V V ℝ) a b := by
      have h := congrArg (fun m : Matrix V V ℝ => (S * m * S) a b) shell_sum
      simpa [mul_add, add_mul, hss] using h
    have hweighted (a b : V) :
        22 * (S * shell 0 * S) a b + (-8) * (S * shell 1 * S) a b +
          2 * (S * shell 2 * S) a b = 100 * A a b := by
      have h := congrArg (fun m : Matrix V V ℝ => (S * m * S) a b) eigen_shells
      simpa [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hD] using h.symm
    have hI : (1 : Matrix V V ℝ) x y = (1 : Matrix V V ℝ) u v := by
      simp only [one_apply, ← color_diag, he]
    have hA' : A x y = A u v := by simp [A, he]
    fin_cases i
    · exact (h00 x y).trans (h00 u v).symm
    · change (S * shell 1 * S) x y = (S * shell 1 * S) u v
      linarith only [hsum x y, hsum u v, hweighted x y, hweighted u v,
        h00 x y, h00 u v, hI, hA']
    · change (S * shell 2 * S) x y = (S * shell 2 * S) u v
      linarith only [hsum x y, hsum u v, hweighted x y, hweighted u v,
        h00 x y, h00 u v, hI, hA']

end HS


namespace HS
open scoped BigOperators

section GroupAlgebra
variable {G : Type*} [DecidableEq G] [AddCommGroup G] {R : Type*} [CommRing R]

noncomputable def indicator (R : Type*) [CommRing R] (s : Finset G) : AddMonoidAlgebra R G :=
  ∑ x ∈ s, AddMonoidAlgebra.single x 1

theorem indicator_apply (s : Finset G) (g : G) :
    (indicator R s).coeff g = if g ∈ s then 1 else 0 := by
  simp [indicator, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq]

theorem indicator_sq_apply (s : Finset G) (g : G) :
    (indicator R s ^ 2).coeff g = ((s.filter (fun x => g - x ∈ s)).card : R) := by
  simp only [pow_two, indicator, Finset.sum_mul, Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single_apply]
  simp only [← eq_sub_iff_add_eq']
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem frobenius_indicator (p : ℕ) [Fact p.Prime] [CharP R p] (s : Finset G) :
    indicator R s ^ p = ∑ x ∈ s, AddMonoidAlgebra.single (p • x) (1 : R) := by
  letI : CharP (AddMonoidAlgebra R G) p := charP_of_injective_algebraMap' R p
  change frobenius (AddMonoidAlgebra R G) p (indicator R s) = _
  simp only [indicator, map_sum, frobenius_def, AddMonoidAlgebra.single_pow, one_pow]

end GroupAlgebra


section TranslationObstruction

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (r : G → G → Fin 3)

def supportNeighbors : Finset G := Finset.univ.filter (fun a => r 0 a = 1)

theorem mem_supportNeighbors (x : G) : x ∈ supportNeighbors r ↔ r 0 x = 1 := by
  simp [supportNeighbors]

theorem convolution_relation (hdiag : ∀ x y, r x y = 0 ↔ x = y)
    (hcounts : ∀ t : G,
      (Finset.univ.filter (fun x => r 0 x = 1 ∧ r x t = 1)).card =
        (![22,0,6] : Fin 3 → ℕ) (r 0 t))
    (hInv : ∀ x y z : G, r (x + z) (y + z) = r x y) (R : Type*) [CommRing R] :
    indicator R (supportNeighbors r) ^ 2 =
      (16 : R) • (1 : AddMonoidAlgebra R G) - (6 : R) • indicator R (supportNeighbors r) +
        (6 : R) • indicator R Finset.univ := by
  have hn (x t : G) : r 0 (t - x) = r x t := by
    simpa [sub_eq_add_neg] using hInv x t (-x)
  ext t
  rw [indicator_sq_apply]
  have he : (supportNeighbors r).filter (fun x => t - x ∈ supportNeighbors r) =
      Finset.univ.filter (fun x => r 0 x = 1 ∧ r x t = 1) := by
    ext x
    simp only [Finset.mem_filter, mem_supportNeighbors, hn, Finset.mem_univ, true_and]
  rw [he, hcounts]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, indicator_apply,
    Finset.mem_univ, if_true, mem_supportNeighbors]
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single_apply, ← hdiag]
  generalize r 0 t = i
  fin_cases i <;> norm_num

theorem no_abelian_translations (hcard : Fintype.card G = 100)
    (hdiag : ∀ x y, r x y = 0 ↔ x = y)
    (hsymm : ∀ x y, r x y = r y x)
    (hcounts : ∀ t : G,
      (Finset.univ.filter (fun x => r 0 x = 1 ∧ r x t = 1)).card =
        (![22,0,6] : Fin 3 → ℕ) (r 0 t))
    (hInv : ∀ x y z : G, r (x + z) (y + z) = r x y) : False := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let s := supportNeighbors r
  let A3 := indicator (ZMod 3) s
  let A5 := indicator (ZMod 5) s
  let J5 : AddMonoidAlgebra (ZMod 5) G := indicator (ZMod 5) Finset.univ
  have h3 : A3 ^ 2 = 1 := by
    simpa [show (16 : ZMod 3) = 1 by decide, show (6 : ZMod 3) = 0 by decide] using
      convolution_relation r hdiag hcounts hInv (ZMod 3)
  have h5 : A5 ^ 2 = 1 - A5 + J5 := by
    simpa [show (16 : ZMod 5) = 1 by decide, show (6 : ZMod 5) = 1 by decide] using
      convolution_relation r hdiag hcounts hInv (ZMod 5)
  have hJ5 : J5 ^ 2 = 0 := by
    ext x
    change (indicator (ZMod 5) (Finset.univ : Finset G) ^ 2).coeff x = _
    rw [indicator_sq_apply]
    simp [hcard, show (100 : ZMod 5) = 0 by decide]
  have htrip : A3 ^ 3 = A3 := by change A3 ^ (2+1) = A3; rw [pow_succ, h3, one_mul]
  have cardKills (x : G) : 100 • x = 0 := hcard ▸ card_nsmul_eq_zero
  have three_inj : Function.Injective (fun x : G => 3 • x) := by
    intro a b hab
    change 3 • a = 3 • b at hab
    have h : 3 • (a-b) = 0 := by rw [nsmul_sub, hab, sub_self]
    have hh : 99 • (a-b) = 0 := by
      rw [show (99 : ℕ) = 3 * 33 by decide, mul_nsmul, h, nsmul_zero]
    have hk := cardKills (a-b)
    rw [show (100 : ℕ) = 99 + 1 by decide, add_nsmul, hh, zero_add, one_nsmul] at hk
    exact sub_eq_zero.mp hk
  have trip_mem (a : G) (ha : a ∈ s) : 3 • a ∈ s := by
    have h := congrArg (fun w : AddMonoidAlgebra (ZMod 3) G => w.coeff (3 • a)) htrip
    change (indicator (ZMod 3) s ^ 3).coeff (3 • a) = (indicator (ZMod 3) s).coeff (3 • a) at h
    rw [frobenius_indicator, indicator_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem a ha] at h
    · by_contra hn
      simp [AddMonoidAlgebra.coeff_single_apply, hn] at h
    · intro b _ hba
      have hne : 3 • b ≠ 3 • a := fun he => hba (three_inj he)
      simp only [AddMonoidAlgebra.coeff_single_apply, if_neg hne]
  have neg_mem (a : G) (ha : a ∈ s) : -a ∈ s := by
    have he := hInv a 0 (-a)
    simp only [add_neg_cancel, zero_add, hsymm a 0] at he
    exact (mem_supportNeighbors r _).mpr (he.trans ((mem_supportNeighbors r _).mp ha))
  have no_five (a : G) (ha : a ∈ s) : 5 • a ≠ 0 := by
    intro horder
    have h2 : -(3 • a : G) = (2 • a : G) := by
      apply neg_eq_of_add_eq_zero_right
      rwa [← add_nsmul]
    have htwo := neg_mem (3 • a) (trip_mem a ha)
    rw [h2] at htwo
    have hcolor := (mem_supportNeighbors r _).mp ha
    have hcolor2 := (mem_supportNeighbors r _).mp htwo
    have hself : r a (2 • a) = 1 := by
      simpa [two_nsmul, hcolor] using hInv 0 a a
    have hh := hcounts (2 • a)
    simp only [hcolor2] at hh
    have hz : a ∈ Finset.univ.filter (fun x => r 0 x = 1 ∧ r x (2 • a) = 1) := by
      simp [hcolor, hself]
    have hp := Finset.card_pos.mpr ⟨a, hz⟩
    rw [hh] at hp
    norm_num at hp
  have charFive : (5 : AddMonoidAlgebra (ZMod 5) G) = 0 := by
    letI : CharP (AddMonoidAlgebra (ZMod 5) G) 5 :=
      charP_of_injective_algebraMap' (ZMod 5) 5
    exact CharP.cast_eq_zero _ 5
  have hA2 : (A5 - 2) ^ 2 = J5 := by
    calc
      (A5 - 2) ^ 2 = A5 ^ 2 - 4 * A5 + 4 := by ring
      _ = J5 + 5 * (1 - A5) := by rw [h5]; ring
      _ = J5 := by simp [charFive]
  have hA5 : (A5 - 2) ^ 5 = 0 := by
    calc
      (A5 - 2) ^ 5 = ((A5 - 2) ^ 2) ^ 2 * (A5 - 2) := by ring
      _ = 0 := by rw [hA2, hJ5, zero_mul]
  have hF : A5 ^ 5 = 2 := by
    letI : CharP (AddMonoidAlgebra (ZMod 5) G) 5 :=
      charP_of_injective_algebraMap' (ZMod 5) 5
    have h := (frobenius (AddMonoidAlgebra (ZMod 5) G) 5).map_sub A5 2
    simp only [frobenius_def, hA5] at h
    rw [sub_eq_zero.mp h.symm, show (2 : AddMonoidAlgebra (ZMod 5) G) ^ 5 = 2 + 6 * 5 by norm_num,
      charFive, mul_zero, add_zero]
  have he := congrArg (fun w : AddMonoidAlgebra (ZMod 5) G => w.coeff 0) hF
  change (indicator (ZMod 5) s ^ 5).coeff 0 = _ at he
  rw [frobenius_indicator, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero (fun a ha => by simp [AddMonoidAlgebra.coeff_single_apply, no_five a ha])] at he
  have hz : (2 : AddMonoidAlgebra (ZMod 5) G).coeff 0 = 2 := by
    rw [show (2 : AddMonoidAlgebra (ZMod 5) G) = 1 + 1 by norm_num]
    simp [one_add_one_eq_two]
  rw [hz] at he
  exact (by decide : (0 : ZMod 5) ≠ 2) he

end TranslationObstruction
end HS

namespace HS

open OMA.S_mo_457987
open Matrix

noncomputable def labels : V ≃ Fin 100 := Fintype.equivFinOfCardEq V_card

noncomputable def relabel (x y : Fin 100) : Fin 3 := color (labels.symm x) (labels.symm y)

theorem relabel_diag (x y : Fin 100) : relabel x y = 0 ↔ x = y := by
  simp [relabel, color_diag]

theorem relabel_symm (x y : Fin 100) : relabel x y = relabel y x := color_symm _ _

theorem card_filter_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X ≃ Y) (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p x ↔ q (f x)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (h x).mp hx
  · intro a _ b _ he
    exact f.injective he
  · intro y hy
    refine ⟨f.symm y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa only [h, Equiv.apply_symm_apply] using hy

theorem relabel_counts (i j : Fin 3) (x y : Fin 100) :
    (Finset.univ.filter (fun z => relabel x z = i ∧ relabel z y = j)).card =
      counts (relabel x y) i j := by
  rw [card_filter_equiv labels.symm (fun z => relabel x z = i ∧ relabel z y = j) (fun z =>
    color (labels.symm x) z = i ∧ color z (labels.symm y) = j) (fun z => Iff.rfl)]
  rw [translateCounts, counts_correct, ← color_normalize]
  rfl

theorem relabel_scheme : IsScheme relabel := by
  refine ⟨relabel_diag, ?_, ?_, ?_⟩
  · intro i
    let a : Fin 3 → V := ![0, (1,0,0), (2,0,0)]
    have ha : ∀ k : Fin 3, color 0 (a k) = k := by decide
    exact ⟨labels 0, labels (a i), by simp [relabel, ha]⟩
  · intro i
    exact ⟨i, fun x y => by rw [relabel_symm x y]⟩
  · intro i j k
    refine ⟨counts k i j, fun x y h => ⟨?_, ?_⟩⟩
    · rw [relabel_counts, h]
    · rw [relabel_counts, h, counts_swap]

noncomputable def liftMatrix (M : Matrix V V ℝ) : Matrix (Fin 100) (Fin 100) ℂ :=
  fun x y => (M (labels.symm x) (labels.symm y) : ℂ)

theorem lift_mul (M N : Matrix V V ℝ) :
    liftMatrix (M * N) = liftMatrix M * liftMatrix N := by
  apply Matrix.ext
  intro x y
  simp only [liftMatrix, mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Fintype.sum_equiv labels _ _ (fun z => by simp)

theorem lift_one : liftMatrix (1 : Matrix V V ℝ) = 1 := by
  apply Matrix.ext
  intro x y
  simp [liftMatrix, one_apply]
  split <;> simp_all

theorem lift_smul (c : ℝ) (M : Matrix V V ℝ) :
    liftMatrix (c • M) = (c : ℂ) • liftMatrix M := by
  apply Matrix.ext
  intro x y
  simp [liftMatrix, Matrix.smul_apply]

theorem lift_class (i : Fin 3) : liftMatrix (classMatrix i) = adjacency relabel i := by
  apply Matrix.ext
  intro x y
  simp [liftMatrix, classMatrix, adjacency, relabel]
  split <;> simp_all

theorem lift_shell (i : Fin 3) :
    liftMatrix (shell i) = diagonal (fun z => if relabel (labels 0) z = i then 1 else 0) := by
  apply Matrix.ext
  intro x y
  simp only [liftMatrix, shell, Matrix.diagonal_apply, relabel, Equiv.symm_apply_apply,
    Equiv.apply_eq_iff_eq]
  split <;> simp_all <;> split <;> simp

theorem relabel_transitive (x y : Fin 100) :
    ∃ P : Fin 100 ≃ Fin 100, P x = y ∧ ∀ a b, relabel (P a) (P b) = relabel a b := by
  let g := labels.symm x
  let h := labels.symm y
  let P := labels.symm.trans (((shift g).symm.trans (shift h)).trans labels)
  refine ⟨P, ?_, ?_⟩
  · simp only [P, Equiv.trans_apply, shift, Equiv.coe_fn_mk, Equiv.symm_mk,
      show labels.symm x = g from rfl, diff_self, move_self, h, Equiv.apply_symm_apply]
  · intro a b
    simp only [relabel, P, Equiv.trans_apply, Equiv.symm_apply_apply, shift, Equiv.coe_fn_mk,
      Equiv.symm_mk, color_shift]
    simpa only [move_diff, color_shift] using (color_shift g (diff g (labels.symm a)) (diff g (labels.symm b))).symm

theorem relabel_regular : IsDelsarteRegular relabel := by
  classical
  obtain ⟨S, htr, hss, hcol, hoff, hdep⟩ := dual_data
  let B := liftMatrix S
  have hbH : B.conjTranspose = B := by
    apply Matrix.ext
    intro x y
    have h := congrArg (fun M : Matrix V V ℝ => M (labels.symm x) (labels.symm y)) htr
    simpa [B, liftMatrix] using congrArg (fun t : ℝ => (t : ℂ)) h
  have hrow (x : Fin 100) : B (labels 0) x = 1 := by
    have h := congrArg (fun M : Matrix V V ℝ => M (labels.symm x) 0) htr
    simp only [transpose_apply, hcol] at h
    simp [B, liftMatrix, h]
  have hsignature (x y : Fin 100) (i : Fin 3) :
      signature relabel (labels 0) B x y i = liftMatrix (S * shell i * S) x y := by
    have hswap (z : Fin 100) : star (B z x) = B x z :=
      congrArg (fun M : Matrix (Fin 100) (Fin 100) ℂ => M x z) hbH
    rw [lift_mul, lift_mul, lift_shell, mul_apply]
    simp [signature, mul_diagonal, ← Finset.sum_filter, ite_mul, mul_ite, hswap, B]
  have hsig (x y u v : Fin 100) (h : relabel x y = relabel u v) :
      signature relabel (labels 0) B x y = signature relabel (labels 0) B u v := by
    funext i
    rw [hsignature, hsignature]
    exact congrArg (fun c : ℝ => (c : ℂ)) (hdep i _ _ _ _ h)
  refine ⟨labels 0, labels 0, B, ?_, hrow, ?_, ?_, ?_⟩
  · rw [hbH, ← lift_mul, hss, lift_smul, lift_one]
    norm_num
  · intro x
    simp [B, liftMatrix, hcol]
  · intro i x y hxy
    rw [hbH, ← lift_class, ← lift_mul, ← lift_mul]
    change ((S * classMatrix i * S) (labels.symm x) (labels.symm y) : ℂ) = 0
    simp [hoff i _ _ (fun h => hxy (labels.symm.injective h))]
  · intro v x y
    obtain ⟨P, hP, hinv⟩ := relabel_transitive x y
    apply card_filter_equiv P
    intro z
    change signature relabel (labels 0) B z x = v ↔ signature relabel (labels 0) B (P z) y = v
    have h := hsig (P z) (P x) z x (hinv z x)
    rw [hP] at h
    rw [h]

theorem relabel_nontranslation : ¬ IsTranslation relabel := by
  rintro ⟨G, hG⟩
  apply @no_abelian_translations (Fin 100) inferInstance inferInstance G relabel
    (by simp) relabel_diag relabel_symm _ hG
  intro t
  rw [relabel_counts]
  generalize relabel G.zero t = i
  fin_cases i <;> decide

end HS

theorem OMA.solution : type_of% @OMA.S_mo_457987.main := by
  exact ⟨100, 2, by decide, by decide, HS.relabel, HS.relabel_scheme,
    HS.relabel_regular, HS.relabel_nontranslation⟩
