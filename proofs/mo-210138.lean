import OMAStatements.S_mo_210138

namespace OMA.P_mo_210138
open OMA.S_mo_210138 MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private lemma mass (a : Param) (n : ℕ) : geom a {n} =
    ENNReal.ofReal (a.val^n*(1-a.val)) := by
  rw [geometricMeasure_singleton]
  · simp
  · intro h
    have e := congrArg Subtype.val h
    change 1-a.val=0 at e
    linarith [a.2.2]

private def liftStep {n : ℕ} (x : Input n) : State (n+1) × Arr n :=
  (grow x,fun i => min (x.1.1.1 i) (x.1.1.2 i))

private def undo {n : ℕ} (y : State (n+1) × Arr n) : Input n :=
  let h := fun i : Fin n => y.1.1 i.castSucc
  let v := fun i : Fin n => y.1.2 i.succ
  (((fun i => y.2 i+(h i-v i),fun i => y.2 i+(v i-h i)),fun i => min (h i) (v i)),
    (y.1.1 (Fin.last n),y.1.2 0))

private lemma left {n : ℕ} (x : Input n) : undo (liftStep x) = x := by
  rcases x with ⟨⟨⟨h,v⟩,w⟩,a,b⟩
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext <;> funext i <;> simp [undo,liftStep,grow] <;> omega
    · funext i; simp [undo,liftStep,grow]; omega
  · simp [undo,liftStep,grow]

private lemma right {n : ℕ} (y : State (n+1) × Arr n) : liftStep (undo y) = y := by
  rcases y with ⟨⟨h,v⟩,w⟩
  apply Prod.ext
  · apply Prod.ext
    · funext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [undo,liftStep,grow] <;> omega
    · funext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [undo,liftStep,grow] <;> omega
  · funext i; simp [undo,liftStep]; omega

private lemma balance (a b : Param) (h v w : ℕ) :
    geom a {h} * geom b {v} * geom (bulkParam a b) {w} =
    geom a {w + max h v - v} * geom b {w + max h v - h} * geom (bulkParam a b) {min h v} := by
  simp only [mass]
  have pa := a.2.1.le
  have pb := b.2.1.le
  have pc := (bulkParam a b).2.1.le
  have qa := sub_nonneg.mpr a.2.2.le
  have qb := sub_nonneg.mpr b.2.2.le
  have qc := sub_nonneg.mpr (bulkParam a b).2.2.le
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change _ = _ 
  simp only [bulkParam,mul_pow]
  have ha : a.val^h*a.val^w = a.val^(w+max h v-v)*a.val^(min h v) := by simp only [← pow_add]; congr 1; omega
  have hb : b.val^v*b.val^w = b.val^(w+max h v-h)*b.val^(min h v) := by simp only [← pow_add]; congr 1; omega
  linear_combination (1-a.val)*(1-b.val)*(1-a.val*b.val)*
    ((b.val^v*b.val^w)*ha+(a.val^(w+max h v-v)*a.val^(min h v))*hb)

private lemma pointProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (x : X) (y : Y) :
    μ.prod ν {(x,y)} = μ {x} * ν {y} := by
  rw [← singleton_prod_singleton,Measure.prod_prod]

private lemma massStep (a b : Param) {n : ℕ} (x : Input n) :
    ((((draws a n).prod (draws b n)).prod (draws (bulkParam a b) n)).prod
      ((geom a).prod (geom b))) {x} =
    (((draws a (n+1)).prod (draws b (n+1))).prod (draws (bulkParam a b) n)) {liftStep x} := by
  rcases x with ⟨⟨⟨h,v⟩,w⟩,hb,vb⟩
  dsimp only [liftStep,grow]
  simp only [pointProd,Measure.pi_singleton]
  rw [Fin.prod_univ_castSucc (fun i => geom a {Fin.lastCases hb (fun j => w j+max (h j) (v j)-v j) i}),
    Fin.prod_univ_succ (fun i => geom b {((Fin.cons vb (fun j => w j+max (h j) (v j)-h j) : Arr (n+1)) i)})]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Fin.cons_zero,Fin.cons_succ]
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => balance a b (h i) (v i) (w i))
  simp only [Finset.prod_mul_distrib] at he
  calc
    _ = ((∏ i, geom a {h i})*(∏ i, geom b {v i})*(∏ i, geom (bulkParam a b) {w i})) *
        (geom a {hb}*geom b {vb}) := by ac_rfl
    _ = _ := by rw [he]; ac_rfl

private lemma preserves (a b : Param) (n : ℕ) :
    MeasurePreserving (@liftStep n)
      ((((draws a n).prod (draws b n)).prod (draws (bulkParam a b) n)).prod ((geom a).prod (geom b)))
      (((draws a (n+1)).prod (draws b (n+1))).prod (draws (bulkParam a b) n)) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun y => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have pre : liftStep ⁻¹' {y} = {undo y} := by
    ext x
    change liftStep x = y ↔ x = undo y
    exact ⟨fun h => by rw [← h,left],fun h => by rw [h,right]⟩
  rw [pre,massStep a b,right]

private lemma select {n k : ℕ} (a : Param) (e : Fin k ↪ Fin n) :
    MeasurePreserving (fun x : Arr n => fun i => x (e i)) (draws a n) (draws a k) := by
  have hi : iIndepFun (fun i (x : Arr n) => x i) (draws a n) :=
    iIndepFun_pi fun _ => measurable_id.aemeasurable
  have he := iIndepFun.precomp e.injective hi
  refine ⟨measurable_of_countable _,?_⟩
  have h := he.map_fun_eq_pi_map (fun _ => (measurable_of_countable _).aemeasurable)
  change (draws a n).map (fun x i => x (e i)) = Measure.pi (fun _ => geom a)
  rw [h]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin n => geom a) (e i)).map_eq

end OMA.P_mo_210138

open OMA.P_mo_210138 OMA.S_mo_210138 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_210138.main := by
  intro a b n
  have eq : ∀ m, layer a b m = (draws a m).prod (draws b m) := by
    intro m
    induction m with
    | zero =>
      apply Measure.ext_of_singleton
      intro x
      have h : x = (0,0) := Subsingleton.elim _ _
      subst x
      simp [layer,pointProd]
    | succ n ih =>
      rw [layer,ih]
      exact (measurePreserving_fst.comp (preserves a b n)).map_eq
  refine ⟨eq n,?_⟩
  intro k e
  rw [eq n]
  let F := Prod.map (fun x : Arr n => fun i => x (e i)) (fun x : Arr n => fun i => x (e i))
  have hF : MeasurePreserving F ((draws a n).prod (draws b n)) ((draws a k).prod (draws b k)) :=
    (select a e).prod (select b e)
  rw [← hF.map_eq,Measure.map_map (measurable_of_countable _) hF.measurable]
  rfl

