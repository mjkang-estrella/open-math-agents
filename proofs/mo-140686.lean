import OMAStatements.S_mo_140686

open Set MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_140686.main := by
  intro Ω _ P _ n k X hX hInd c
  classical
  let A := (Finset.univ : Finset (Fin n → Fin k)).filter
    (fun a => ∀ j, (Finset.univ.filter (fun i => a i=j)).card=c j)
  let E (a : Fin n → Fin k) := ⋂ i, X i ⁻¹' ({a i} : Set (Fin k))
  have hE (a : Fin n → Fin k) (ω : Ω) : ω ∈ E a ↔ ∀ i, X i ω=a i := by
    simp [E]
  have hUnion : {ω | ∀ j, (Finset.univ.filter fun i => X i ω = j).card = c j} =
      ⋃ a ∈ A, E a := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,hE]
    constructor
    · intro h
      exact ⟨fun i => X i ω,by simpa [A] using h,fun _ => rfl⟩
    · rintro ⟨a,ha,he⟩
      have h : (fun i => X i ω)=a := funext he
      simpa [A,← h] using ha
  have hs : PairwiseDisjoint (A : Set (Fin n → Fin k)) E := by
    intro a ha b hb hne
    apply disjoint_left.mpr
    intro ω hωa hωb
    exact hne (funext fun i => ((hE a ω).mp hωa i).symm.trans ((hE b ω).mp hωb i))
  have hm (a : Fin n → Fin k) : MeasurableSet (E a) :=
    MeasurableSet.iInter (fun i => (hX i) (measurableSet_singleton _))
  rw [hUnion, measure_biUnion_finset hs (fun a _ => hm a)]
  apply Finset.sum_congr rfl
  intro a _
  change P (E a) = ∏ i, P (X i ⁻¹' ({a i} : Set (Fin k)))
  simpa only [E] using hInd.meas_iInter (fun i => ⟨{a i},measurableSet_singleton (a i),rfl⟩)
