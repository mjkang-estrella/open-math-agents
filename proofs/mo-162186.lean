import OMAStatements.S_mo_162186

namespace OMA.X_mo_162186

open OMA.S_mo_162186 RegularExpression

theorem sym_mem (b : Bool) (u : List Bool) :
    u ∈ (symbolRegex b).matches' ↔ ∃ c : Bool, u = [c] ∧ (b = true → c = true) := by
  cases b
  · simp only [symbolRegex, Bool.false_eq_true, if_false, matches'_add, matches'_char,
      Language.mem_add]
    show (u = [false] ∨ u = [true]) ↔ _
    constructor
    · rintro (rfl | rfl)
      · exact ⟨false, rfl, fun h => absurd h (by decide)⟩
      · exact ⟨true, rfl, fun _ => rfl⟩
    · rintro ⟨c, rfl, _⟩
      cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
  · simp only [symbolRegex, if_true, matches'_char]
    show u = [true] ↔ _
    constructor
    · rintro rfl
      exact ⟨true, rfl, fun _ => rfl⟩
    · rintro ⟨c, rfl, hc⟩
      rw [hc trivial]

theorem clause_mem : ∀ (n : ℕ) (clause : Fin n → Bool) (w : List Bool),
    w ∈ (clauseRegex clause).matches' ↔
      ∃ a : Fin n → Bool, w = List.ofFn a ∧ ∀ i, clause i = true → a i = true := by
  intro n
  induction n with
  | zero =>
    intro clause w
    simp only [clauseRegex, matches'_epsilon, Language.mem_one]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩
    · rintro ⟨a, rfl, _⟩
      simp
  | succ n ih =>
    intro clause w
    simp only [clauseRegex, matches'_mul, Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨c, rfl, hc⟩ := (sym_mem _ _).mp hu
      obtain ⟨a', rfl, ha'⟩ := (ih _ v).mp hv
      refine ⟨Fin.cons c a', by simp [List.ofFn_succ], ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hc
      · simpa using ha' j
    · rintro ⟨a, rfl, ha⟩
      refine ⟨[a 0], (sym_mem _ _).mpr ⟨a 0, rfl, ha 0⟩, List.ofFn (fun i : Fin n => a i.succ),
        (ih _ _).mpr ⟨fun i => a i.succ, rfl, fun i hi => ha i.succ hi⟩, ?_⟩
      simp [List.ofFn_succ]

theorem dnf_mem {n : ℕ} : ∀ (clauses : List (Fin n → Bool)) (w : List Bool),
    w ∈ (dnfRegex clauses).matches' ↔ ∃ clause ∈ clauses, w ∈ (clauseRegex clause).matches' := by
  intro clauses
  induction clauses with
  | nil => intro w; simp [dnfRegex]
  | cons c cs ih =>
    intro w
    simp only [dnfRegex, matches'_add, Language.mem_add, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨cl, hcl, h⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨cl, Or.inr hcl, h⟩
    · rintro ⟨cl, rfl | hcl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨cl, hcl, h⟩

theorem sym_nodes (b : Bool) : regexNodes (symbolRegex b) ≤ 3 := by
  cases b <;> simp [symbolRegex, regexNodes]

theorem clause_nodes : ∀ (n : ℕ) (clause : Fin n → Bool),
    regexNodes (clauseRegex clause) ≤ 4 * n + 1 := by
  intro n
  induction n with
  | zero => intro clause; simp [clauseRegex]; rfl
  | succ n ih =>
    intro clause
    simp only [clauseRegex, regexNodes]
    have := sym_nodes (clause 0)
    have := ih (fun i : Fin n => clause i.succ)
    omega

theorem dnf_nodes {n : ℕ} : ∀ (clauses : List (Fin n → Bool)),
    regexNodes (dnfRegex clauses) ≤ clauses.length * (4 * n + 2) + 1 := by
  intro clauses
  induction clauses with
  | nil => simp [dnfRegex]; rfl
  | cons c cs ih =>
    simp only [dnfRegex, regexNodes, List.length_cons]
    have := clause_nodes n c
    have e : (cs.length + 1) * (4 * n + 2) = cs.length * (4 * n + 2) + (4 * n + 2) :=
      Nat.succ_mul _ _
    rw [e]
    generalize cs.length * (4 * n + 2) = k at *
    omega

end OMA.X_mo_162186

open OMA.S_mo_162186 OMA.X_mo_162186 in
theorem OMA.solution : type_of% @OMA.S_mo_162186.main := by
  intro n clauses
  refine ⟨dnf_nodes clauses, fun word => ?_⟩
  rw [dnf_mem]
  constructor
  · rintro ⟨cl, hcl, hw⟩
    obtain ⟨a, rfl, ha⟩ := (clause_mem n cl _).mp hw
    refine ⟨a, ⟨rfl, cl, hcl, ha⟩, ?_⟩
    rintro b ⟨hb, -⟩
    exact List.ofFn_injective hb.symm
  · rintro ⟨a, ⟨rfl, cl, hcl, ha⟩, -⟩
    exact ⟨cl, hcl, (clause_mem n cl _).mpr ⟨a, rfl, ha⟩⟩
