import OMAStatements.S_mo_10972

namespace OMA.P_mo_10972
open OMA.S_mo_10972

private theorem iterTotal {R : State → State → Prop} (h : ∀ s, ∃ t, R s t) :
    ∀ n s, ∃ t, steps R n s t := by
  intro n
  induction n with
  | zero => exact fun s => ⟨s,rfl⟩
  | succ n ih =>
    intro s
    obtain ⟨u,hu⟩ := h s
    obtain ⟨t,ht⟩ := ih u
    exact ⟨t,u,hu,ht⟩

private lemma total (m : Mode) (N : ℕ) (c : Code) : ∀ s, ∃ t, run m N c s t := by
  classical
  induction c with
  | skip => exact fun s => ⟨s,rfl⟩
  | act a => exact fun s => ⟨_,rfl⟩
  | ask =>
    intro s
    by_cases h : ∃ w, witness N s.gates s.pref w
    · obtain ⟨w,hw⟩ := h
      cases m with
      | decision => exact ⟨_,some [],⟨rfl,w,hw⟩,rfl⟩
      | search => exact ⟨_,some w,hw,rfl⟩
    · exact ⟨_,none,h,rfl⟩
  | seq a b ia ib =>
    intro s
    obtain ⟨u,hu⟩ := ia s
    obtain ⟨t,ht⟩ := ib u
    exact ⟨t,u,hu,ht⟩
  | branch c a b ia ib => intro s; simp only [run]; split <;> first | exact ia s | exact ib s
  | loop a ia => exact iterTotal ia N
  | savePrefix a ih =>
    intro s
    obtain ⟨u,hu⟩ := ih s
    exact ⟨_,u,hu,rfl⟩

private def substAsk (q : Code) : Code → Code
  | .ask => q
  | .skip => .skip
  | .act a => .act a
  | .seq a b => .seq (substAsk q a) (substAsk q b)
  | .branch c a b => .branch c (substAsk q a) (substAsk q b)
  | .loop a => .loop (substAsk q a)
  | .savePrefix a => .savePrefix (substAsk q a)

private lemma iterMono {R S : State → State → Prop} (h : ∀ s t, R s t → S s t)
    (n : ℕ) : ∀ s t, steps R n s t → steps S n s t := by
  induction n with
  | zero => exact fun _ _ ht => ht
  | succ n ih =>
    rintro s t ⟨u,hu,ht⟩
    exact ⟨u,h _ _ hu,ih _ _ ht⟩

private lemma simulation {a b : Mode} {N : ℕ} {q : Code}
    (h : ∀ s t, run b N q s t → run a N .ask s t) (c : Code) :
    ∀ s t, run b N (substAsk q c) s t → run a N c s t := by
  induction c with
  | skip | act => exact fun _ _ H => H
  | ask => exact h
  | seq x y ix iy =>
    rintro s t ⟨u,hu,ht⟩
    exact ⟨u,ix _ _ hu,iy _ _ ht⟩
  | branch c x y ix iy =>
    intro s t H
    simp only [substAsk,run] at H ⊢
    split at H <;> simp_all
  | loop x ix => exact iterMono ix _
  | savePrefix x ix =>
    rintro s t ⟨u,hu,rfl⟩
    exact ⟨u,ix _ _ hu,rfl⟩

private def bitStep : Code := .branch .atBound .skip
  (.seq (.act (.prefixBit false)) (.seq .ask (.branch .success .skip (.act .chooseTrue))))

private def searchProgram : Code := .savePrefix (.seq .ask (.branch .success
  (.seq (.loop bitStep) (.act .outputPrefix)) .skip))

private def decisionProgram : Code := .seq .ask (.act .forgetWord)

private lemma decisionSim (N : ℕ) (s t : State) (H : run .search N decisionProgram s t) :
    run .decision N .ask s t := by
  obtain ⟨u,⟨o,ho,rfl⟩,rfl⟩ := H
  cases o with
  | none => exact ⟨none,ho,rfl⟩
  | some w => exact ⟨some [],⟨rfl,w,ho⟩,rfl⟩

private abbrev possible (N : ℕ) (g : List Gate) (p : Word) := ∃ w, witness N g p w

private lemma alternatives {N : ℕ} {g : List Gate} {p : Word} (h : possible N g p)
    (hne : p.length ≠ N) : possible N g (false::p) ∨ possible N g (true::p) := by
  obtain ⟨w,hl,⟨a,rfl⟩,hok⟩ := h
  rcases a.eq_nil_or_concat' with rfl | ⟨v,b,rfl⟩
  · simp at hl
    contradiction
  · have H : possible N g (b::p) := ⟨(v++[b])++p,hl,⟨v,by simp⟩,hok⟩
    cases b <;> simp_all

private lemma oneBit {N : ℕ} {s t : State} (hs : possible N s.gates s.pref)
    (h : run .decision N bitStep s t) :
    ∃ p o, t = {s with pref := p, out := o} ∧ (∃ a, p = a++s.pref) ∧
      possible N s.gates p ∧ N-p.length ≤ N-s.pref.length-1 := by
  by_cases he : s.pref.length = N
  · have ht : t = s := by simpa [bitStep,run,test,he] using h
    exact ⟨s.pref,s.out,ht,⟨[],rfl⟩,hs,by omega⟩
  · simp only [bitStep,run,test,beq_iff_eq,he,if_false] at h
    obtain ⟨_,rfl,_,⟨o,ho,rfl⟩,hb⟩ := h
    cases o with
    | none =>
      have hn : ¬possible N s.gates (false::s.pref) := ho
      have ht := (alternatives hs he).resolve_left hn
      exact ⟨true::s.pref,none,hb,⟨[true],rfl⟩,ht,by simp; omega⟩
    | some w =>
      have hp : possible N s.gates (false::s.pref) := ho.2
      exact ⟨false::s.pref,some w,hb,⟨[false],rfl⟩,hp,by simp; omega⟩

private lemma manyBits {N : ℕ} (n : ℕ) : ∀ s t, possible N s.gates s.pref →
    steps (run .decision N bitStep) n s t →
    ∃ p o, t = {s with pref := p, out := o} ∧ (∃ a, p = a++s.pref) ∧
      possible N s.gates p ∧ N-p.length ≤ N-s.pref.length-n := by
  induction n with
  | zero =>
    intro s t hs ht
    change t = s at ht
    subst t
    exact ⟨s.pref,s.out,rfl,⟨[],rfl⟩,hs,by omega⟩
  | succ n ih =>
    rintro s t hs ⟨u,hu,ht⟩
    obtain ⟨p,o,rfl,⟨a,ha⟩,hp,hpLen⟩ := oneBit hs hu
    obtain ⟨q,v,rfl,⟨b,hb⟩,hq,hqLen⟩ := ih _ _ hp ht
    change q = b++p at hb
    change N-q.length ≤ N-p.length-n at hqLen
    exact ⟨q,v,rfl,⟨b++a,by rw [hb,ha,List.append_assoc]⟩,hq,by omega⟩

private lemma searchSim (N : ℕ) (s t : State) (H : run .decision N searchProgram s t) :
    run .search N .ask s t := by
  obtain ⟨u,⟨_,⟨o,ho,rfl⟩,hh⟩,rfl⟩ := H
  cases o with
  | none =>
    have he : u = {s with out := none} := hh
    subst u
    exact ⟨none,ho,rfl⟩
  | some w =>
    obtain ⟨v,hv,rfl⟩ := (show run .decision N (.seq (.loop bitStep) (.act .outputPrefix))
      {s with out := some w} u from hh)
    obtain ⟨p,z,rfl,he,⟨x,hx,⟨extra,ha⟩,haOK⟩,hn⟩ :=
      manyBits N {s with out := some w} v ho.2 hv
    change N-p.length ≤ N-s.pref.length-N at hn
    have hl := congrArg List.length ha
    simp at hl
    have hem : extra.length = 0 := by omega
    have hr : extra = [] := List.length_eq_zero_iff.mp hem
    subst extra
    simp at ha
    subst x
    exact ⟨some p,⟨hx,he,haOK⟩,rfl⟩

private lemma transfer {a b : Mode} {L : Set Word} (q : Code)
    (sim : ∀ N s t, run b N q s t → run a N .ask s t) (H : decides a L) : decides b L := by
  obtain ⟨k,c,hc⟩ := H
  exact ⟨k,substAsk q c,fun x => ⟨total _ _ _ _,fun t ht =>
    (hc x).2 t (simulation (sim _) c _ _ ht)⟩⟩

end OMA.P_mo_10972

open OMA.P_mo_10972 in
theorem OMA.solution : type_of% @OMA.S_mo_10972.main := by
  intro L
  exact ⟨transfer searchProgram searchSim,transfer decisionProgram decisionSim⟩
