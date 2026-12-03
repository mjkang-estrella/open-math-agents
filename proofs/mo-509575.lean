import OMAStatements.S_mo_509575

namespace OMA.CardinalitySyntax
open OMA.S_mo_509575
variable {D V : Type} {M : Str D}

private def allF {V} (p : F (Option V)) : F V := .neg (.ex (.neg p))
private def impF {V} (p q : F V) : F V := .neg (.conj p (.neg q))
private def orF {V} (p q : F V) : F V := impF (.neg p) q
private def iffF {V} (p q : F V) : F V := .conj (impF p q) (impF q p)

private theorem ea (p : F (Option V)) (v : V → D) :
    eval M (allF p) v ↔ ∀ x, eval M p (env x v) := by classical simp [allF,eval]
private theorem ei (p q : F V) (v : V → D) :
    eval M (impF p q) v ↔ (eval M p v → eval M q v) := by classical simp [impF,eval]
private theorem eo (p q : F V) (v : V → D) :
    eval M (orF p q) v ↔ eval M p v ∨ eval M q v := by classical rw [orF,ei]; change (¬_ → _) ↔ _; tauto
private theorem ee (p q : F V) (v : V → D) :
    eval M (iffF p q) v ↔ (eval M p v ↔ eval M q v) := by
  change (_ ∧ _) ↔ _; rw [ei,ei]; tauto

private def incF (Y X : V) : F V := allF <| impF (.mem none (some Y)) (.mem none (some X))
private def propF (Y X : V) : F V := .conj (incF Y X)
  (.ex (.conj (.mem none (some X)) (.neg (.mem none (some Y)))))
private def ltF (a b : V) : F V := .ex (.ex (
  .conj (.neg (.num (some none))) (.conj (.neg (.num none))
    (.conj (propF (some none) none) (.conj (.size (some none) (some (some a)))
      (.size none (some (some b))))))))
private def leF (a b : V) : F V := orF (.eq a b) (ltF a b)

private theorem einc (Y X : V) (v : V → D) :
    eval M (incF Y X) v ↔ ∀ y, M.mem y (v Y) → M.mem y (v X) := by
  simp [incF,ea,ei,eval,env]
private theorem eprop (Y X : V) (v : V → D) :
    eval M (propF Y X) v ↔ Proper M (v Y) (v X) := by
  simp [propF,eval,einc,Proper,env]
private theorem elt (a b : V) (v : V → D) :
    eval M (ltF a b) v ↔ Lt M (v a) (v b) := by simp [ltF,eval,eprop,Lt,env]
private theorem ele (a b : V) (v : V → D) :
    eval M (leF a b) v ↔ Le M (v a) (v b) := by simp [leF,eo,elt,Le,eval]

private def Sat (M : Str D) (p : F (Option D)) (x : D) := eval M p (env x id)
private def rep (M : Str D) (X : D) (P : D → Prop) := ¬ M.num X ∧ ∀ x, M.mem x X ↔ P x
private def bounded (M : Str D) (X : D) := ∃ n, M.num n ∧ ∀ x, M.mem x X → Le M x n

variable {u : Bool}
private theorem transLt (H : Models u M) {a b c : D} (h : Lt M a b) (k : Lt M b c) : Lt M a c := by
  obtain ⟨Y,X,hY,hX,hYX,rfl,rfl⟩ := k
  obtain ⟨Z,hZ,hZY,hZa⟩ := H.actuation Y a hY h
  exact ⟨Z,X,hZ,hX,⟨fun i hi => hYX.1 i (hZY.1 i hi),by
    obtain ⟨i,hi,hni⟩ := hYX.2
    exact ⟨i,hi,fun hz => hni (hZY.1 _ hz)⟩⟩,hZa,rfl⟩
private theorem transLe (H : Models u M) {a b c : D} (h : Le M a b) (k : Le M b c) : Le M a c := by
  obtain rfl | h := h
  · exact k
  obtain rfl | k := k
  · exact Or.inr h
  exact Or.inr (transLt H h k)
private theorem noOpp (H : Models u M) {a b : D} (h : Lt M a b) : ¬ Le M b a := by
  rintro (rfl | h')
  · exact H.irreflexive _ h
  exact H.irreflexive _ (transLt H h h')

private theorem total (H : Models u M) {a b : D} (ha : M.num a) (hb : M.num b) :
    Le M a b ∨ Le M b a := by
  classical
  by_cases h : Lt M a b
  · exact Or.inl (Or.inr h)
  let p : F (Option D) := orF (.eq none (some a)) (.eq none (some b))
  obtain ⟨X,hX,_⟩ := H.comprehension a ha p
  have cut (y : D) : M.mem y X ↔ M.num y ∧ ¬Lt M a y ∧ (y=a ∨ y=b) := by
    simpa [p,eo,eval,env] using hX.2 y
  have ma := (cut a).2 ⟨ha,H.irreflexive _,Or.inl rfl⟩
  have mb := (cut b).2 ⟨hb,h,Or.inr rfl⟩
  obtain ⟨y,hy,least⟩ := H.order X ⟨a,ma⟩
  obtain rfl | rfl := ((cut y).1 hy).2.2
  · exact Or.inl (least _ mb)
  · exact Or.inr (least _ ma)

private theorem cutSet (H : Models u M) (p : F (Option D)) (n : D) (hn : M.num n)
    (bound : ∀ y, Sat M p y → M.num y ∧ Le M y n) : ∃ X, rep M X (Sat M p) := by
  obtain ⟨X,hX,_⟩ := H.comprehension n hn p
  refine ⟨X,hX.1,fun y => ⟨fun hy => ((hX.2 y).1 hy).2.2,fun hy => ?_⟩⟩
  exact (hX.2 y).2 ⟨(bound y hy).1,fun lt => noOpp H lt (bound y hy).2,hy⟩

private theorem minimum (H : Models u M) (p : F (Option D))
    (h : ∃ a, M.num a ∧ Sat M p a) : ∃ c, M.num c ∧ Sat M p c ∧
      ∀ y, M.num y → Sat M p y → Le M c y := by
  classical
  obtain ⟨a,ha,hpa⟩ := h
  obtain ⟨X,hX,_⟩ := H.comprehension a ha p
  have ma := (hX.2 a).2 ⟨ha,H.irreflexive _,hpa⟩
  obtain ⟨c,hc,minc⟩ := H.order X ⟨a,ma⟩
  refine ⟨c,(H.typed _ _ hc).1,((hX.2 c).1 hc).2.2,fun y hy hpy => ?_⟩
  by_cases lt : Lt M a y
  · exact transLe H (minc _ ma) (Or.inr lt)
  · exact minc _ ((hX.2 y).2 ⟨hy,lt,hpy⟩)

private def tailP (M : Str D) (X a Y : D) :=
  rep M Y (fun t => M.mem t X ∧ Le M a t)
private def tailF (X a : D) : F (Option D) := .conj (.mem none (some X)) (leF (some a) none)
private theorem tailExists (H : Models u M) {X : D} (hb : bounded M X) (a : D) :
    ∃ Y, tailP M X a Y := by
  obtain ⟨n,hn,hb⟩ := hb
  have hf (t : D) : Sat M (tailF X a) t ↔ M.mem t X ∧ Le M a t := by
    simp [Sat,tailF,eval,ele,env]
  obtain ⟨Y,hs,hy⟩ := cutSet H (tailF X a) n hn (fun t ht =>
    ⟨(H.typed _ _ ((hf _).1 ht).1).1,hb _ ((hf _).1 ht).1⟩)
  exact ⟨Y,hs,fun t => (hy t).trans (hf t)⟩

private def tailSizeF (X : D) : F (Option D) :=
  .ex (.ex (.conj (.mem (some none) (some (some (some X))))
    (.conj (.neg (.num none)) (.conj (.size none (some (some none)))
      (allF (iffF (.mem none (some none)) (.conj (.mem none (some (some (some (some X)))))
        (leF (some (some none)) none))))))))
private theorem ets (X t : D) : Sat M (tailSizeF X) t ↔
    ∃ a Y, M.mem a X ∧ ¬M.num Y ∧ M.size Y = t ∧
      ∀ j, M.mem j Y ↔ M.mem j X ∧ Le M a j := by
  simp [Sat,tailSizeF,eval,ea,ee,ele,env]

private theorem maximum (H : Models u M) {X : D} (hb : bounded M X) (non : ∃ a, M.mem a X) :
    ∃ a, M.mem a X ∧ ∀ z, M.mem z X → Le M z a := by
  obtain ⟨a,ha⟩ := non
  obtain ⟨Y,hY,hYA⟩ := tailExists H hb a
  obtain ⟨c,_,hc,minc⟩ := minimum H (tailSizeF X)
    ⟨M.size Y,H.sizeType _,(ets _ _).2 ⟨a,Y,ha,hY,rfl,hYA⟩⟩
  obtain ⟨z,Z,hz,hZ,hsize,hZz⟩ := (ets _ _).1 hc
  refine ⟨z,hz,fun w hw => ?_⟩
  by_contra bad
  have lt : Lt M z w := by
    obtain h | h := total H (H.typed _ _ hz).1 (H.typed _ _ hw).1
    · obtain rfl | h := h
      · exact False.elim (bad (Or.inl rfl))
      · exact h
    · exact False.elim (bad h)
  obtain ⟨B,hB,hBw⟩ := tailExists H hb w
  have small : Lt M (M.size B) c := ⟨B,Z,hB,hZ,⟨fun j hj => (hZz j).2
    ⟨((hBw j).1 hj).1,transLe H (Or.inr lt) ((hBw j).1 hj).2⟩,
    ⟨z,(hZz z).2 ⟨hz,Or.inl rfl⟩,fun hj => noOpp H lt ((hBw z).1 hj).2⟩⟩,rfl,hsize⟩
  exact noOpp H small (minc _ (H.sizeType _) ((ets _ _).2 ⟨w,B,hw,hB,rfl,hBw⟩))

private def boundedF (X : V) : F V := .ex (.conj (.num none) (allF
  (impF (.mem none (some (some X))) (leF none (some none)))))
private theorem eb (X : V) (v : V → D) : eval M (boundedF X) v ↔ bounded M (v X) := by
  simp [boundedF,eval,ea,ei,ele,bounded,env]
private def sizesF (S : D) : F (Option D) :=
  .ex (.conj (.neg (.num none)) (.conj (.size none (some none))
    (.conj (incF none (some (some S))) (boundedF none))))
private theorem esizes (S t : D) : Sat M (sizesF S) t ↔ ∃ Y,
    ¬M.num Y ∧ M.size Y = t ∧ (∀ y, M.mem y Y → M.mem y S) ∧ bounded M Y := by
  simp [Sat,sizesF,eval,einc,eb,env]

private theorem allBounded (H : Models u M) (S : D) (hS : ¬M.num S) : bounded M S := by
  classical
  by_contra unbounded
  have strict {Y : D} (sub : ∀ y, M.mem y Y → M.mem y S) (bd : bounded M Y) :
      Proper M Y S := by
    refine ⟨sub,?_⟩
    by_contra! fail
    obtain ⟨n,hn,hY⟩ := bd
    exact unbounded ⟨n,hn,fun y hy => hY _ (fail y hy)⟩
  obtain ⟨C,hC,hmem⟩ := cutSet H (sizesF S) (M.size S) (H.sizeType _) (by
    intro a ha
    obtain ⟨Y,hY,rfl,sub,bd⟩ := (esizes _ _).1 ha
    exact ⟨H.sizeType _,Or.inr ⟨Y,S,hY,hS,strict sub bd,rfl,rfl⟩⟩)
  have cb : bounded M C := by
    refine ⟨M.size S,H.sizeType _,fun a ha => ?_⟩
    obtain ⟨Y,hY,rfl,sub,bd⟩ := (esizes _ _).1 ((hmem a).1 ha)
    exact Or.inr ⟨Y,S,hY,hS,strict sub bd,rfl,rfl⟩
  obtain ⟨n,hn⟩ := H.inhabitedNum
  obtain ⟨E,hE,_⟩ := H.comprehension n hn (.neg (.eq none none))
  have empty (x : D) : ¬ M.mem x E := fun hx => ((hE.2 x).1 hx).2.2 rfl
  have non : M.mem (M.size E) C := (hmem _).2 ((esizes _ _).2 ⟨E,hE.1,rfl,
    fun x hx => (empty x hx).elim,⟨n,hn,fun x hx => (empty x hx).elim⟩⟩)
  obtain ⟨t,ht,large⟩ := maximum H cb ⟨_,non⟩
  obtain ⟨Y,hY,hy,sub,bd⟩ := (esizes _ _).1 ((hmem t).1 ht)
  obtain ⟨x,hxS,hxY⟩ := (strict sub bd).2
  obtain ⟨k,hk,hkY⟩ := bd
  obtain ⟨b,hb,hkb,hxb⟩ : ∃ b, M.num b ∧ Le M k b ∧ Le M x b := by
    obtain h | h := total H hk (H.typed _ _ hxS).1
    · exact ⟨x,(H.typed _ _ hxS).1,h,Or.inl rfl⟩
    · exact ⟨k,hk,Or.inl rfl,h⟩
  let p : F (Option D) := orF (.mem none (some Y)) (.eq none (some x))
  have ep (j : D) : Sat M p j ↔ M.mem j Y ∨ j = x := by simp [Sat,p,eo,eval,env]
  have lim (j : D) (hj : Sat M p j) : M.num j ∧ Le M j b := by
    obtain hj | rfl := (ep j).1 hj
    · exact ⟨(H.typed _ _ hj).1,transLe H (hkY _ hj) hkb⟩
    · exact ⟨(H.typed _ _ hxS).1,hxb⟩
  obtain ⟨Z,hZ,hZp⟩ := cutSet H p b hb lim
  have liftY (j : D) (hj : M.mem j Y) := (hZp j).2 ((ep j).2 (Or.inl hj))
  have xZ := (hZp x).2 ((ep x).2 (Or.inr rfl))
  have lt : Lt M t (M.size Z) := ⟨Y,Z,hY,hZ,⟨liftY,⟨x,xZ,hxY⟩⟩,hy,rfl⟩
  apply noOpp H lt (large _ ((hmem _).2 ((esizes _ _).2 ?_)))
  refine ⟨Z,hZ,rfl,fun j hj => ?_,⟨b,hb,fun j hj => (lim j ((hZp j).1 hj)).2⟩⟩
  obtain h | rfl := (ep j).1 ((hZp j).1 hj)
  · exact sub _ h
  · exact hxS

private theorem extSet (H : Models true M) {X Y : D} (hX : ¬ M.num X) (hY : ¬ M.num Y)
    (same : ∀ t, M.mem t X ↔ M.mem t Y) : X = Y := by
  obtain ⟨n,hn,bd⟩ := allBounded H X hX
  let p : F (Option D) := .mem none (some X)
  have cx : Cut M n p X := ⟨hX,fun t => ⟨fun ht => ⟨(H.typed _ _ ht).1,
    fun lt => noOpp H lt (bd _ ht),ht⟩,fun ht => ht.2.2⟩⟩
  have cy : Cut M n p Y := ⟨hY,fun t => (same t).symm.trans (cx.2 t)⟩
  obtain ⟨Z,_,unique⟩ := H.comprehension n hn p
  exact (unique rfl _ cx).trans (unique rfl _ cy).symm

private structure Pres (M : Str D) (f : D ≃ D) : Prop where
  num : ∀ x, M.num (f x) ↔ M.num x
  mem : ∀ x y, M.mem (f x) (f y) ↔ M.mem x y
  size : ∀ x, M.size (f x) = f (M.size x)

private theorem invariant {f : D ≃ D} (h : Pres M f) (p : F V) (v : V → D) :
    eval M p (f ∘ v) ↔ eval M p v := by
  induction p with
  | eq a b => exact f.injective.eq_iff
  | num a => exact h.num _
  | mem a b => exact h.mem _ _
  | size a b => change M.size (f _) = f _ ↔ _; rw [h.size,f.injective.eq_iff]; rfl
  | neg p ih => exact not_congr (ih _)
  | conj p q ih jh => exact and_congr (ih _) (jh _)
  | ex p ih =>
    change (∃ x, eval M p (env x (f ∘ v))) ↔ ∃ x, eval M p (env x v)
    have step (x : D) : eval M p (env (f x) (f ∘ v)) ↔ eval M p (env x v) := by
      have eq : env (f x) (f ∘ v) = f ∘ env x v := by funext i; cases i <;> rfl
      rw [eq]; exact ih _
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := f.surjective y
      exact ⟨x,(step x).1 hy⟩
    · rintro ⟨x,hx⟩
      exact ⟨f x,(step x).2 hx⟩

private theorem translated {f : D ≃ D} {N : Str D} {view : View} (h : Pres M f)
    (hv : Defines view M N) : Pres N f := by
  have ev (p : F Bool) (x y : D) : eval M p (fun b : Bool => if b then f y else f x) ↔
      eval M p (fun b : Bool => if b then y else x) := by
    convert invariant h p (fun b : Bool => if b then y else x) using 2
    funext b
    cases b <;> rfl
  refine ⟨fun x => (hv.1 _).trans ((invariant h _ _).trans (hv.1 x).symm),
    fun x y => (hv.2.1 _ _).trans ((ev _ _ _).trans (hv.2.1 x y).symm),fun x => ?_⟩
  apply (hv.2.2 _ _).2
  exact (ev _ _ _).2 ((hv.2.2 _ _).1 rfl)

private theorem mapLt {f : D ≃ D} (h : Pres M f) {a b} (lt : Lt M a b) : Lt M (f a) (f b) := by
  obtain ⟨Y,X,hY,hX,hp,rfl,rfl⟩ := lt
  refine ⟨f Y,f X,fun hy => hY ((h.num _).1 hy),fun hx => hX ((h.num _).1 hx),
    ⟨?_,?_⟩,h.size _,h.size _⟩
  · intro t ht
    obtain ⟨s,rfl⟩ := f.surjective t
    exact (h.mem _ _).2 (hp.1 _ ((h.mem _ _).1 ht))
  · obtain ⟨s,hs,hs'⟩ := hp.2
    exact ⟨f s,(h.mem _ _).2 hs,fun ht => hs' ((h.mem _ _).1 ht)⟩

private theorem rigid (H : Models true M) {f : D ≃ D} (h : Pres M f)
    (inv : Function.Involutive f) : ∀ x, f x = x := by
  have fixed (x : D) (hx : M.num x) : f x = x := by
    obtain (eq | lt) | (eq | lt) := total H hx ((h.num _).2 hx)
    · exact eq.symm
    · have rev := mapLt h lt
      rw [inv x] at rev
      exact (noOpp H lt (Or.inr rev)).elim
    · exact eq
    · have rev := mapLt h lt
      rw [inv x] at rev
      exact (noOpp H lt (Or.inr rev)).elim
  intro X
  by_cases hn : M.num X
  · exact fixed _ hn
  apply extSet H (fun hh => hn ((h.num _).1 hh)) hn
  intro t
  by_cases ht : M.num t
  · simpa [fixed t ht] using h.mem t X
  · exact iff_of_false (fun hm => ht (H.typed _ _ hm).1) (fun hm => ht (H.typed _ _ hm).1)

private abbrev Dom := ℕ ⊕ (Finset ℕ × Bool)
private def weak : Str Dom where
  num := fun x => match x with | .inl _ => True | .inr _ => False
  mem := fun x X => match x,X with
    | .inl n,.inr (s,_) => n ∈ s
    | _,_ => False
  size := fun X => match X with | .inl n => .inl n | .inr (s,_) => .inl s.card

private theorem propWeak (s t : Finset ℕ) (i j : Bool) :
    Proper weak (.inr (s,i)) (.inr (t,j)) ↔ s ⊂ t := by
  constructor
  · rintro ⟨sub,x,ht,hs⟩
    have st : s ⊆ t := fun n hn => sub (.inl n) hn
    cases x with
    | inl n => exact Finset.ssubset_iff_subset_ne.mpr ⟨st,fun eq => hs (eq ▸ ht : n ∈ s)⟩
    | inr u => exact ht.elim
  · intro st
    obtain ⟨n,hnt,hns⟩ := SetLike.exists_of_lt st
    refine ⟨fun x hx => ?_,.inl n,hnt,hns⟩
    cases x with
    | inl n => exact st.le hx
    | inr u => exact hx.elim

private theorem ltWeak (a b : ℕ) : Lt weak (.inl a) (.inl b) ↔ a < b := by
  constructor
  · rintro ⟨Y,X,hY,hX,hp,hy,hx⟩
    cases Y with
    | inl n => exact (hY trivial).elim
    | inr s =>
      cases X with
      | inl n => exact (hX trivial).elim
      | inr t =>
        obtain ⟨s,i⟩ := s
        obtain ⟨t,j⟩ := t
        have h1 : s.card = a := Sum.inl.inj hy
        have h2 : t.card = b := Sum.inl.inj hx
        rw [← h1,← h2]
        exact Finset.card_lt_card ((propWeak _ _ _ _).1 hp)
  · intro lt
    exact ⟨.inr (Finset.range a,false),.inr (Finset.range b,false),id,id,
      (propWeak _ _ _ _).2 (Finset.ssubset_iff_subset_ne.2 ⟨Finset.range_mono lt.le,fun e => lt.ne (by simpa using congrArg Finset.card e)⟩),by simp [weak],by simp [weak]⟩

private theorem weakModels : Models false weak := by
  classical
  constructor
  · exact ⟨.inl 0,trivial⟩
  · intro x X hx
    cases x <;> cases X <;> simp_all [weak]
  · rintro (n | ⟨s,b⟩) <;> trivial
  · rintro (n | ⟨s,b⟩) hn
    · rfl
    · exact hn.elim
  · rintro (n | ⟨s,b⟩) hn
    · exact ⟨.inr (Finset.range n,false),id,by simp [weak]⟩
    · exact hn.elim
  · rintro (n | ⟨s,b⟩) hn p
    · let S := (Finset.range (n+1)).filter fun k => Sat weak p (.inl k)
      refine ⟨.inr (S,false),⟨id,?_⟩,by intro h; cases h⟩
      rintro (k | ⟨s,i⟩)
      · change k ∈ S ↔ True ∧ ¬Lt weak (.inl n) (.inl k) ∧ Sat weak p (.inl k)
        simp [S,ltWeak,Nat.lt_succ_iff]
      · simp [weak]
    · exact hn.elim
  · rintro (n | ⟨s,i⟩) lt
    · exact (lt_irrefl n) ((ltWeak _ _).1 lt)
    · obtain ⟨Y,_,_,_,_,hy,_⟩ := lt
      cases Y <;> cases hy
  · rintro (n | ⟨s,i⟩) (a | ⟨t,j⟩) hn lt
    · exact (hn trivial).elim
    · exact (hn trivial).elim
    · have h := (ltWeak _ _).1 lt
      obtain ⟨t,ts,tc⟩ := Finset.exists_subset_card_eq h.le
      have ne : t ≠ s := fun e => (ne_of_lt h) (tc ▸ congrArg Finset.card e)
      exact ⟨.inr (t,false),id,(propWeak _ _ _ _).2 (Finset.ssubset_iff_subset_ne.2 ⟨ts,ne⟩),
        congrArg Sum.inl tc⟩
    · obtain ⟨Y,_,_,_,_,hy,_⟩ := lt
      cases Y <;> cases hy
  · rintro (n | ⟨s,i⟩) ⟨x,hx⟩
    · cases x <;> cases hx
    · cases x with
      | inr u => exact hx.elim
      | inl k =>
        have non : s.Nonempty := ⟨k,hx⟩
        refine ⟨.inl (s.min' non),s.min'_mem non,?_⟩
        rintro (a | u) ha
        · obtain eq | lt := (s.min'_le a ha).eq_or_lt
          · exact Or.inl (congrArg Sum.inl eq)
          · exact Or.inr ((ltWeak _ _).2 lt)
        · exact ha.elim

private def flipD : Dom → Dom
  | .inl n => .inl n
  | .inr (s,b) => .inr (s,!b)
private theorem flipInv : Function.Involutive flipD := by
  rintro (n | ⟨s,b⟩)
  · rfl
  · cases b <;> rfl
private def flipE : Dom ≃ Dom := flipInv.toPerm
private theorem flipPres : Pres weak flipE := by
  refine ⟨?_,?_,?_⟩
  · rintro (n | ⟨s,b⟩) <;> rfl
  · rintro (n | ⟨s,b⟩) (k | ⟨t,i⟩) <;> rfl
  · rintro (n | ⟨s,b⟩) <;> rfl

end OMA.CardinalitySyntax

open OMA.S_mo_509575 OMA.CardinalitySyntax in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509575.main) := by
  intro hyp
  obtain ⟨u,_,weakToStrong,_⟩ := hyp
  obtain ⟨N,hN,defN,_⟩ := weakToStrong Dom weak weakModels
  have eq := rigid hN (translated flipPres defN) flipInv (.inr (∅,false))
  change (Sum.inr (∅,true) : Dom) = .inr (∅,false) at eq
  cases eq

