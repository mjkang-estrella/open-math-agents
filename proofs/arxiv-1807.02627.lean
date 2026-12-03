import OMAStatements.S_arxiv_1807_02627

namespace OMA.X_arxiv_1807_02627
open OMA.S_arxiv_1807_02627
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
def op (G : Globular A) : Composition G := fun i p => p.1.1+p.1.2-G.boundary true i p.1.1
lemma iff_op (G : Globular A) (i : ℕ) (x y z : A) :
    Composes G (op G) i x y z ↔
    G.boundary true i x = G.boundary false i y ∧ x+y-G.boundary true i x=z :=
  ⟨fun ⟨h,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨h,e⟩⟩
lemma laws (G : Globular A) : Strict G (op G) := by
  constructor
  · intro i x; rw [iff_op]; simp [G.above _ _ le_rfl]
  · intro i x; rw [iff_op]; simp [G.above _ _ le_rfl]
  · intro i x y z e
    obtain ⟨h,rfl⟩ := (iff_op ..).mp e
    simp [map_add,map_sub,G.above _ _ le_rfl,h]
  · intro i x y z e
    obtain ⟨h,rfl⟩ := (iff_op ..).mp e
    simp [map_add,map_sub,G.above _ _ le_rfl]
  · intro ε i j x y z hij e
    obtain ⟨h,rfl⟩ := (iff_op ..).mp e
    rw [iff_op]
    simp [map_add,map_sub,G.below _ _ hij,G.above _ _ hij.le,h]
  · intro i x y z u v e e'
    obtain ⟨hy,rfl⟩ := (iff_op ..).mp e
    obtain ⟨hx,rfl⟩ := (iff_op ..).mp e'
    simp [map_add,map_sub,G.above _ _ le_rfl,hy] at hx
    refine ⟨x+y-G.boundary true i x,(iff_op ..).mpr ⟨hx,rfl⟩,(iff_op ..).mpr ⟨?_,?_⟩⟩
    · simp [map_add,map_sub,G.above _ _ le_rfl,hy]
    · simp [map_add,map_sub,G.above _ _ le_rfl]; abel
  · intro i j x y z w a b d hij e₁ e₂ e₃
    obtain ⟨hxy,rfl⟩ := (iff_op ..).mp e₁
    obtain ⟨hzw,rfl⟩ := (iff_op ..).mp e₂
    obtain ⟨hab,rfl⟩ := (iff_op ..).mp e₃
    have hx := congrArg (G.boundary true i) hxy
    have hz := congrArg (G.boundary false i) hzw
    simp only [G.below _ _ hij] at hx hz
    simp only [map_sub,map_add,G.below _ _ hij] at hab
    have hxz : G.boundary true i x = G.boundary false i z := by rw [hx,hz]; simpa [hx,hz] using hab
    refine ⟨x+z-G.boundary true i x,y+w-G.boundary true i y,(iff_op ..).mpr ⟨hxz,rfl⟩,
      (iff_op ..).mpr ⟨hx ▸ hz ▸ hxz,rfl⟩,(iff_op ..).mpr ⟨?_,?_⟩⟩
    · simp [map_add,map_sub,G.above _ _ hij.le,hxy,hzw,hx]
    · simp [map_add,map_sub,G.above _ _ hij.le,G.below _ _ hij,hx]; abel
  · intro i x y z x' y' z' e e'
    obtain ⟨h,rfl⟩ := (iff_op ..).mp e
    obtain ⟨h',rfl⟩ := (iff_op ..).mp e'
    exact (iff_op ..).mpr ⟨by simp [h,h'],by simp; abel⟩
lemma forced (G : Globular A) (c : Composition G) (hc : Strict G c) (i) (p) :
    c i p = op G i p := by
  obtain ⟨⟨x,y⟩,h⟩ := p
  change G.boundary true i x = G.boundary false i y at h
  let u := G.boundary true i x
  have h₁ : Composes G c i x u x := hc.rightUnit i x
  have h₂ : Composes G c i u y y := by change Composes G c i (G.boundary true i x) y y; rw [h]; exact hc.leftUnit i y
  have huu : Composes G c i u u u := by
    have eq : G.boundary true i u = u := G.above _ _ le_rfl x
    simpa only [eq] using hc.rightUnit i u
  let v := c i ⟨(x,y),h⟩
  have hv : Composes G c i x y v := ⟨h,rfl⟩
  obtain ⟨e,e'⟩ := hc.add _ _ _ _ _ _ _ h₁ h₂
  obtain ⟨t,t'⟩ := hc.add _ _ _ _ _ _ _ hv huu
  have ep : (⟨(x+u,y+u),t⟩ : {p : A × A // Matching G i p.1 p.2}) = ⟨(x+u,u+y),e⟩ := Subtype.ext (by simp [add_comm])
  have eq : v+u=x+y := t'.symm.trans ((congrArg (c i) ep).trans e')
  change v = x+y-u
  rw [← eq]; abel
end OMA.X_arxiv_1807_02627
open OMA.S_arxiv_1807_02627 OMA.X_arxiv_1807_02627 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  refine ⟨⟨op G,laws G,fun c h => funext fun i => funext fun p => forced G c h i p⟩,forced G,?_⟩
  intro c d hc hd f hf i x y z e
  obtain ⟨h,rfl⟩ := e
  have m : Matching H i (f x) (f y) := by change H.boundary true i (f x) = H.boundary false i (f y); rw [← hf,← hf,h]
  refine ⟨m,?_⟩
  rw [forced H d hd,forced G c hc]
  simp [op,hf]
