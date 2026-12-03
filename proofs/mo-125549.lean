import OMAStatements.S_mo_125549

namespace SplitLattice
open OMA.S_mo_125549

noncomputable def vec (a b c d : ℤ) : V 2 0 ℝ :=
  ((![a,b], ![-(d:ℝ),c]),fun j ↦ Fin.elim0 j)

lemma vec_in (a b c d : ℤ) : vec a b c d ∈ lattice 2 0 := by
  refine ⟨((![a,b],![-d,c]),fun j ↦ Fin.elim0 j),?_⟩
  apply Prod.ext
  · apply Prod.ext <;> funext i <;> fin_cases i <;> simp [embed,vec]
  · funext j; exact j.elim0

lemma repr {x : V 2 0 ℝ} (hx : x ∈ lattice 2 0) : ∃ a b c d, x=vec a b c d := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨z.1.1 0,z.1.1 1,z.1.2 1,-z.1.2 0,?_⟩
  apply Prod.ext
  · apply Prod.ext <;> funext i <;> fin_cases i <;> simp [embed,vec]
  · funext j; exact j.elim0

def pairing (a b c d A B C D : ℤ) := -a*D-d*A+b*C+c*B

lemma bil (a b c d A B C D : ℤ) :
    form (vec a b c d) (vec A B C D) = pairing a b c d A B C D := by
  simp [form,vec,Fin.sum_univ_two,pairing]
  ring

lemma self (a b c d : ℤ) : form (vec a b c d) (vec a b c d) = -2*((a*d-b*c:ℤ):ℝ) := by
  rw [bil]
  push_cast
  unfold pairing
  push_cast
  ring

lemma addVec (a b c d A B C D k : ℤ) :
    vec a b c d + (k:ℝ) • vec A B C D =
    vec (a+k*A) (b+k*B) (c+k*C) (d+k*D) := by
  apply Prod.ext
  · apply Prod.ext <;> funext i <;> fin_cases i <;> simp [vec] <;> ring
  · funext j; exact j.elim0

lemma reflectVec {A B C D : ℤ} (h : form (vec A B C D) (vec A B C D) = -2)
    (a b c d : ℤ) :
    reflect (vec A B C D) (vec a b c d) =
      let k := pairing a b c d A B C D
      vec (a+k*A) (b+k*B) (c+k*C) (d+k*D) := by
  rw [reflect,h,bil]
  rw [show 2*(pairing a b c d A B C D:ℝ)/(-2) = -(pairing a b c d A B C D:ℝ) by ring,
    neg_smul,sub_neg_eq_add]
  exact addVec ..

noncomputable def T := vec 1 0 0 (-1)
noncomputable def S := vec 1 1 0 (-1)

lemma actTwo (a b c d : ℤ) : action [S,T] (vec a b c d) =
    vec (a-c) (b-d+a-c) c (d+c) := by
  change reflect S (reflect T (vec a b c d)) = _
  have rt : reflect T (vec a b c d) = vec d b c a := by
    rw [reflect,T,self,bil]
    apply Prod.ext
    · apply Prod.ext <;> funext i <;> fin_cases i <;> norm_num [vec,pairing] <;> ring
    · funext j; exact j.elim0
  rw [rt,reflect,S,self,bil]
  apply Prod.ext
  · apply Prod.ext <;> funext i <;> fin_cases i <;> norm_num [vec,pairing] <;> ring
  · funext j; exact j.elim0

def color (a b c d : ZMod 3) : Prop :=
  a*d-b*c = -1 ∧ (a=d ∨ (b=0 ∧ c=0 ∧ a= -d))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma colorStep : ∀ a b c d A B C D : ZMod 3,
    A*D-B*C=1 → color a b c d →
    let k := -a*D-d*A+b*C+c*B
    color (a+k*A) (b+k*B) (c+k*C) (d+k*D) := by
  let valid (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : Prop :=
    let (a,b,c,d) := x
    let (A,B,C,D) := y
    let k := -a*D-d*A+b*C+c*B
    A*D-B*C=1 → color a b c d → color (a+k*A) (b+k*B) (c+k*C) (d+k*D)
  have aux : ∀ x y, valid x y := by
    unfold valid color
    dsimp only
    decide
  intro a b c d A B C D
  exact aux (a,b,c,d) (A,B,C,D)

def Good (x : V 2 0 ℝ) : Prop := ∃ a b c d : ℤ,
  x=vec a b c d ∧ color a b c d

lemma goodStep {w x : V 2 0 ℝ} (hw : w ∈ lattice 2 0 ∧ form w w = -2) (hx : Good x) :
    Good (reflect w x) := by
  obtain ⟨A,B,C,D,rfl⟩ := repr hw.1
  obtain ⟨a,b,c,d,rfl,hx⟩ := hx
  let k := pairing a b c d A B C D
  refine ⟨a+k*A,b+k*B,c+k*C,d+k*D,reflectVec hw.2 ..,?_⟩
  have hh := hw.2
  rw [self] at hh
  have hz : A*D-B*C=1 := by exact_mod_cast (show ((A*D-B*C:ℤ):ℝ) = 1 by linarith)
  have hm : (A:ZMod 3)*D-(B:ZMod 3)*C=1 := by simpa using congrArg (fun n : ℤ ↦ (n : ZMod 3)) hz
  simpa [k,pairing] using colorStep _ _ _ _ _ _ _ _ hm hx

lemma goodList (ws : List (V 2 0 ℝ)) (hw : ∀ w ∈ ws, w ∈ lattice 2 0 ∧ form w w= -2)
    {x : V 2 0 ℝ} (hx : Good x) : Good (action ws x) := by
  induction ws with
  | nil => exact hx
  | cons w ws ih =>
    apply goodStep (hw w (by simp))
    exact ih (fun v hv ↦ hw v (by simp [hv]))

lemma starts : Good T := ⟨1,0,0,-1,rfl,by unfold color; decide⟩

lemma endsBad : ¬ Good (action [S,T] T) := by
  change ¬ Good (action [S,T] (vec 1 0 0 (-1)))
  rw [actTwo]
  rintro ⟨a,b,c,d,h,hc⟩
  have ha := congrArg (fun z : V 2 0 ℝ ↦ z.1.1 0) h
  have hb := congrArg (fun z : V 2 0 ℝ ↦ z.1.1 1) h
  have hC := congrArg (fun z : V 2 0 ℝ ↦ z.1.2 1) h
  have hd := congrArg (fun z : V 2 0 ℝ ↦ z.1.2 0) h
  norm_num [vec] at ha hb hC hd
  obtain rfl : a=1 := by exact_mod_cast ha.symm
  obtain rfl : b=2 := by exact_mod_cast hb.symm
  obtain rfl : c=0 := by exact_mod_cast hC.symm
  obtain rfl : d= -1 := by exact_mod_cast (show (d:ℝ)= -1 by linarith)
  exact (by unfold color; decide : ¬color 1 2 0 (-1)) (by simpa using hc)

end SplitLattice

open SplitLattice OMA.S_mo_125549

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125549.main) := by
  intro h
  have ht : form T T=2 := by norm_num [T,self]
  have hs : form S S=2 := by norm_num [S,self]
  have preserves : action [S,T] '' lattice 2 0 = lattice 2 0 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,b,c,d,rfl⟩ := repr hx
      rw [actTwo]; exact vec_in ..
    · intro hy
      obtain ⟨a,b,c,d,rfl⟩ := repr hy
      refine ⟨_,vec_in (a+c) (b-a+d-c) c (d-c),?_⟩
      rw [actTwo]
      congr 1 <;> ring
  obtain ⟨ws,hw,he⟩ := h 2 0 [S,T] (by simp [hs,ht]) (by norm_num [hs,ht]) preserves
  exact endsBad (he ▸ goodList ws hw starts)

