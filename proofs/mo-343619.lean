import OMAStatements.S_mo_343619

namespace OMA.X_mo_343619

open OMA.S_mo_343619

abbrev Instruction := ℕ × (ℤ × ℕ)

def push (a : ℤ) : Instruction := (0, a, 0)

def varCode (j : ℕ) : Circuit := [(1, 0, j), (4, 0, 0)]

def termCode (t : ℤ × List ℕ) : Circuit :=
  push t.1 :: t.2.flatMap varCode ++ [(2, 0, 0)]

def compile (p : SparsePolynomial) : Circuit := push 0 :: p.flatMap termCode

lemma primPush : Primrec push :=
  Primrec.pair (Primrec.const _) (Primrec.pair Primrec.id (Primrec.const _))

lemma primVar : Primrec varCode :=
  Primrec.list_cons.comp
    (Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _) Primrec.id))
    (Primrec.const _)

lemma primTerm : Primrec termCode := by
  have hvars : Primrec (fun t : ℤ × List ℕ => t.2.flatMap varCode) :=
    Primrec.list_flatMap Primrec.snd (primVar.comp Primrec.snd)
  exact Primrec.list_cons.comp (primPush.comp Primrec.fst)
    (Primrec.list_append.comp hvars (Primrec.const _))

lemma primCompile : Primrec compile :=
  Primrec.list_cons.comp (Primrec.const _)
    (Primrec.list_flatMap Primrec.id (primTerm.comp Primrec.snd))

lemma execVars (x : ℕ → ℤ) (l : List ℕ) (a : ℤ) (s : List ℤ) :
    (l.flatMap varCode).foldl (step x) (a :: s) = a * (l.map x).prod :: s := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    simp [varCode, step, List.foldl_append, ih, mul_assoc]

lemma execTerms (x : ℕ → ℤ) (p : SparsePolynomial) (a : ℤ) (s : List ℤ) :
    (p.flatMap termCode).foldl (step x) (a :: s) = (a + evalPolynomial x p) :: s := by
  induction p generalizing a with
  | nil => simp [evalPolynomial]
  | cons t p ih =>
    simp [termCode, push, step, List.foldl_append, execVars, ih, evalPolynomial, add_assoc]

lemma exec (x : ℕ → ℤ) (p : SparsePolynomial) :
    (compile p).foldl (step x) [] = [evalPolynomial x p] := by
  simp [compile, push, step, execTerms]

end OMA.X_mo_343619

open OMA.S_mo_343619 OMA.X_mo_343619 in
theorem OMA.solution : type_of% @OMA.S_mo_343619.main := by
  refine ⟨compile, primCompile.to_comp, fun p => ?_⟩
  simp [exec]
