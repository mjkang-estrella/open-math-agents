import OMAStatements.S_mo_489732

open OMA.S_mo_489732 in
theorem OMA.solution : type_of% @OMA.S_mo_489732.main := by
  intro p q T
  let digits (r : Ray T) (n : ℕ) : Fin (digitCount p q n) :=
    (T.child n (r.1 n)).symm ⟨r.1 (n + 1), r.2.2 n⟩
  let nodes (u : ∀ n, Fin (digitCount p q n)) (n : ℕ) : T.Level n :=
    Nat.rec (motive := T.Level) T.root (fun i w => (T.child i w (u i)).1) n
  let ray (u : ∀ n, Fin (digitCount p q n)) : Ray T :=
    ⟨nodes u, ⟨rfl, fun n => (T.child n (nodes u n) (u n)).2⟩⟩
  have hread (r : Ray T) (n : ℕ) : (T.child n (r.1 n) (digits r n)).1 = r.1 (n + 1) :=
    congrArg Subtype.val ((T.child n (r.1 n)).apply_symm_apply ⟨r.1 (n + 1), r.2.2 n⟩)
  refine ⟨{ toFun := digits, invFun := ray, left_inv := ?_, right_inv := ?_ }, hread⟩
  · intro r
    apply Subtype.ext
    funext n
    change nodes (digits r) n = r.1 n
    induction n with
    | zero => exact r.2.1.symm
    | succ n ih =>
      change (T.child n (nodes (digits r) n) (digits r n)).1 = r.1 (n + 1)
      rw [ih]
      exact hread r n
  · intro u
    funext n
    exact (T.child n (nodes u n)).symm_apply_apply (u n)
