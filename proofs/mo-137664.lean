import OMAStatements.S_mo_137664

theorem OMA.solution : type_of% @OMA.S_mo_137664.main := by
  intro m n
  exact Nat.fib_gcd m n
