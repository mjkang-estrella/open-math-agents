import OMAStatements.S_mo_306800

theorem OMA.solution : type_of% @OMA.S_mo_306800.main := by
  intro n hn r B
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hset : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < r ∧ ‖x‖ < B} =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (min r B) := by
    ext x
    simp
  rw [hset, EuclideanSpace.volume_ball, Fintype.card_fin]
