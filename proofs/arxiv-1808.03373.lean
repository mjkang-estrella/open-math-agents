import OMAStatements.S_arxiv_1808_03373

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03373.main := by
  intro ι active source internal x xNext service arrivals turn hsrc hint harr hturn hdyn
  classical
  have hsq : (∑ j ∈ active, (xNext j)^2) - (∑ j ∈ active, (x j)^2) =
      (∑ j ∈ active, (xNext j - x j)^2) + 2 * ∑ j ∈ active, x j * (xNext j - x j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hsq]
  congr 2
  have h1 : ∑ j ∈ active, x j * (xNext j - x j) =
      ∑ j ∈ active, (-(x j * service j) + ∑ i ∈ active, service i * (x j * turn i j)
        + x j * arrivals j) := by
    apply Finset.sum_congr rfl; intro j hj
    have hs : ∑ i ∈ active, service i * (x j * turn i j) =
        x j * ∑ i ∈ active, turn i j * service i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hdyn j hj, hs]
    ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have h2 : ∀ i ∈ active, ∑ j ∈ active, service i * (x j * turn i j) =
      service i * ∑ j ∈ internal, x j * turn i j := by
    intro i _
    rw [← Finset.mul_sum]
    congr 1
    symm
    apply Finset.sum_subset hint
    intro j hj hjn
    rw [hturn i j hj hjn, mul_zero]
  have h3 : ∑ j ∈ active, x j * arrivals j = ∑ j ∈ source, x j * arrivals j := by
    symm
    apply Finset.sum_subset hsrc
    intro j _ hjn
    rw [harr j hjn, mul_zero]
  rw [Finset.sum_congr rfl h2, h3, Finset.sum_neg_distrib]
  have h4 : ∑ i ∈ active, service i * (-(x i) + ∑ j ∈ internal, x j * turn i j) =
      ∑ i ∈ active, -(x i * service i) + ∑ i ∈ active, service i * ∑ j ∈ internal, x j * turn i j := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  rw [h4, Finset.sum_neg_distrib]
