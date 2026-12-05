import OMAStatements.S_mo_229254

open OMA.S_mo_229254

theorem OMA.solution : type_of% @OMA.S_mo_229254.main := by
  constructor
  · intro a1 a2 a3 a4 p q r h
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have ha1 : a1 = -p-r-5 := by
      linear_combination (1/6 : ℂ) * h1 - (1/4 : ℂ) * h2 + (1/6 : ℂ) * h3 - (1/24 : ℂ) * h4
    have ha2 : a2 = p*r+q-9 := by
      linear_combination (3/2 : ℂ) * h1 - 2 * h2 + (7/6 : ℂ) * h3 - (1/4 : ℂ) * h4
    have ha3 : a3 = 1-p-q*r-10 := by
      linear_combination (13/3 : ℂ) * h1 - (19/4 : ℂ) * h2 + (7/3 : ℂ) * h3 - (11/24 : ℂ) * h4
    have ha4 : a4 = q-r-5 := by
      linear_combination 4 * h1 - 3 * h2 + (4/3 : ℂ) * h3 - (1/4 : ℂ) * h4
    rw [ha1, ha2, ha3, ha4]
    unfold P5
    ring
  · intro a1 a2 a3 a4 a5 p q r s h
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have ha1 : a1 = -p-r-6 := by
      linear_combination -(1/24 : ℂ) * h1 + (1/12 : ℂ) * h2 - (1/12 : ℂ) * h3 +
        (1/24 : ℂ) * h4 - (1/120 : ℂ) * h5
    have ha2 : a2 = q+s+p*r-15 := by
      linear_combination -(7/12 : ℂ) * h1 + (13/12 : ℂ) * h2 - h3 +
        (11/24 : ℂ) * h4 - (1/12 : ℂ) * h5
    have ha3 : a3 = 2-p*s-q*r-20 := by
      linear_combination -(71/24 : ℂ) * h1 + (59/12 : ℂ) * h2 - (49/12 : ℂ) * h3 +
        (41/24 : ℂ) * h4 - (7/24 : ℂ) * h5
    have ha4 : a4 = q*s-p-r-15 := by
      linear_combination -(77/12 : ℂ) * h1 + (107/12 : ℂ) * h2 - (13/2 : ℂ) * h3 +
        (61/24 : ℂ) * h4 - (5/12 : ℂ) * h5
    have ha5 : a5 = q+s-6 := by
      linear_combination -5 * h1 + 5 * h2 - (10/3 : ℂ) * h3 + (5/4 : ℂ) * h4 - (1/5 : ℂ) * h5
    rw [ha1, ha2, ha3, ha4, ha5]
    unfold P6
    ring
