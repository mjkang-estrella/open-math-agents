import OMAStatements.S_arxiv_2309_01170

open OMA.S_arxiv_2309_01170
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01170.main := by
  rintro n ⟨x,y,z⟩ ⟨u,v,w⟩ s _ hh
  change -z + w + 2 * ∑ i, ((-x i) * v i - u i * (-y i)) = 0 at hh
  apply Prod.ext
  · funext i
    change x i + s * (-x i + u i) = (1-s)*x i+s*u i
    ring
  · apply Prod.ext
    · funext i
      change y i + s * (-y i + v i) = (1-s)*y i+s*v i
      ring
    · change z + s^2 * (-z+w+2 * ∑ i, ((-x i)*v i-u i*(-y i))) +
          2 * ∑ i, (x i * (s*(-y i+v i)) - (s*(-x i+u i))*y i) =
          (1-s)*z+s*w
      rw [hh]
      have hs : ∑ i, (x i * (s*(-y i+v i)) - (s*(-x i+u i))*y i) =
          -s * ∑ i, ((-x i)*v i-u i*(-y i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hs]
      linear_combination -s*hh
