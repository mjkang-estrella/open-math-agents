import OMAStatements.S_oeis_a005846
open OMA.S_oeis_a005846

theorem OMA.solution : type_of% @OMA.S_oeis_a005846.main := by
  intro conjecture A
  let H := (Finset.range (A+1)).image (fun n : ℕ => n^2+n)
  have ha : Admissible H := by
    intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    let f (x : ZMod p) := -(x^2+x)
    have hn : ¬ Function.Injective f := by
      intro hin
      have he : f 0 = f (-1) := by simp [f]
      have hz := hin he
      have : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hz.symm
      exact one_ne_zero this
    obtain ⟨r,hr⟩ : ∃ r, ∀ x, f x ≠ r := by
      simpa [Function.Surjective] using (mt Finite.injective_iff_surjective.mpr hn)
    refine ⟨r.val,?_⟩
    intro h hh hd
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hh
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    exact hr (m:ZMod p) (by dsimp [f]; linear_combination -hz)
  obtain ⟨B,hB⟩ := (conjecture H ha).nonempty
  refine ⟨B,fun n hn => ?_⟩
  simpa [add_comm B] using hB (n^2+n) (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),rfl⟩)

