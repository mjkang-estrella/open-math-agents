import OMAStatements.S_mo_346395

theorem OMA.solution : type_of% @OMA.S_mo_346395.main := by
  classical
  intro k A _ _ _ _ 𝒜 _ B m p hzero htop habove hassoc hnd hp _ hr
  obtain ⟨t,ht,ht0⟩ := (𝒜 m).ne_bot_iff.mp htop
  have same : ∀ a : A, ∃ c : k, p*a = c • p ∧ t*a = c • t := by
    refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_
    · exact ⟨0,by simp,by simp⟩
    · rintro i ⟨a,ha⟩
      change ∃ c : k, p*a = c • p ∧ t*a = c • t
      by_cases hi : i = 0
      · subst i
        rw [hzero,Submodule.mem_span_singleton] at ha
        obtain ⟨c,rfl⟩ := ha
        exact ⟨c,by simp [mul_smul_comm],by simp [mul_smul_comm]⟩
      · have hm : m < (m+1) • i := by
          rw [nsmul_eq_mul]
          nlinarith [Nat.zero_le m,Nat.one_le_iff_ne_zero.mpr hi]
        have ha0 := SetLike.pow_mem_graded (m+1) ha
        rw [habove _ hm,Submodule.mem_bot] at ha0
        have ht' := SetLike.mul_mem_graded ht ha
        rw [habove _ (by omega),Submodule.mem_bot] at ht'
        obtain ⟨c,hc⟩ := hr a
        have iter (n : ℕ) : p*a^n = c^n • p := by
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,hc,smul_smul,pow_succ]
        have he := iter (m+1)
        rw [ha0,mul_zero] at he
        have hz : c=0 := by
          have hc0 := (smul_eq_zero.mp he.symm).resolve_right hp
          exact pow_eq_zero_iff (by omega : m+1 ≠ 0) |>.mp hc0
        exact ⟨0,hz ▸ hc,by simpa using ht'⟩
    · rintro x y ⟨c,hp₁,ht₁⟩ ⟨d,hp₂,ht₂⟩
      exact ⟨c+d,by rw [mul_add,hp₁,hp₂,add_smul],by rw [mul_add,ht₁,ht₂,add_smul]⟩
  have pair (x a : A) (c : k) (h : x*a = c • x) : B x a = c * B x 1 := by
    calc B x a = B (x*a) 1 := by simpa using (hassoc x a 1).symm
         _ = c * B x 1 := by rw [h]; simp
  have htB : B t 1 ≠ 0 := by
    intro hz
    apply ht0
    apply hnd
    intro a
    obtain ⟨c,_,hc⟩ := same a
    rw [pair t a c hc,hz,mul_zero]
  have he : B t 1 • p - B p 1 • t = 0 := by
    apply hnd
    intro a
    obtain ⟨c,hp',ht'⟩ := same a
    simp [pair p a c hp',pair t a c ht']
    <;> ring
  have mem : B t 1 • p ∈ 𝒜 m := (sub_eq_zero.mp he) ▸ (𝒜 m).smul_mem (B p 1) ht
  simpa [smul_smul,htB] using (𝒜 m).smul_mem (B t 1)⁻¹ mem
