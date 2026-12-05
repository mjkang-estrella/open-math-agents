import OMAStatements.S_mo_501696

theorem OMA.solution : type_of% @OMA.S_mo_501696.main := by
  classical
  intro h
  let p : Submodule ℚ (ℕ → ℚ) := LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ → ℚ))
  have hnot : (fun _ : ℕ => (1 : ℚ)) ∉ p := by
    rintro ⟨f, hf⟩
    let k := f.support.sup id + 1
    have hkm : k ∉ f.support := by
      intro hk
      have hle : k ≤ f.support.sup id := Finset.le_sup (f := id) hk
      omega
    have he : f k = 1 := congrFun hf k
    simpa [Finsupp.notMem_support_iff.mp hkm] using he
  obtain ⟨φ, hone, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  obtain ⟨s, α, hs⟩ := h ℚ φ
  let g : ℕ →₀ ℚ := Finsupp.onFinset s (fun k => if k ∈ s then 1 else 0) (by simp)
  have hg : (g : ℕ → ℚ) ∈ p := ⟨g, rfl⟩
  have hz : φ (g : ℕ → ℚ) = 0 := hker hg
  apply hone
  rw [hs _, ← hz, hs _]
  exact Finset.sum_congr rfl (fun k hk => by simp [g, hk])
