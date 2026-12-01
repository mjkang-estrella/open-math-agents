import OMAStatements.S_mo_175738

namespace OMA.X_mo_175738

theorem double_cases : ∀ a : ZMod 4 × ZMod 2, a + a = 0 ∨ a + a = (2, 0) := by
  decide

end OMA.X_mo_175738

open OMA.X_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  let e : ZMod 4 × ZMod 2 := (1, 0)
  have he : e + e = (2, 0) := by decide
  rw [← he, map_add]
  rcases double_cases (f e) with h | h
  · have hzero : e + e = 0 := f.injective (by simpa only [map_add, map_zero] using h)
    exact ((by decide : (2, 0) ≠ (0 : ZMod 4 × ZMod 2)) (he ▸ hzero)).elim
  · exact h
