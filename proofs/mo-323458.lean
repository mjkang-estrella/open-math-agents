import OMAStatements.S_mo_323458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323458.main := by
  open Set in
  intro G H _ _ _ _ q Z _ hker _ hq hqopen hCopen hL hInv hHL g
  let C : Subgroup G := {
    carrier := connectedComponent 1
    one_mem' := mem_connectedComponent
    mul_mem' := by
      intro x y hx hy
      have hy' := (hL x).mapsTo_connectedComponent (1 : G) hy
      simpa [connectedComponent_eq hx] using hy'
    inv_mem' := by
      intro x hx
      simpa using hInv.mapsTo_connectedComponent (1 : G) hx
  }
  let S := C.map q
  have hSopen : IsOpen (S : Set H) := hqopen _ hCopen
  have hSclosed : IsClosed (S : Set H) := by
    rw [← isOpen_compl_iff]
    have he : (S : Set H)ᶜ = ⋃ h : ↥((S : Set H)ᶜ), (fun x : H => h.val⁻¹ * x) ⁻¹' (S : Set H) := by
      ext x
      simp only [mem_iUnion,mem_preimage,SetLike.mem_coe,mem_compl_iff]
      constructor
      · intro hx
        exact ⟨⟨x,hx⟩,by simp⟩
      · rintro ⟨h,hh⟩ hx
        have hm : x * (h.val⁻¹ * x)⁻¹ ∈ S := S.mul_mem hx (S.inv_mem hh)
        have he : x * (h.val⁻¹ * x)⁻¹ = h.val := by group
        exact h.property (he ▸ hm)
    rw [he]
    exact isOpen_iUnion fun h => hSopen.preimage (hHL _)
  have hS : connectedComponent (1 : H) = (S : Set H) := by
    apply Subset.antisymm
    · rcases disjoint_or_subset_of_isClopen isPreconnected_connectedComponent ⟨hSclosed,hSopen⟩ with hd|hs
      · exact (Set.disjoint_left.1 hd mem_connectedComponent S.one_mem).elim
      · exact hs
    · simpa [S,C] using hq.image_connectedComponent_subset (1 : G)
  rw [hS]
  constructor
  · rintro ⟨c,hc,hqc⟩
    refine ⟨c,hc,c⁻¹*g,?_,by group⟩
    rw [← hker, MonoidHom.mem_ker, map_mul,map_inv,hqc,inv_mul_cancel]
  · rintro ⟨c,hc,z,hz,rfl⟩
    rw [← hker,MonoidHom.mem_ker] at hz
    exact ⟨c,hc,by rw [map_mul,hz,mul_one]⟩
