import OMAStatements.S_mo_355528

namespace OMA.X_mo_355528

open OMA.S_mo_355528

private theorem mapCocycle {u : Cochain H} (hu : Cocycle u) (k : H →+ ℤ) :
    Cocycle (fun p => k (u p)) := by
  apply (groupCohomology.mem_cocycles₂_iff _).mpr
  intro x y z
  have hh := (groupCohomology.mem_cocycles₂_iff _).mp hu x y z
  change u (x*y,z) + u (x,y) = u (y,z) + u (x,y*z) at hh
  change k (u (x*y,z)) + k (u (x,y)) = k (u (y,z)) + k (u (x,y*z))
  simpa using congrArg k hh

private theorem span {a : Cochain ℤ} {u : Cochain H} (hb : BasisClasses a) (hu : Universal u)
    {f g : H →+ ℤ} {s t : T → ℤ}
    (hs : ∀ x y, f (u (x,y)) = eu (x,y) + s x + s y - s (x*y))
    (ht : ∀ x y, g (u (x,y)) = a (x,y) + t x + t y - t (x*y))
    (k : H →+ ℤ) : ∃ h : H →+ ℤ, h.comp (f.prod g) = k := by
  obtain ⟨b,⟨r,hr⟩,_⟩ := hb.2.2 _ (mapCocycle hu.1 k)
  let h := b.1 • AddMonoidHom.fst ℤ ℤ + b.2 • AddMonoidHom.snd ℤ ℤ
  refine ⟨h, ?_⟩
  apply (hu.2 ℤ _ (mapCocycle hu.1 k)).unique
  · refine ⟨fun x => b.1*s x + b.2*t x - r x, ?_⟩
    intro x y
    change b.1 * f (u (x,y)) + b.2 * g (u (x,y)) = _
    dsimp only
    dsimp only at hr
    rw [hs, ht, hr x y]
    ring
  · exact ⟨fun _ => 0, by simp⟩

end OMA.X_mo_355528

open OMA.S_mo_355528 OMA.X_mo_355528 in
theorem OMA.solution : type_of% @OMA.S_mo_355528.main := by
  intro a u hb hu
  obtain ⟨f,⟨s,hs⟩,_⟩ := hu.2 ℤ eu hb.1
  obtain ⟨g,⟨t,ht⟩,_⟩ := hu.2 ℤ a hb.2.1
  dsimp only at hs ht
  obtain ⟨k,hk⟩ := span hb hu hs ht (AddMonoidHom.fst ℤ ℤ)
  obtain ⟨j,hj⟩ := span hb hu hs ht (AddMonoidHom.snd ℤ ℤ)
  let l := f.prod g
  let r := k.prod j
  have leftInv : Function.LeftInverse r l := by
    intro z
    exact Prod.ext (DFunLike.congr_fun hk z) (DFunLike.congr_fun hj z)
  have ir : Function.Injective r :=
    IsNoetherian.injective_of_surjective_endomorphism r.toIntLinearMap leftInv.surjective
  have rightInv : Function.RightInverse r l := fun z => ir (leftInv (r z))
  let e : H ≃+ H := AddEquiv.ofBijective l ⟨leftInv.injective,rightInv.surjective⟩
  refine ⟨e, fun x => (s x,t x), ?_⟩
  intro z z' x y
  simp only [map_add]
  apply Prod.ext
  · change f z + f z' + f (u (x,y)) + s (x*y) = (f z + s x) + (f z' + s y) + eu (x,y)
    rw [hs x y]; abel
  · change g z + g z' + g (u (x,y)) + t (x*y) = (g z + t x) + (g z' + t y) + a (x,y)
    rw [ht x y]; abel

