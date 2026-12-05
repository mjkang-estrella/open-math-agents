import OMAStatements.S_mo_9996

namespace OMA.X_mo_9996

def encode {S : Type} [DecidableEq S] (x : S) : S → ZMod 3 :=
  fun y => if y = x then 1 else 0

theorem encode_injective {S : Type} [DecidableEq S] : Function.Injective (@encode S _) := by
  intro x y h
  by_contra! he
  have ha := congrFun h x
  norm_num [encode, he] at ha

theorem mem_pair {S : Type} [DecidableEq S] {u v x y : S}
    (h : encode x + encode y = encode u + encode v) : u = x ∨ u = y := by
  by_contra! he
  have ha := congrFun h u
  by_cases hv : u = v
  · subst v
    norm_num [encode, he.1, he.2] at ha
    exact (by decide : (0 : ZMod 3) ≠ 2) ha
  · norm_num [encode, he.1, he.2, hv] at ha

end OMA.X_mo_9996

open OMA.X_mo_9996

theorem OMA.solution : type_of% @OMA.S_mo_9996.main := by
  intro S _ _ hs f
  constructor
  · rintro ⟨G, gG, _, g, h, hh⟩ x y
    rw [hh x y, hh y x, add_comm]
  · intro hf
    classical
    let G := S → ZMod 3
    let h (v : G) : S := if he : ∃ xy : S × S, encode xy.1 + encode xy.2 = v then
      f he.choose.1 he.choose.2 else Classical.choice hs
    refine ⟨G, inferInstance, inferInstance, encode, h, ?_⟩
    intro x y
    have he : ∃ xy : S × S, encode xy.1 + encode xy.2 = encode x + encode y :=
      ⟨(x,y), rfl⟩
    unfold h
    rw [dif_pos he]
    generalize hxy : he.choose = uv
    have hc := he.choose_spec
    rw [hxy] at hc
    obtain ⟨u, v⟩ := uv
    change encode u + encode v = encode x + encode y at hc
    rcases mem_pair hc.symm with hux | huy
    · subst u
      rw [add_right_inj] at hc
      rw [encode_injective hc]
    · subst u
      rw [add_comm (encode x) (encode y), add_right_inj] at hc
      rw [encode_injective hc, hf]
