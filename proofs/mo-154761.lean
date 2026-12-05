import OMAStatements.S_mo_154761

open OMA.S_mo_154761 Matrix Polynomial

namespace OMA.X_mo_154761

def T : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0,1;1,1]

def A : GL (Fin 2) (ZMod 2) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero T (by decide)

end OMA.X_mo_154761

open OMA.X_mo_154761

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154761.main) := by
  classical
  intro h
  let G := Subgroup.zpowers A
  have hA3 : A^3 = 1 := by
    apply Units.ext
    change T^3 = 1
    decide
  have hA1 : A ≠ 1 := by
    intro e
    have H : T = 1 := congrArg Units.val e
    exact (by decide : T ≠ 1) H
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Nat.card G = 3 := by
    dsimp [G]
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime hA3 hA1
  have hG : ¬ ringChar (ZMod 2) ∣ Nat.card G := by
    rw [hcard,ZMod.ringChar_zmod_n]
    decide
  have hinv : IsIrreducible G := by
    refine ⟨by decide,?_⟩
    intro W hW
    by_cases hw : W = ⊥
    · exact Or.inl hw
    right
    obtain ⟨v,hv,hvn⟩ := W.ne_bot_iff.mp hw
    let e₀ : Fin 2 → ZMod 2 := ![1,0]
    let e₁ : Fin 2 → ZMod 2 := ![0,1]
    let e₂ : Fin 2 → ZMod 2 := ![1,1]
    have perm (w : Fin 2 → ZMod 2) (hw : w ∈ W) : T *ᵥ w ∈ W :=
      hW A (Subgroup.mem_zpowers A) w hw
    have h01 : T *ᵥ e₀ = e₁ := by decide
    have h12 : T *ᵥ e₁ = e₂ := by decide
    have h20 : T *ᵥ e₂ = e₀ := by decide
    have hbin : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hv' : v = e₀ ∨ v = e₁ ∨ v = e₂ := by
      rcases hbin (v 0) with h0|h0 <;> rcases hbin (v 1) with h1|h1
      · exfalso
        apply hvn
        funext i
        fin_cases i <;> assumption
      · right; left
        funext i
        fin_cases i <;> assumption
      · left
        funext i
        fin_cases i <;> assumption
      · right; right
        funext i
        fin_cases i <;> assumption
    have h₀ : e₀ ∈ W := by
      rcases hv' with rfl|rfl|rfl
      · exact hv
      · have h₁ := perm e₁ hv
        rw [h12] at h₁
        have h₂ := perm e₂ h₁
        rwa [h20] at h₂
      · have h₂ := perm e₂ hv
        rwa [h20] at h₂
    have h₁ : e₁ ∈ W := by simpa only [h01] using perm e₀ h₀
    apply top_unique
    intro w _
    have he : w = w 0 • e₀+w 1 • e₁ := by
      funext i
      fin_cases i <;> simp [e₀,e₁]
    rw [he]
    exact W.add_mem (W.smul_mem _ h₀) (W.smul_mem _ h₁)
  let K := AlgebraicClosure (ZMod 2)
  let f := algebraMap (ZMod 2) K
  have hP : (X^2-X-1 : K[X]).degree ≠ 0 := by
    have e : (X^2-X-1 : K[X]).natDegree = 2  := by compute_degree <;> exact one_ne_zero
    exact (natDegree_pos_iff_degree_pos.mp (by omega : 0 < (X^2-X-1 : K[X]).natDegree)).ne'
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root (X^2-X-1 : K[X]) hP
  change (X^2-X-1 : K[X]).eval r = 0 at hr
  simp only [eval_sub,eval_pow,eval_X,eval_one] at hr
  let w : Fin 2 → K := ![1,r]
  let W := Submodule.span K {w}
  have hw : w ∈ W := Submodule.mem_span_singleton_self w
  have hTw : T.map f *ᵥ w = r • w := by
    funext i
    fin_cases i <;> simp [w,T,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail] <;> linear_combination -hr
  have hW (v : Fin 2 → K) (hv : v ∈ W) : T.map f *ᵥ v ∈ W := by
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [mulVec_smul,hTw]
    exact W.smul_mem _ (W.smul_mem _ hw)
  have hg (g : GL (Fin 2) (ZMod 2)) (hg : g ∈ G) (v : Fin 2 → K) (hv : v ∈ W) :
      (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).map f *ᵥ v ∈ W := by
    obtain ⟨j,rfl⟩ := (mem_powers_iff_mem_zpowers.mpr hg)
    clear hg
    induction j generalizing v with
    | zero => simpa using hv
    | succ j ih =>
      change ((↑(A^(j+1)) : Matrix (Fin 2) (Fin 2) (ZMod 2)).map f) *ᵥ v ∈ W
      rw [pow_succ,Units.val_mul,Matrix.map_mul,← mulVec_mulVec]
      exact ih _ (hW v hv)
  rcases (h (ZMod 2) 2 G hG hinv).2 K W hg with he|he
  · have hz : w = 0 := by simpa only [Submodule.mem_bot] using (he ▸ hw : w ∈ (⊥ : Submodule K (Fin 2 → K)))
    exact one_ne_zero (congrFun hz 0)
  · have hh : (![0,1] : Fin 2 → K) ∈ W := he.symm ▸ Submodule.mem_top
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hh
    have e : s = 0 := by simpa [w] using congrFun hs 0
    rw [e,zero_smul] at hs
    exact zero_ne_one (congrFun hs 1)
