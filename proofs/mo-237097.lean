import OMAStatements.S_mo_237097

open OMA.S_mo_237097 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_237097.main := by
  classical
  letI : TopologicalSpace Space := zariski
  intro p q hI
  let b : SpaceCoords := (0,1)
  have bn : b ≠ 0 := by intro h; exact one_ne_zero (congrArg Prod.snd h)
  let B := Projectivization.mk ℂ b bn
  have base (u : SpaceCoords) (hu : u ≠ 0) (h : Projectivization.mk ℂ u hu = B) : u.1=0 := by
    obtain ⟨a,rfl⟩ := (Projectivization.mk_eq_mk_iff' ℂ u b hu bn).mp h
    change a • (0 : PlaneCoords) = 0
    simp
  have bmem : B ∈ intersection p q := by
    intro u hu h
    simp [base u hu h,quad,xPart,yPart]
  constructor
  · rintro P hP ⟨v,hv,hv',hm,hπ⟩
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hπ
    have vals := hP v hv hm
    have hx : v.1 0=0 := by rw [← ha]; simp
    have hy : v.1 1=0 := by rw [← ha]; simp
    have hz : v.1 2≠0 := by rw [← ha]; change (a : ℂ) * 1 ≠ 0; simpa using a.ne_zero
    simp [quad,hx,hy,hz] at vals
    obtain ⟨hp,hq⟩ := vals
    let A (r : Quadric) : HomogeneousPolynomial := C r.xx*X 0 + C r.xy*X 1 + C r.xz*X 2
    let E (r : Quadric) : HomogeneousPolynomial := C r.yy*X 1 + C r.yz*X 2
    let g : HomogeneousPolynomial := (X 3-A p)*(X 3-E q)-E p*A q
    have hA (r : Quadric) : (A r).IsHomogeneous 1 :=
      ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)
    have hE (r : Quadric) : (E r).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
    have hg : g.IsHomogeneous 2 := (((isHomogeneous_X ℂ 3).sub (hA p)).mul
      ((isHomogeneous_X ℂ 3).sub (hE q))).sub ((hE p).mul (hA q))
    have cl (f : HomogeneousPolynomial) (n : ℕ) (h : f.IsHomogeneous n) :
        IsClosed (projectiveZeros f) := isOpen_compl_iff.mp
          (TopologicalSpace.isOpen_generateFrom_of_mem ⟨f,n,h,rfl⟩)
    have cover : intersection p q ⊆ axis ∪ projectiveZeros g := by
      intro T hT
      by_cases ax : T ∈ axis
      · exact Or.inl ax
      right
      intro u hu hU
      have nonzero : u.1 0 ≠ 0 ∨ u.1 1 ≠ 0 := by
        by_contra! h
        apply ax
        have zeros (k : Fin 3) (hk : u.1 k=0) (w : SpaceCoords) (hw : w≠0)
            (hm' : Projectivization.mk ℂ w hw = T) : w.1 k=0 := by
          obtain ⟨s,rfl⟩ := (Projectivization.mk_eq_mk_iff' ℂ w u hw hu).mp (hm'.trans hU.symm)
          change s * u.1 k=0
          rw [hk,mul_zero]
        constructor
        · intro w hw hm'
          simpa [coordinates] using zeros 0 h.1 w hw hm'
        · intro w hw hm'
          simpa [coordinates] using zeros 1 h.2 w hw hm'
      obtain ⟨eq₁,eq₂⟩ := hT u hu hU
      simp only [quad,hp,hq,zero_mul,add_zero] at eq₁ eq₂
      simp [g,A,E,coordinates]
      simp only [xPart,yPart] at eq₁ eq₂
      rcases nonzero with hx | hy
      · apply (mul_eq_zero.mp (show _ * u.1 0 = 0 from by
          linear_combination (u.2 - (q.yy*u.1 1+q.yz*u.1 2))*eq₁ +
            (p.yy*u.1 1+p.yz*u.1 2)*eq₂)).resolve_right hx
      · apply (mul_eq_zero.mp (show _ * u.1 1 = 0 from by
          linear_combination (q.xx*u.1 0+q.xy*u.1 1+q.xz*u.1 2)*eq₁ +
            (u.2 - (p.xx*u.1 0+p.xy*u.1 1+p.xz*u.1 2))*eq₂)).resolve_right hy
    have closedAxis : IsClosed axis := (cl _ _ (isHomogeneous_X ℂ 0)).inter (cl _ _ (isHomogeneous_X ℂ 1))
    apply (isPreirreducible_iff_isClosed_union_isClosed.mp hI.2 axis _ closedAxis (cl g 2 hg) cover).resolve_right
    intro bad
    have impossible := bad bmem b bn rfl
    simpa [g,A,E,coordinates,b] using impossible
  · rintro ⟨f,hf⟩
    obtain ⟨u,hu,hn,h,_⟩ := hf ⟨B,bmem⟩
    exact hn (base u hu h)
