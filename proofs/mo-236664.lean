import OMAStatements.S_mo_236664
import Mathlib

namespace OMA.S_mo_236664

open MvPolynomial

private lemma polynomial_smooth {R σ : Type*} [CommRing R] [Finite σ] :
    (C : R →+* MvPolynomial σ R).Smooth := by
  rw [← MvPolynomial.algebraMap_eq, RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

private lemma complement_height (p : PrimeSpectrum SourceRing) (hp : p ∉ openPart) :
    (2 : ℕ∞) ≤ p.asIdeal.height := by
  have hx : coord false ∈ p.asIdeal := by
    by_contra hx
    exact hp ((show PrimeSpectrum.basicOpen (coord false) ≤ openPart from le_sup_left)
      ((PrimeSpectrum.mem_basicOpen _ _).2 hx))
  have hy : coord true ∈ p.asIdeal := by
    by_contra hy
    exact hp ((show PrimeSpectrum.basicOpen (coord true) ≤ openPart from le_sup_right)
      ((PrimeSpectrum.mem_basicOpen _ _).2 hy))
  let I : Ideal SourceRing := Ideal.span {coord false}
  have hprime : Prime (coord false) := MvPolynomial.X_prime
  have : I.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have hbot : (⊥ : Ideal SourceRing) < I := by
    apply bot_lt_iff_ne_bot.2
    intro e
    have hxI : coord false ∈ I := Ideal.subset_span (Set.mem_singleton _)
    exact hprime.ne_zero (Ideal.mem_bot.1 (e ▸ hxI))
  let atY : SourceRing →+* ℂ :=
    eval₂Hom (RingHom.id ℂ) (fun i => if i = Sum.inl true then 1 else 0)
  have hx0 : coord false ∈ RingHom.ker atY := by
    simp [atY, coord]
  have hyI : coord true ∉ I := by
    intro h
    have hle : I ≤ RingHom.ker atY := (Ideal.span_singleton_le_iff_mem _).2 hx0
    simpa [atY, coord] using hle h
  have hlt : I < p.asIdeal :=
    lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).2 hx) (fun h => hyI (h hy))
  have h1 : (1 : ℕ∞) ≤ I.height := by
    simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime hbot
  calc
    (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ I.height + 1 := add_le_add_left h1 _
    _ ≤ p.asIdeal.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt

-- The chart has two base coordinates and the three coefficients of the other column.
private abbrev ChartPolynomial := MvPolynomial (Bool ⊕ Fin 3) TargetRing

set_option maxHeartbeats 1200000 in
private lemma chart_smooth (column : Bool) : (chart column).Smooth := by
  let t : ChartPolynomial := X (Sum.inl column)
  let L := Localization.Away t
  let A := Localization.Away (coord column)
  let l : ChartPolynomial →+* L := algebraMap ChartPolynomial L
  let s : SourceRing →+* A := algebraMap SourceRing A
  let toChartBase : ChartPolynomial →+* A :=
    eval₂Hom (chart column)
      (Sum.elim (fun j => s (coord j)) (fun row => s (coeff (!column) row)))
  have toChart_unit : IsUnit (toChartBase t) := by
    simpa only [toChartBase, t, eval₂Hom_X', Sum.elim_inl] using
      (IsLocalization.Away.algebraMap_isUnit (S := A) (coord column))
  let toChart : L →+* A := IsLocalization.Away.lift t toChart_unit
  have toChart_base (z : ChartPolynomial) : toChart (l z) = toChartBase z :=
    IsLocalization.Away.lift_eq t toChart_unit z
  have toChart_C (z : TargetRing) : toChart (l (C z)) = chart column z := by
    simp only [toChart_base, toChartBase, eval₂Hom_C]
  have toChart_coord (j : Bool) :
      toChart (l (X (Sum.inl j))) = s (coord j) := by
    simp only [toChart_base, toChartBase, eval₂Hom_X', Sum.elim_inl]
  have toChart_coeff (row : Fin 3) :
      toChart (l (X (Sum.inr row))) = s (coeff (!column) row) := by
    simp only [toChart_base, toChartBase, eval₂Hom_X', Sum.elim_inr]
  let inverseT : L := IsLocalization.Away.invSelf t
  have t_mul_inverse : l t * inverseT = 1 := IsLocalization.Away.mul_invSelf t
  have coord_mul_inverse : s (coord column) * toChart inverseT = 1 := by
    rw [← toChart_coord column]
    change toChart (l t) * toChart inverseT = 1
    rw [← map_mul, t_mul_inverse, map_one]
  let fromChartBase : SourceRing →+* L :=
    eval₂Hom (l.comp (C.comp (C : ℂ →+* TargetRing))) (Sum.elim
      (fun j => l (X (Sum.inl j)))
      (fun (j, row) =>
        if j = column then
          (l (C (X row)) - l (X (Sum.inr row)) * l (X (Sum.inl (!column)))) * inverseT
        else l (X (Sum.inr row))))
  have fromChart_unit : IsUnit (fromChartBase (coord column)) := by
    simpa only [fromChartBase, coord, eval₂Hom_X', Sum.elim_inl] using
      (IsLocalization.Away.algebraMap_isUnit (S := L) t)
  let fromChart : A →+* L := IsLocalization.Away.lift (coord column) fromChart_unit
  have fromChart_base (z : SourceRing) : fromChart (s z) = fromChartBase z :=
    IsLocalization.Away.lift_eq (coord column) fromChart_unit z
  have fromChart_C (z : ℂ) : fromChart (s (C z)) = l (C (C z)) := by
    simp only [fromChart_base, fromChartBase, eval₂Hom_C, RingHom.comp_apply]
  have fromChart_coord (j : Bool) :
      fromChart (s (coord j)) = l (X (Sum.inl j)) := by
    simp only [fromChart_base, fromChartBase, coord, eval₂Hom_X', Sum.elim_inl]
  have fromChart_active (row : Fin 3) :
      fromChart (s (coeff column row)) =
        (l (C (X row)) - l (X (Sum.inr row)) * l (X (Sum.inl (!column)))) * inverseT := by
    simp only [fromChart_base, fromChartBase, coeff, eval₂Hom_X', Sum.elim_inr, if_true]
  have fromChart_other (row : Fin 3) :
      fromChart (s (coeff (!column) row)) = l (X (Sum.inr row)) := by
    cases column <;> simp [fromChart_base, fromChartBase, coeff]
  have chart_X (row : Fin 3) :
      chart column (X row) =
        s (coeff column row) * s (coord column) +
        s (coeff (!column) row) * s (coord (!column)) := by
    change s (pullback (X row)) = _
    cases column <;> simp [pullback, add_comm]

  -- Recovery of the active coefficient is valid because the chosen coordinate is a unit.
  have fromChart_on_target : fromChart.comp (chart column) = l.comp C := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change fromChart (s (pullback (C z))) = l (C (C z))
      rw [show pullback (C z) = C z by simp [pullback], fromChart_C]
    · intro row
      change fromChart (chart column (X row)) = l (C (X row))
      rw [chart_X, map_add, map_mul, map_mul, fromChart_active, fromChart_other,
        fromChart_coord, fromChart_coord]
      have hinv : inverseT * l (X (Sum.inl column)) = 1 := by
        rw [mul_comm]
        exact t_mul_inverse
      rw [mul_assoc _ inverseT, hinv, mul_one, sub_add_cancel]
  have leftInv : fromChart.comp toChart = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply MvPolynomial.ringHom_ext
    · intro z
      change fromChart (toChart (l (C z))) = l (C z)
      rw [toChart_C]
      exact DFunLike.congr_fun fromChart_on_target z
    · intro i
      change fromChart (toChart (l (X i))) = l (X i)
      cases i with
      | inl j => rw [toChart_coord, fromChart_coord]
      | inr row => rw [toChart_coeff, fromChart_other]
  have rightInv : toChart.comp fromChart = RingHom.id A := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (coord column))
    apply MvPolynomial.ringHom_ext
    · intro z
      change toChart (fromChart (s (C z))) = s (C z)
      rw [fromChart_C, toChart_C]
      change s (pullback (C z)) = s (C z)
      rw [show pullback (C z) = C z by simp [pullback]]
    · intro i
      change toChart (fromChart (s (X i))) = s (X i)
      cases i with
      | inl j =>
        change toChart (fromChart (s (coord j))) = s (coord j)
        rw [fromChart_coord, toChart_coord]
      | inr pair =>
        obtain ⟨j, row⟩ := pair
        change toChart (fromChart (s (coeff j row))) = s (coeff j row)
        by_cases h : j = column
        · subst j
          rw [fromChart_active, map_mul, map_sub, map_mul, toChart_C, toChart_coeff,
            toChart_coord, chart_X, add_sub_cancel_right, mul_assoc, coord_mul_inverse, mul_one]
        · have hj : j = !column := by cases j <;> cases column <;> simp_all
          subst j
          rw [fromChart_other, toChart_coeff]
  have toChart_smooth : toChart.Smooth :=
    RingHom.Smooth.of_bijective
      ⟨(show Function.LeftInverse fromChart toChart from DFunLike.congr_fun leftInv).injective,
       (show Function.RightInverse fromChart toChart from DFunLike.congr_fun rightInv).surjective⟩
  have locSmooth : l.Smooth := RingHom.smooth_algebraMap.mpr
    (Algebra.Smooth.of_isLocalization_Away t)
  have hmap : toChart.comp (l.comp (C : TargetRing →+* ChartPolynomial)) = chart column :=
    RingHom.ext toChart_C
  rw [← hmap]
  exact (polynomial_smooth.comp locSmooth).comp toChart_smooth

-- Specialize the two base coordinates to (1, 0) and the first column to the target variables.
private lemma restriction_surjective :
    Function.Surjective (fun p : openPart => PrimeSpectrum.comap pullback p.1) := by
  let sectionMap : SourceRing →+* TargetRing :=
    eval₂Hom C (Sum.elim (fun j => if j then 0 else 1)
      (fun (j, row) => if j then 0 else X row))
  have section_x : sectionMap (coord false) = 1 := by simp [sectionMap, coord]
  have section_eq : sectionMap.comp pullback = RingHom.id TargetRing := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [pullback, sectionMap]
    · intro i
      simp [pullback, sectionMap, coeff, coord]
  intro q
  let p := PrimeSpectrum.comap sectionMap q
  have hp : p ∈ openPart := by
    apply (show PrimeSpectrum.basicOpen (coord false) ≤ openPart from le_sup_left)
    rw [PrimeSpectrum.mem_basicOpen]
    change sectionMap (coord false) ∉ q.asIdeal
    rw [section_x]
    exact q.isPrime.one_notMem
  refine ⟨⟨p, hp⟩, ?_⟩
  change PrimeSpectrum.comap pullback (PrimeSpectrum.comap sectionMap q) = q
  rw [← PrimeSpectrum.comap_comp_apply, section_eq]
  rfl

private lemma not_flat : ¬ pullback.Flat := by
  intro hflat
  let point : SourceRing →+* ℂ :=
    eval₂Hom (RingHom.id ℂ) (fun i =>
      if i = Sum.inr (false, 0) ∨ i = Sum.inr (true, 1) then 1 else 0)
  let project : TargetRing →+* TargetRing :=
    eval₂Hom C (fun i => if i = 2 then X i else 0)
  let origin : TargetRing →+* ℂ := eval₂Hom (RingHom.id ℂ) (fun _ => 0)
  let Q : PrimeSpectrum SourceRing := ⟨RingHom.ker point, RingHom.ker_isPrime point⟩
  let P : PrimeSpectrum TargetRing := ⟨RingHom.ker project, RingHom.ker_isPrime project⟩
  have point_comp : point.comp pullback = origin.comp project := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [pullback, point, origin, project]
    · intro i
      by_cases hi : i = 2 <;> simp [pullback, point, coord, origin, project, hi]
  have hP : P ≤ PrimeSpectrum.comap pullback Q := by
    change P.asIdeal ≤ (PrimeSpectrum.comap pullback Q).asIdeal
    intro z hz
    change project z = 0 at hz
    change point (pullback z) = 0
    exact (DFunLike.congr_fun point_comp z).trans (by simp [hz])
  obtain ⟨Q₀, hQ₀, hcontract⟩ := hflat.generalizingMap_comap
    ((PrimeSpectrum.le_iff_specializes _ _).1 hP)
  have hQle : Q₀ ≤ Q := (PrimeSpectrum.le_iff_specializes _ _).2 hQ₀

  have hu : pullback (X 0) ∈ Q₀.asIdeal := by
    change X 0 ∈ (PrimeSpectrum.comap pullback Q₀).asIdeal
    rw [hcontract]
    change project (X 0) = 0
    simp [project]
  have hv : pullback (X 1) ∈ Q₀.asIdeal := by
    change X 1 ∈ (PrimeSpectrum.comap pullback Q₀).asIdeal
    rw [hcontract]
    change project (X 1) = 0
    simp [project]
  let delta := coeff false 0 * coeff true 1 - coeff true 0 * coeff false 1
  have hdeltaQ : delta ∉ Q.asIdeal := by
    change point delta ≠ 0
    norm_num [delta, point, coeff]
  have hdeltaQ₀ : delta ∉ Q₀.asIdeal := fun h => hdeltaQ (hQle h)
  have identity :
      delta * pullback (X 2) =
        (coeff false 2 * coeff true 1 - coeff true 2 * coeff false 1) * pullback (X 0) +
        (coeff true 2 * coeff false 0 - coeff false 2 * coeff true 0) * pullback (X 1) := by
    simp only [delta, pullback, eval₂Hom_X']
    ring
  have hw : pullback (X 2) ∈ Q₀.asIdeal := by
    have hmul : delta * pullback (X 2) ∈ Q₀.asIdeal := by
      rw [identity]
      exact Q₀.asIdeal.add_mem (Q₀.asIdeal.mul_mem_left _ hu) (Q₀.asIdeal.mul_mem_left _ hv)
    exact (Q₀.isPrime.mem_or_mem hmul).resolve_left hdeltaQ₀
  change X 2 ∈ (PrimeSpectrum.comap pullback Q₀).asIdeal at hw
  rw [hcontract] at hw
  change project (X 2) = 0 at hw
  simp [project] at hw

theorem main_proof :
    (C : ℂ →+* SourceRing).Smooth ∧
    (C : ℂ →+* TargetRing).Smooth ∧
    ConnectedSpace (PrimeSpectrum SourceRing) ∧
    ConnectedSpace (PrimeSpectrum TargetRing) ∧
    UniqueFactorizationMonoid TargetRing ∧
    (∀ p : Ideal TargetRing, p.IsPrime → p.height = 1 → p.IsPrincipal) ∧
    (∀ p : PrimeSpectrum SourceRing, p ∉ openPart → (2 : ℕ∞) ≤ p.asIdeal.height) ∧
    (chart false).Smooth ∧ (chart true).Smooth ∧
    Function.Surjective (fun p : openPart => PrimeSpectrum.comap pullback p.1) ∧
    ¬ pullback.Flat := by
  refine ⟨polynomial_smooth, polynomial_smooth, inferInstance, inferInstance, inferInstance,
    ?_, complement_height, chart_smooth false, chart_smooth true, restriction_surjective,
    not_flat⟩
  intro p hp height
  exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one height

end OMA.S_mo_236664

theorem OMA.solution : type_of% @OMA.S_mo_236664.main := OMA.S_mo_236664.main_proof
