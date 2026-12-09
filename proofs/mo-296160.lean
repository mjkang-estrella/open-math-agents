import OMAStatements.S_mo_296160

open Polynomial QuaternionAlgebra
open scoped Quaternion Matrix

namespace OMA.S_mo_296160

noncomputable section

private abbrev Quat (R : Type*) [CommRing R] (x : R) := ℍ[R, 1, 1, x]

private def scalar {R : Type*} [CommRing R] {x : R} : R →+* Quat R x := algebraMap R _

private def quatMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    Quat R x →+* Quat S (f x) where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp

private theorem scalar_inj {R : Type*} [CommRing R] {x : R} :
    Function.Injective (scalar (x := x)) :=
  QuaternionAlgebra.algebraMap_injective

private theorem scalar_comm {R : Type*} [CommRing R] {x : R} (r : R) (q : Quat R x) :
    Commute (scalar r) q := Algebra.commutes r q

private def normQ {R : Type*} [CommRing R] {x : R} : Quat R x →* R where
  toFun a := (a * star a).re
  map_one' := by simp
  map_mul' a b := by
    have he (q : Quat R x) : q * star q = scalar ((q * star q).re) := mul_star_eq_coe q
    apply scalar_inj (x := x)
    rw [← he, map_mul, ← he, ← he, star_mul]
    calc
      a * b * (star b * star a) = a * (b * star b) * star a := by simp only [mul_assoc]
      _ = (a * star a) * (b * star b) := by
        rw [he b]
        simp only [mul_assoc, ← (scalar_comm ((b * star b).re) (star a)).eq]

private theorem norm_formula {R : Type*} [CommRing R] [CharP R 2] {x : R} (q : Quat R x) :
    normQ q = q.re^2 + q.re*q.imI + q.imI^2 +
      x * (q.imJ^2 + q.imJ*q.imK + q.imK^2) := by
  have h (a : R) : -a = a := by
    apply neg_eq_of_add_eq_zero_left
    rw [← two_mul, show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_mul]
  simp [normQ, h]
  grobner

private theorem norm_mul_star {R : Type*} [CommRing R] {x : R} (q : Quat R x) :
    q * star q = scalar (normQ q) := mul_star_eq_coe _

private theorem quatMap_star {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (q : Quat R x) : quatMap f x (star q) = star (quatMap f x q) := by
  ext <;> simp [quatMap]

private theorem norm_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (q : Quat R x) : normQ (quatMap f x q) = f (normQ q) := by
  change (quatMap f x q * star (quatMap f x q)).re = f (q * star q).re
  rw [← quatMap_star, ← map_mul]
  rfl

private def gamma {R : Type*} [CommRing R] (x : R) (i : Fin 3) : Quat R x :=
  ⟨1, 0, if i = 1 then 0 else 1, if i = 0 then 0 else 1⟩

private theorem gamma_norm {R : Type*} [CommRing R] [CharP R 2] (x : R) (i : Fin 3) :
    normQ (gamma x i) = x + 1 := by
  have ht : (2 : R) = 0 := CharP.cast_eq_zero R 2
  fin_cases i <;> simp [gamma, norm_formula, add_comm] <;> grobner

private theorem gamma_star {R : Type*} [CommRing R] [CharP R 2] (x : R) (i : Fin 3) :
    star (gamma x i) = gamma x i := by
  have h (a : R) : -a = a := by
    apply neg_eq_of_add_eq_zero_left
    rw [← two_mul, show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_mul]
  ext <;> simp [gamma, h]

private def word {R : Type*} [CommRing R] (x : R) (w : List (Fin 3)) : Quat R x :=
  (w.map (gamma x)).prod

private theorem word_mul {R : Type*} [CommRing R] (x : R) (u v : List (Fin 3)) :
    word x (u ++ v) = word x u * word x v := by simp [word]

private theorem gamma_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (i : Fin 3) : quatMap f x (gamma x i) = gamma (f x) i := by
  fin_cases i <;> ext <;> simp [quatMap, gamma]

private theorem word_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (w : List (Fin 3)) : quatMap f x (word x w) = word (f x) w := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    simpa only [word, List.map_cons, List.prod_cons, map_mul, gamma_map] using
      congrArg (gamma (f x) i * ·) ih

private theorem word_norm {R : Type*} [CommRing R] [CharP R 2]
    (x : R) (w : List (Fin 3)) : normQ (word x w) = (x + 1)^w.length := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    simpa only [word, List.map_cons, List.prod_cons, map_mul, gamma_norm, List.length_cons, pow_succ'] using
      congrArg ((x + 1) * ·) ih

private def matQ {R : Type*} [CommRing R] (x t : R) :
    Quat R x → Matrix (Fin 2) (Fin 2) R :=
  fun q => !![q.re + q.imI*t, x * (q.imJ + q.imK*t);
    q.imJ + q.imK*(1+t), q.re + q.imI*(1+t)]

private def splitQ {R : Type*} [CommRing R] [CharP R 2] (x t : R)
    (ht : t^2 = 1+t) : Quat R x →+* Matrix (Fin 2) (Fin 2) R where
  toFun := matQ x t
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matQ]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matQ]
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matQ] <;> ring
  map_mul' a b := by
    have hneg (c : R) : -c = c := by
      apply neg_eq_of_add_eq_zero_left
      rw [← two_mul, show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_mul]
    have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matQ, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] <;>
      grobner

private theorem split_det {R : Type*} [CommRing R] [CharP R 2] (x t : R)
    (ht : t^2 = 1+t) (a : Quat R x) :
    (splitQ x t ht a).det = normQ a := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  simp [splitQ, matQ, Matrix.det_fin_two, norm_formula]
  grobner

private theorem split_trace {R : Type*} [CommRing R] [CharP R 2] (x t : R)
    (ht : t^2 = 1+t) (a : Quat R x) :
    (splitQ x t ht a).trace = a.imI := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  simp [splitQ, matQ, Matrix.trace, Fin.sum_univ_two]
  grobner

private theorem split_bij {R : Type*} [CommRing R] [CharP R 2] {x t : R}
    (ht : t^2 = 1+t) (hx : IsUnit x) : Function.Bijective (splitQ x t ht) := by
  obtain ⟨xu, rfl⟩ := hx
  let inv (m : Matrix (Fin 2) (Fin 2) R) : Quat R (xu : R) :=
    let a := m 0 0
    let b := (↑xu⁻¹ : R) * m 0 1
    let c := m 1 0
    let d := m 1 1
    ⟨a + (a+d)*t, a+d, b+(b+c)*t, b+c⟩
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hunit : (↑xu⁻¹ : R) * (xu : R) = 1 := Units.inv_mul _
  refine ⟨Function.LeftInverse.injective (g := inv) ?_, Function.RightInverse.surjective (g := inv) ?_⟩
  · intro q
    ext <;> simp [inv, splitQ, matQ] <;> grobner
  · intro q
    ext i j
    fin_cases i <;> fin_cases j <;> simp [inv, splitQ, matQ] <;> grobner

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
private abbrev MUnits (R : Type*) [CommRing R] := (Mat R)ˣ

private def matMap {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) :
    Mat R →+* Mat K := f.mapMatrix

private def glMap {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) :
    MUnits R →* MUnits K := Units.map (matMap f).toMonoidHom

private theorem matMap_smul {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (a : R) (m : Mat R) : matMap f (a • m) = f a • matMap f m := by
  ext i j
  exact map_mul f a (m i j)

private def U {K : Type*} [CommRing K] (a : K) : Mat K := !![1,a;0,1]
private def L {K : Type*} [CommRing K] (a : K) : Mat K := !![1,0;a,1]
private def S {K : Type*} [CommRing K] : Mat K := !![0,1;1,0]
private def E12 {K : Type*} [CommRing K] (a : K) : Mat K := !![0,a;0,0]
private def E21 {K : Type*} [CommRing K] (a : K) : Mat K := !![0,0;a,0]

private theorem det_expansion {R : Type*} [CommRing R] (p : R) (a : Mat R) :
    (1 + p • a).det = 1 + p * a.trace + p^2 * a.det := by
  simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  ring

private theorem conj_expansion {R : Type*} [CommRing R] (p : R) (a : Mat R) (g : MUnits R) :
    (g : Mat R) * (1+p • a) * (↑g⁻¹ : Mat R) =
      1+p • ((g : Mat R) * a * (↑g⁻¹ : Mat R)) := by
  rw [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc]

private theorem step_expansion {R : Type*} [CommRing R] (p : R) (k : ℕ) (hk : k ≠ 0)
    (a b : Mat R) :
    (1 + p^k • a) * (1+p^k • b) =
    1 + p^k • (a+b+p • (p^(k-1) • (a*b))) := by
  simp only [mul_add, add_mul, mul_one, one_mul, smul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  have hh : p^k*p^k = p^k * (p * p^(k-1)) := by
    rw [← pow_succ', show k-1+1 = k by omega]
  simp [hh, add_assoc, add_left_comm, add_comm]

private theorem comm_expansion {R : Type*} [CommRing R] (p : R) (k : ℕ)
    (a b : Mat R) (g q : MUnits R) (hg : (g : Mat R) = 1+p • a)
    (hq : (q : Mat R) = 1+p^k • b) :
    (↑(g*q*g⁻¹*q⁻¹) : Mat R) =
      1+p^(k+1) • ((a*b-b*a)*(↑g⁻¹ : Mat R)*(↑q⁻¹ : Mat R)) := by
  have he : (g : Mat R)*(q : Mat R) - (q : Mat R)*(g : Mat R) =
      p^(k+1) • (a*b-b*a) := by
    rw [hg, hq, pow_succ]
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul, mul_comm p (p ^ k)]
    abel
  have he' := congrArg (fun m : Mat R => m*(↑g⁻¹ : Mat R)*(↑q⁻¹ : Mat R)) he
  simp only [sub_mul, smul_mul_assoc] at he'
  have hh : (q : Mat R) * (g : Mat R) * (↑g⁻¹ : Mat R) * (↑q⁻¹ : Mat R) = 1 := by
    rw [mul_assoc (q : Mat R), Units.mul_inv, mul_one, Units.mul_inv]
  have h1 : (↑(g*q*g⁻¹*q⁻¹) : Mat R) - 1 =
      p^(k+1) • ((a*b-b*a)*(↑g⁻¹ : Mat R)*(↑q⁻¹ : Mat R)) := by
    simpa only [Units.val_mul, hh, sub_mul] using he'
  rw [sub_eq_iff_eq_add] at h1
  rwa [add_comm] at h1

private def layer {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (p : R) (G : Subgroup (MUnits R)) (k : ℕ) : Set (Mat K) :=
  {a | ∃ (b : Mat R) (g : MUnits R), g ∈ G ∧ Matrix.GeneralLinearGroup.det g = 1 ∧
      (g : Mat R) = 1 + p^k • b ∧ matMap f b = a}

private theorem layer_zero {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (p : R) (G : Subgroup (MUnits R)) (k : ℕ) :
    (0 : Mat K) ∈ layer f p G k :=
  ⟨0, 1, G.one_mem, map_one _, by simp, map_zero _⟩

private theorem layer_add {R K : Type*} [CommRing R] [CommRing K]
    {f : R →+* K} {p : R} {G : Subgroup (MUnits R)} {k : ℕ}
    (hp : f p = 0) (hk : k ≠ 0) {a b : Mat K}
    (ha : a ∈ layer f p G k) (hb : b ∈ layer f p G k) :
    a + b ∈ layer f p G k := by
  obtain ⟨a', g, hg, hdg, heg, hfa⟩ := ha
  obtain ⟨b', q, hq, hdq, heq, hfb⟩ := hb
  refine ⟨a'+b'+p • (p^(k-1) • (a'*b')), g*q, G.mul_mem hg hq, ?_, ?_, ?_⟩
  · simp [hdg, hdq]
  · simpa only [Units.val_mul, heg, heq] using step_expansion p k hk a' b'
  · simp [matMap_smul, hp, hfa, hfb]

private theorem layer_conj {R K : Type*} [CommRing R] [CommRing K]
    {f : R →+* K} {p : R} {G : Subgroup (MUnits R)} {k : ℕ}
    {a : Mat K} (ha : a ∈ layer f p G k) {t : MUnits R} (ht : t ∈ G) :
    (matMap f (t : Mat R)) * a * (matMap f (↑t⁻¹ : Mat R)) ∈ layer f p G k := by
  obtain ⟨a', g, hg, hdg, heg, hfa⟩ := ha
  refine ⟨(t : Mat R)*a'*(↑t⁻¹ : Mat R), t*g*t⁻¹,
    G.mul_mem (G.mul_mem ht hg) (G.inv_mem ht), ?_, ?_, ?_⟩
  · simp [hdg]
  · simpa only [Units.val_mul, heg] using conj_expansion (p^k) a' t
  · simp [hfa]

private theorem map_gl_near_one {R K : Type*} [CommRing R] [CommRing K] {f : R →+* K}
    {p : R} (hp : f p = 0) {k : ℕ} (hk : k ≠ 0) {g : MUnits R} {a : Mat R}
    (hg : (g : Mat R) = 1 + p^k • a) : glMap f g = 1 := by
  apply Units.ext
  change matMap f (g : Mat R) = 1
  simp [hg, matMap_smul, hp, hk]

private theorem layer_comm {R K : Type*} [CommRing R] [CommRing K]
    {f : R →+* K} {p : R} {G : Subgroup (MUnits R)} {k : ℕ}
    (hp : f p = 0) (hk : k ≠ 0) {a : Mat K} (ha : a ∈ layer f p G k)
    {b : Mat R} {g : MUnits R} (hg : g ∈ G) (heg : (g : Mat R) = 1+p • b) :
    matMap f b*a - a*matMap f b ∈ layer f p G (k+1) := by
  obtain ⟨a', q, hq, hdq, heq, hfa⟩ := ha
  have hg1 := map_gl_near_one hp (by decide : (1 : ℕ) ≠ 0) (by simpa using heg)
  have hq1 := map_gl_near_one hp hk heq
  have hev (v : MUnits R) (hv : glMap f v = 1) : matMap f (↑v⁻¹ : Mat R) = 1 := by
    change ((glMap f v⁻¹ : MUnits K) : Mat K) = 1
    simp [hv]
  refine ⟨(b*a'-a'*b)*(↑g⁻¹ : Mat R)*(↑q⁻¹ : Mat R), g*q*g⁻¹*q⁻¹,
    G.mul_mem (G.mul_mem (G.mul_mem hg hq) (G.inv_mem hg)) (G.inv_mem hq),
    by simp [hdq], comm_expansion p k b a' g q heg heq, ?_⟩
  simp only [map_mul, map_sub, hfa, hev g hg1, hev q hq1, mul_one]

private def matUnit {K : Type*} [Field K] (a : Mat K) (ha : a.det = 1) : MUnits K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero a (by simp [ha])

private theorem U_inv {K : Type*} [CommRing K] [CharP K 2] (t : K) : U t * U t = 1 := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] <;> grobner

private theorem S_inv {K : Type*} [CommRing K] : (S : Mat K) * S = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

private theorem upper_conj_add {K : Type*} [CommRing K] [CharP K 2] (t : K) (a : Mat K) :
    U t * a * U t + a =
      !![t*a 1 0, t*a.trace + t^2*a 1 0; 0, t*a 1 0] := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.trace, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] <;> grobner

private theorem swap_conj {K : Type*} [CommRing K] (a : Mat K) :
    (S : Mat K) * a * S = !![a 1 1,a 1 0;a 0 1,a 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]

private def diagonalUnit {K : Type*} [Field K] (t : K) (ht : t ≠ 0) : MUnits K :=
  { val := !![t,0;0,t⁻¹]
    inv := !![t⁻¹,0;0,t]
    val_inv := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ht, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
    inv_val := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ht, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] }

private theorem diag_conj {K : Type*} [Field K] (t : K) (ht : t ≠ 0) (a b : K) :
    (diagonalUnit t ht : Mat K) * !![a,b;0,a] *
      (↑(diagonalUnit t ht)⁻¹ : Mat K) = !![a,t^2*b;0,a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalUnit, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, pow_two, mul_assoc, mul_left_comm, mul_comm, ht]
  rw [mul_left_comm t a, mul_inv_cancel₀ ht, mul_one]

private theorem tangent_full {K : Type*} [Field K] [CharP K 2] [Finite K]
    (T : Set (Mat K)) (hzero : (0 : Mat K) ∈ T)
    (hadd : ∀ ⦃a b : Mat K⦄, a ∈ T → b ∈ T → a+b ∈ T)
    (hconj : ∀ (g : MUnits K), (g : Mat K).det = 1 → ∀ ⦃a : Mat K⦄, a ∈ T →
      (g : Mat K) * a * (↑g⁻¹ : Mat K) ∈ T)
    (hbig : ∃ t : K, t ≠ 0 ∧ t ≠ 1)
    (hseed : ∃ a ∈ T, a.trace = 0 ∧ (a 0 1 ≠ 0 ∨ a 1 0 ≠ 0)) :
    ∀ a : Mat K, a.trace = 0 → a ∈ T := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hdU (t : K) : (U t).det = 1 := by simp [U, Matrix.det_fin_two]
  have hdS : (S : Mat K).det = 1 := by
    simp [S, Matrix.det_fin_two]
    grobner
  let uU (t : K) := matUnit (U t) (hdU t)
  let uS := matUnit (S : Mat K) hdS
  have hUi (t : K) : (↑(uU t)⁻¹ : Mat K) = U t := by
    calc
      (↑(uU t)⁻¹ : Mat K) = (↑(uU t)⁻¹ : Mat K) * (U t * U t) := by rw [U_inv, mul_one]
      _ = U t := by rw [← mul_assoc]; change (↑(uU t)⁻¹ : Mat K) * (↑(uU t) : Mat K) * U t = _
                    rw [Units.inv_mul, one_mul]
  have hSi : (↑uS⁻¹ : Mat K) = S := by
    calc
      (↑uS⁻¹ : Mat K) = (↑uS⁻¹ : Mat K) * (S * S) := by rw [S_inv, mul_one]
      _ = S := by rw [← mul_assoc]; change (↑uS⁻¹ : Mat K) * (↑uS : Mat K) * S = _
                  rw [Units.inv_mul, one_mul]
  have hUconj (t : K) {a : Mat K} (ha : a ∈ T) : U t * a * U t ∈ T := by
    have hh := hconj (uU t) (hdU t) ha
    rw [hUi] at hh
    exact hh
  have hSconj {a : Mat K} (ha : a ∈ T) : S * a * S ∈ T := by
    have hh := hconj uS hdS ha
    rw [hSi] at hh
    exact hh
  obtain ⟨b, hb, hbt, hb21⟩ : ∃ b ∈ T, b.trace = 0 ∧ b 1 0 ≠ 0 := by
    obtain ⟨a, ha, htr, ha12 | ha21⟩ := hseed
    · refine ⟨S*a*S, hSconj ha, ?_, ?_⟩
      · rw [swap_conj]
        simpa [Matrix.trace, Fin.sum_univ_two, add_comm] using htr
      · simpa [swap_conj] using ha12
    · exact ⟨a, ha, htr, ha21⟩
  have hD : !![b 1 0,b 1 0;0,b 1 0] ∈ T := by
    simpa [upper_conj_add, hbt] using hadd (hUconj 1 hb) hb
  obtain ⟨v, hv0, hv1⟩ := hbig
  have hdD (t : K) (ht : t ≠ 0) : (diagonalUnit t ht : Mat K).det = 1 := by
    simp [diagonalUnit, Matrix.det_fin_two, ht]
  have hD' := hconj (diagonalUnit v hv0) (hdD v hv0) hD
  rw [diag_conj] at hD'
  have hE : E12 ((v^2+1)*b 1 0) ∈ T := by
    convert hadd hD' hD using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E12] <;> grobner
  have he : (v^2+1)*b 1 0 ≠ 0 := by
    apply mul_ne_zero _ hb21
    intro hh
    apply hv1
    have hz : (v-1)^2 = 0 := by grobner
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [pow_two] using hz)).elim id id)
  have hup (t : K) : E12 t ∈ T := by
    by_cases ht : t = 0
    · have h0 : E12 (0 : K) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      simpa [ht, h0] using hzero
    · have hsurj : Function.Surjective (fun v : K => v^2) :=
        Finite.surjective_of_injective (fun a b h => by
          have hh : (a-b)^2 = 0 := by grobner
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [pow_two] using hh)).elim id id))
      obtain ⟨r, hr⟩ := hsurj (t / ((v^2+1)*b 1 0))
      have hr0 : r ≠ 0 := by
        intro h
        exact (div_ne_zero ht he) (by simpa [h] using hr.symm)
      have hh := hconj (diagonalUnit r hr0) (hdD r hr0) hE
      change (diagonalUnit r hr0 : Mat K) * !![0,(v^2+1)*b 1 0;0,0] *
        (↑(diagonalUnit r hr0)⁻¹ : Mat K) ∈ T at hh
      change r^2 = _ at hr
      rw [diag_conj, hr, div_mul_cancel₀ _ he] at hh
      exact hh
  have hlow (t : K) : E21 t ∈ T := by simpa [swap_conj, E12, E21] using hSconj (hup t)
  have hdiag (t : K) : !![t,0;0,t] ∈ T := by
    have hh := hadd (hadd (hUconj t (hlow 1)) (hlow 1)) (hup (t^2))
    rw [upper_conj_add] at hh
    convert hh using 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E21, E12, Matrix.trace, Fin.sum_univ_two] <;> grobner
  intro W hW
  have heq : W 1 1 = W 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two] at hW
    grobner
  convert hadd (hadd (hdiag (W 0 0)) (hup (W 0 1))) (hlow (W 1 0)) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E12, E21, heq]

private theorem initial_comm {R K : Type*} [CommRing R] [CommRing K]
    {f : R →+* K} {p : R} {G : Subgroup (MUnits R)}
    (hp : f p = 0) {b : Mat R} {g : MUnits R} (hg : g ∈ G) (heg : (g : Mat R) = 1+p • b)
    {t : MUnits R} (ht : t ∈ G) :
    (matMap f (t : Mat R)) * (matMap f b) * (matMap f (↑(t⁻¹ : MUnits R) : Mat R)) - matMap f b
      ∈ layer f p G 1 := by
  have eh := conj_expansion p b t
  rw [← heg] at eh
  have h1 : (↑(t*g*t⁻¹*g⁻¹) : Mat R) =
      1+p • (((t : Mat R)*b*(↑(t⁻¹ : MUnits R) : Mat R)-b)*(↑(g⁻¹ : MUnits R) : Mat R)) := by
    rw [Units.val_mul, Units.val_mul, Units.val_mul]
    apply sub_eq_iff_eq_add'.mp
    calc
      (t : Mat R) * (g : Mat R) * (↑(t⁻¹ : MUnits R) : Mat R) * (↑(g⁻¹ : MUnits R) : Mat R) - 1 =
          ((t : Mat R) * (g : Mat R) * (↑(t⁻¹ : MUnits R) : Mat R) - (g : Mat R)) * (↑(g⁻¹ : MUnits R) : Mat R) := by
        rw [sub_mul, Units.mul_inv]
      _ = _ := by rw [eh, heg, add_sub_add_left_eq_sub, ← smul_sub, smul_mul_assoc]
  have hg1 : glMap f g = 1 :=
    map_gl_near_one hp (by decide : (1 : ℕ) ≠ 0) (by simpa using heg)
  have e : matMap f (↑(g⁻¹ : MUnits R) : Mat R) = 1 := by
    change ((glMap f g⁻¹ : MUnits K) : Mat K) = 1
    simp [hg1]
  refine ⟨((t : Mat R)*b*(↑(t⁻¹ : MUnits R) : Mat R)-b)*(↑(g⁻¹ : MUnits R) : Mat R),
    t*g*t⁻¹*g⁻¹, G.mul_mem (G.mul_mem (G.mul_mem ht hg) (G.inv_mem ht)) (G.inv_mem hg),
    by simp, by simpa using h1, ?_⟩
  simp only [map_mul, map_sub, e, mul_one]

private theorem all_layers {R K : Type*} [CommRing R] [Field K] [CharP K 2] [Finite K]
    {f : R →+* K} {p : R} {G : Subgroup (MUnits R)}
    (hp : f p = 0)
    (hSL : ∀ t : MUnits K, (t : Mat K).det = 1 → ∃ w ∈ G, glMap f w = t)
    (hbig : ∃ t : K, t ≠ 0 ∧ t ≠ 1)
    {g : MUnits R} {B : Mat R} (hg : g ∈ G) (heg : (g : Mat R) = 1+p • B)
    (hB : (matMap f B).trace ≠ 0) :
    ∀ k : ℕ, k ≠ 0 → ∀ a : Mat K, a.trace = 0 → a ∈ layer f p G k := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hfinish (k : ℕ) (hk : k ≠ 0)
      (hseed : ∃ a ∈ layer f p G k, a.trace = 0 ∧ (a 0 1 ≠ 0 ∨ a 1 0 ≠ 0)) :
      ∀ a : Mat K, a.trace = 0 → a ∈ layer f p G k := by
    apply tangent_full _ (layer_zero f p G k) (fun _ _ ha hb => layer_add hp hk ha hb) _ hbig hseed
    intro t ht a ha
    obtain ⟨t', ht', he⟩ := hSL t ht
    have h1 : matMap f (t' : Mat R) = (t : Mat K) := congrArg Units.val he
    have h2 : matMap f (↑t'⁻¹ : Mat R) = (↑t⁻¹ : Mat K) := by
      change ((glMap f t'⁻¹ : MUnits K) : Mat K) = (↑t⁻¹ : Mat K)
      simp [he]
    rw [← h1, ← h2]
    exact layer_conj ha ht'
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    apply hfinish _ hk
    by_cases hj : k = 0
    · subst k
      let b := matMap f B
      obtain ⟨v, hv0, hv1⟩ := hbig
      obtain ⟨t, ht⟩ : ∃ t : K, t*b.trace + t^2*b 1 0 ≠ 0 := by
        by_cases h1 : (1 : K)*b.trace + (1 : K)^2*b 1 0 = 0
        · refine ⟨v, ?_⟩
          intro h2
          have hb : b 1 0 = -b.trace := by linear_combination h1
          rw [hb] at h2
          have hne := mul_ne_zero (mul_ne_zero hv0 (sub_ne_zero.mpr hv1)) hB
          apply hne
          change v * (v - 1) * b.trace = 0
          linear_combination -h2
        · exact ⟨1, h1⟩
      let tU := matUnit (U t) (by simp [Matrix.det_fin_two, U])
      obtain ⟨u, hu, he⟩ := hSL tU (by change (U t).det = 1; simp [U, Matrix.det_fin_two])
      have h1 : matMap f (u : Mat R) = U t := congrArg Units.val he
      have h2 : matMap f (↑u⁻¹ : Mat R) = U t := by
        have hinv : (↑tU⁻¹ : Mat K) = U t := calc
          (↑tU⁻¹ : Mat K) = (↑tU⁻¹ : Mat K) * (U t * U t) := by rw [U_inv, mul_one]
          _ = U t := by rw [← mul_assoc]; change (↑tU⁻¹ : Mat K) * (↑tU : Mat K) * U t = _
                        rw [Units.inv_mul, one_mul]
        change ((glMap f u⁻¹ : MUnits K) : Mat K) = U t
        rw [map_inv, he]
        exact hinv
      have hm := initial_comm hp hg heg hu
      rw [h1, h2] at hm
      change U t * b * U t - b ∈ _ at hm
      have hm' : U t * b * U t - b = !![t*b 1 0, t*b.trace+t^2*b 1 0;0,t*b 1 0] := by
        rw [← upper_conj_add]
        rw [sub_eq_add_neg]
        congr 1
        apply neg_eq_of_add_eq_zero_left
        ext i j
        simp only [Matrix.add_apply, Matrix.zero_apply]
        grobner
      rw [hm'] at hm
      refine ⟨_, hm, ?_, Or.inl ht⟩
      simp [Matrix.trace, Fin.sum_univ_two]
      grobner
    · have hE := ih hj (E12 (1 : K)) (by simp [Matrix.trace, Fin.sum_univ_two, E12])
      have he := layer_comm hp hj hE hg heg
      refine ⟨_, he, ?_, Or.inl ?_⟩
      · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
      · have hcalc : (matMap f B * E12 (1 : K) - E12 (1 : K) * matMap f B : Mat K) 0 1 = (matMap f B).trace := by
          simp [Matrix.trace, E12, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
          grobner
        rwa [hcalc]

private theorem matrix_dvd {R K : Type*} [CommRing R] [CommRing K]
    {f : R →+* K} {p : R} (hker : ∀ r : R, f r = 0 → p ∣ r)
    {m : Mat R} (hm : matMap f m = 0) : ∃ a : Mat R, m = p • a := by
  classical
  have hentry (i j : Fin 2) : p ∣ m i j := hker _ (congrFun (congrFun hm i) j)
  choose a ha using hentry
  exact ⟨a, by ext i j; exact ha i j⟩

private theorem contain_kernel {R K : Type*} [CommRing R] [Field K]
    {f : R →+* K} {p : R} {G : Subgroup (MUnits R)} {n : ℕ}
    (hn : 0 < n) (hp : f p = 0) (hpn : p^n = 0)
    (hker : ∀ r : R, f r = 0 → p ∣ r)
    (hcancel : ∀ k < n, ∀ r : R, p^k*r = 0 → f r = 0)
    (hlayers : ∀ k : ℕ, k ≠ 0 → ∀ a : Mat K, a.trace = 0 → a ∈ layer f p G k)
    (g : MUnits R) (hd : Matrix.GeneralLinearGroup.det g = 1) (hres : glMap f g = 1) :
    g ∈ G := by
  have hg0 : matMap f ((g : Mat R)-1) = 0 := by
    rw [map_sub, map_one]
    exact sub_eq_zero.mpr (congrArg Units.val hres)
  obtain ⟨a, ha⟩ := matrix_dvd hker hg0
  have hwork (j : ℕ) : ∀ k : ℕ, k+j = n → k ≠ 0 → ∀ (u : MUnits R) (b : Mat R),
      Matrix.GeneralLinearGroup.det u = 1 → (u : Mat R) = 1+p^k • b → u ∈ G := by
    induction j with
    | zero =>
      intro k hk _ u b _ hu
      simp only [add_zero] at hk
      subst k
      have hu1 : u = 1 := Units.ext (by simpa [hpn] using hu)
      exact hu1 ▸ G.one_mem
    | succ j ih =>
      intro k hk hkn u b hdu hu
      have he : p^k*(b.trace + p^k*b.det) = 0 := by
        have hh := congrArg Units.val hdu
        change (u : Mat R).det = 1 at hh
        rw [hu, det_expansion] at hh
        linear_combination hh
      have ht := hcancel k (by omega) _ he
      rw [map_add, map_mul, map_pow, hp, zero_pow hkn, zero_mul, add_zero] at ht
      have htrace : (matMap f b).trace = 0 := by
        simpa [matMap, Matrix.trace, Fin.sum_univ_two] using ht
      obtain ⟨c, q, hq, hdq, heq, hfq⟩ := hlayers k hkn _ htrace
      have hc0 : matMap f (b-c) = 0 := by simp [hfq]
      obtain ⟨d, hdiff⟩ := matrix_dvd hker hc0
      have hh : (↑(u*q⁻¹) : Mat R) = 1+p^(k+1) • (d*(↑q⁻¹ : Mat R)) := by
        have hf : (u : Mat R)-(q : Mat R) = p^(k+1) • d := by
          rw [hu, heq, add_sub_add_left_eq_sub, ← smul_sub, hdiff, smul_smul, pow_succ]
        have hff := congrArg (fun m : Mat R => m*(↑q⁻¹ : Mat R)) hf
        simp only [sub_mul, Units.mul_inv, smul_mul_assoc, Units.val_mul] at hff ⊢
        simpa [add_comm] using sub_eq_iff_eq_add.mp hff
      have hdu' : Matrix.GeneralLinearGroup.det (u*q⁻¹) = 1 := by simp [hdu, hdq]
      simpa using G.mul_mem (ih (k+1) (by omega) (by omega) _ _ hdu' hh) hq
  exact hwork (n-1) 1 (by omega) (by decide) g a hd
    (by simpa [add_comm] using sub_eq_iff_eq_add.mp ha)


private def modulus (i : Fin 3) : P :=
  if i = 0 then X^4 + X + 1 else if i = 1 then X^4 + X^3 + 1
  else X^4 + X^3 + X^2 + X + 1

private def omegaPoly (i : Fin 3) : P :=
  if i = 0 then X + X^2 else if i = 1 then X + X^3 else X^2 + X^3

private def basePeriod (i : Fin 3) : ℕ := if i = 1 then 5 else 15
private def loopWord (i : Fin 3) : List (Fin 3) :=
  if i = 0 then [0,1,0,1,0,1,2,1,2,1,2,0,2,0,2] else if i = 1 then [0,1,0,2,0,1,2,1,0,1,2,0,2,1,2]
  else [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1,2,1,0,2]

private theorem cert_start {R : Type*} [CommRing R] (x : R) :
    word x [] = ⟨1, 0, 0, 0⟩ := rfl

private theorem cert_append {R : Type*} [CommRing R] (x : R) (w : List (Fin 3)) (i : Fin 3) :
    word x (w ++ [i]) = word x w * gamma x i := by simp [word]

set_option maxHeartbeats 1000000 in
private theorem checkedWord_0_0 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x) : word x [0,0,0,1,0,1,2,1,0,1,0,2,0,1,2] = ⟨1, 0, x + x^3, 1 + x^3⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,1] = ⟨1 + x^2, x + x^2, 1 + x, 1 + x⟩ := by
    change word x ([0,0,0] ++ [1]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,1,0] = ⟨1 + x, 0, x + x^2, 1 + x^2⟩ := by
    change word x ([0,0,0,1] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,1,0,1] = ⟨1 + x^2, x^2 + x^3, x + x^2, x + x^2⟩ := by
    change word x ([0,0,0,1,0] ++ [1]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,1,0,1,2] = ⟨1 + x^3, x^2 + x^3, 1 + x + x^2 + x^3, 1 + x⟩ := by
    change word x ([0,0,0,1,0,1] ++ [2]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,1,0,1,2,1] = ⟨x, 1, 1 + x, x + x^2⟩ := by
    change word x ([0,0,0,1,0,1,2] ++ [1]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,1,0,1,2,1,0] = ⟨x^2, 1 + x^2 + x^3, 1, 1 + x + x^2⟩ := by
    change word x ([0,0,0,1,0,1,2,1] ++ [0]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,1,0,1,2,1,0,1] = ⟨x^3, 1 + x + x^2 + x^3, x^2 + x^3, x + x^2 + x^3⟩ := by
    change word x ([0,0,0,1,0,1,2,1,0] ++ [1]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,1,0,1,2,1,0,1,0] = ⟨1 + x, 0, x^2, 1⟩ := by
    change word x ([0,0,0,1,0,1,2,1,0,1] ++ [0]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,1,0,1,2,1,0,1,0,2] = ⟨1, x + x^3, 1 + x + x^2, x⟩ := by
    change word x ([0,0,0,1,0,1,2,1,0,1,0] ++ [2]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,1,0,1,2,1,0,1,0,2,0] = ⟨1 + x + x^2 + x^3, x + x^2 + x^3, x + x^2, x^3⟩ := by
    change word x ([0,0,0,1,0,1,2,1,0,1,0,2] ++ [0]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,1,0,1,2,1,0,1,0,2,0,1] = ⟨0, x, x^3, 1 + x^3⟩ := by
    change word x ([0,0,0,1,0,1,2,1,0,1,0,2,0] ++ [1]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,1,0,1,2,1,0,1,0,2,0,1] ++ [2]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_0_1 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x) : word x [0,0,0,0,0,0,0,0,0,0,1,2,1,2,1] = ⟨1, 0, 1 + x + x^2, 1⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,0] = ⟨1 + x^2, 0, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 1 + x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,0,0,0,0] = ⟨x, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,0,0,0,0,0] = ⟨x, 0, x, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,0,0,0,0,0,0] = ⟨x + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,0,0,0,0,0,0,1] = ⟨x + x^2, 0, 0, x + x^2⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0] ++ [1]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,0,0,0,0,0,0,1,2] = ⟨x + x^3, x^2 + x^3, x + x^2, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,1] ++ [2]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,0,0,0,0,0,0,1,2,1] = ⟨x + x^2, 0, x + x^3, x + x^2⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,1,2] ++ [1]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,0,0,0,0,0,0,1,2,1,2] = ⟨x + x^3, 1 + x + x^3, x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,1,2,1] ++ [2]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,0,0,0,0,0,0,1,2,1,2] ++ [1]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_0_2 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x) : word x [0,0,0,1,2,1,2,1,0,2,1,2,0,2,1] = ⟨1, 0, x + x^2 + x^3, x⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,1] = ⟨1 + x^2, x + x^2, 1 + x, 1 + x⟩ := by
    change word x ([0,0,0] ++ [1]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,1,2] = ⟨1 + x, x + x^2, 0, x + x^2⟩ := by
    change word x ([0,0,0,1] ++ [2]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,1,2,1] = ⟨1 + x + x^2 + x^3, x + x^2, x + x^2, 1 + x⟩ := by
    change word x ([0,0,0,1,2] ++ [1]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,1,2,1,2] = ⟨1 + x^3, x^2 + x^3, 1 + x + x^2 + x^3, x^2 + x^3⟩ := by
    change word x ([0,0,0,1,2,1] ++ [2]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,1,2,1,2,1] = ⟨1 + x + x^2 + x^3, 1, 1 + x, 1 + x^3⟩ := by
    change word x ([0,0,0,1,2,1,2] ++ [1]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,1,2,1,2,1,0] = ⟨1 + x^3, 0, x^2 + x^3, x^3⟩ := by
    change word x ([0,0,0,1,2,1,2,1] ++ [0]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,1,2,1,2,1,0,2] = ⟨x + x^3, x^3, 1 + x^2, 1⟩ := by
    change word x ([0,0,0,1,2,1,2,1,0] ++ [2]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,1,2,1,2,1,0,2,1] = ⟨x, x, 1 + x^2 + x^3, 1 + x⟩ := by
    change word x ([0,0,0,1,2,1,2,1,0,2] ++ [1]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,1,2,1,2,1,0,2,1,2] = ⟨x^2, 1 + x^2 + x^3, 1 + x^2 + x^3, 1⟩ := by
    change word x ([0,0,0,1,2,1,2,1,0,2,1] ++ [2]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,1,2,1,2,1,0,2,1,2,0] = ⟨1 + x^2 + x^3, 1 + x + x^2 + x^3, 1 + x^3, x^2 + x^3⟩ := by
    change word x ([0,0,0,1,2,1,2,1,0,2,1,2] ++ [0]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,1,2,1,2,1,0,2,1,2,0,2] = ⟨x + x^2, 1 + x^2, 1 + x + x^3, 1⟩ := by
    change word x ([0,0,0,1,2,1,2,1,0,2,1,2,0] ++ [2]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,1,2,1,2,1,0,2,1,2,0,2] ++ [1]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_0_3 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x) : word x [0,0,0,0,0,2,1,0,2,1,2,0,1,2,0] = ⟨1, 0, 1 + x + x^2 + x^3, x^2⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,0] = ⟨1 + x^2, 0, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,0,2] = ⟨1 + x^2, x + x^3, 0, 1 + x^2⟩ := by
    change word x ([0,0,0,0,0] ++ [2]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,0,2,1] = ⟨1 + x + x^2 + x^3, x + x^3, x + x^3, x + x^3⟩ := by
    change word x ([0,0,0,0,0,2] ++ [1]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,0,2,1,0] = ⟨x^3, 1 + x^2 + x^3, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0,0,2,1] ++ [0]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,0,2,1,0,2] = ⟨x^3, 1 + x + x^2, 0, x^3⟩ := by
    change word x ([0,0,0,0,0,2,1,0] ++ [2]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,0,2,1,0,2,1] = ⟨1 + x + x^3, 1 + x + x^2, 1 + x + x^2, 1 + x + x^2⟩ := by
    change word x ([0,0,0,0,0,2,1,0,2] ++ [1]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,0,2,1,0,2,1,2] = ⟨1 + x^2, 1 + x + x^2, 1 + x + x^3, x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,2,1,0,2,1] ++ [2]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,0,2,1,0,2,1,2,0] = ⟨0, x^2 + x^3, x + x^2 + x^3, 1 + x + x^3⟩ := by
    change word x ([0,0,0,0,0,2,1,0,2,1,2] ++ [0]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,0,2,1,0,2,1,2,0,1] = ⟨x + x^3, 1 + x, x, 1 + x + x^2⟩ := by
    change word x ([0,0,0,0,0,2,1,0,2,1,2,0] ++ [1]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,0,2,1,0,2,1,2,0,1,2] = ⟨x^2, 1 + x^3, 1 + x + x^3, 1 + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,2,1,0,2,1,2,0,1] ++ [2]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,0,2,1,0,2,1,2,0,1,2] ++ [0]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_0_4 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x) : word x [0,0,0,0,0,0,2,0,1,0,2,0,1,0,2] = ⟨0, 0, x^2 + x^3, x^3⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,0] = ⟨1 + x^2, 0, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,0,0,2] = ⟨1 + x + x^2 + x^3, 0, 1 + x + x^2 + x^3, 1 + x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0] ++ [2]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,0,0,2,0] = ⟨x, 1 + x^2 + x^3, 0, 1 + x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,2] ++ [0]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,0,0,2,0,1] = ⟨1 + x + x^2 + x^3, 1 + x^2 + x^3, 1 + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,2,0] ++ [1]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,0,0,2,0,1,0] = ⟨x + x^2, 1 + x^2 + x^3, x, 1 + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,2,0,1] ++ [0]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,0,0,2,0,1,0,2] = ⟨1 + x + x^2 + x^3, 0, 1 + x^3, 1 + x + x^3⟩ := by
    change word x ([0,0,0,0,0,0,2,0,1,0] ++ [2]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,0,0,2,0,1,0,2,0] = ⟨x + x^2 + x^3, 1 + x^2, x + x^2, 1 + x + x^3⟩ := by
    change word x ([0,0,0,0,0,0,2,0,1,0,2] ++ [0]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,0,0,2,0,1,0,2,0,1] = ⟨1 + x + x^2, 1 + x^3, 1 + x, 0⟩ := by
    change word x ([0,0,0,0,0,0,2,0,1,0,2,0] ++ [1]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,0,0,2,0,1,0,2,0,1,0] = ⟨1, 1 + x^3, x^2, 1 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,2,0,1,0,2,0,1] ++ [0]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,0,0,2,0,1,0,2,0,1,0] ++ [2]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_0_5 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x) : word x [0,1,0,1,0,1,2,1,2,1,2,0,2,0,2] = ⟨1, 0, 0, 0⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,1] = ⟨1 + x, x, 1, 1⟩ := by
    change word x ([0] ++ [1]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,1,0] = ⟨1, 0, x, 1 + x⟩ := by
    change word x ([0,1] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,1,0,1] = ⟨1 + x, x^2, x, x⟩ := by
    change word x ([0,1,0] ++ [1]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,1,0,1,0] = ⟨1 + x + x^2, 0, 1, x + x^2⟩ := by
    change word x ([0,1,0,1] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,1,0,1,0,1] = ⟨1 + x^3, x, 1, 1⟩ := by
    change word x ([0,1,0,1,0] ++ [1]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,1,0,1,0,1,2] = ⟨1 + x + x^3, x, x + x^3, x^3⟩ := by
    change word x ([0,1,0,1,0,1] ++ [2]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,1,0,1,0,1,2,1] = ⟨1 + x + x^2 + x^3, 1 + x^2, x^3, 1⟩ := by
    change word x ([0,1,0,1,0,1,2] ++ [1]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,1,0,1,0,1,2,1,2] = ⟨1 + x^2 + x^3, x^2, x, x + x^2 + x^3⟩ := by
    change word x ([0,1,0,1,0,1,2,1] ++ [2]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,1,0,1,0,1,2,1,2,1] = ⟨x + x^2, 0, x + x^2, 1 + x + x^2⟩ := by
    change word x ([0,1,0,1,0,1,2,1,2] ++ [1]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,1,0,1,0,1,2,1,2,1,2] = ⟨x^3, x, 0, 1⟩ := by
    change word x ([0,1,0,1,0,1,2,1,2,1] ++ [2]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,1,0,1,0,1,2,1,2,1,2,0] = ⟨x^3, 0, x^3, 1 + x⟩ := by
    change word x ([0,1,0,1,0,1,2,1,2,1,2] ++ [0]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,1,0,1,0,1,2,1,2,1,2,0,2] = ⟨x + x^2 + x^3, 1 + x^2, 0, 1 + x + x^3⟩ := by
    change word x ([0,1,0,1,0,1,2,1,2,1,2,0] ++ [2]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,1,0,1,0,1,2,1,2,1,2,0,2,0] = ⟨x + x^2 + x^3, 0, x + x^2 + x^3, x + x^2 + x^3⟩ := by
    change word x ([0,1,0,1,0,1,2,1,2,1,2,0,2] ++ [0]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,1,0,1,0,1,2,1,2,1,2,0,2,0] ++ [2]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_1_0 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x^3) : word x [0,0,0,0,1,2,0,2,1,2,1,2,0,2,1] = ⟨1, 0, 1 + x^3, x^2 + x^3⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,1] = ⟨1 + x^2, 0, 0, 1 + x^2⟩ := by
    change word x ([0,0,0,0] ++ [1]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,1,2] = ⟨1 + x + x^2 + x^3, x + x^3, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0,1] ++ [2]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,1,2,0] = ⟨1 + x^2, x + x^3, x + x^3, x + x^3⟩ := by
    change word x ([0,0,0,0,1,2] ++ [0]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,1,2,0,2] = ⟨x^3, x + x^3, 1 + x^2, 1 + x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,1,2,0] ++ [2]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,1,2,0,2,1] = ⟨1 + x^2, 0, 1 + x + x^2 + x^3, 1 + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,1,2,0,2] ++ [1]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,1,2,0,2,1,2] = ⟨x + x^2, x^2, x + x^3, x^3⟩ := by
    change word x ([0,0,0,0,1,2,0,2,1] ++ [2]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,1,2,0,2,1,2,1] = ⟨x, 1 + x^3, x + x^2 + x^3, x + x^3⟩ := by
    change word x ([0,0,0,0,1,2,0,2,1,2] ++ [1]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,1,2,0,2,1,2,1,2] = ⟨1 + x + x^2 + x^3, 1, 1 + x^2, x^3⟩ := by
    change word x ([0,0,0,0,1,2,0,2,1,2,1] ++ [2]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,1,2,0,2,1,2,1,2,0] = ⟨1 + x^2, x^3, x + x^3, 1 + x^3⟩ := by
    change word x ([0,0,0,0,1,2,0,2,1,2,1,2] ++ [0]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,1,2,0,2,1,2,1,2,0,2] = ⟨x + x^2 + x^3, x + x^2 + x^3, 1 + x + x^2, x^2 + x^3⟩ := by
    change word x ([0,0,0,0,1,2,0,2,1,2,1,2,0] ++ [2]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,1,2,0,2,1,2,1,2,0,2] ++ [1]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_1_1 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x^3) : word x [0,0,0,0,1,2,1,2,1,2,1,2,1,2,1] = ⟨1, 0, 1 + x + x^3, 1⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,1] = ⟨1 + x^2, 0, 0, 1 + x^2⟩ := by
    change word x ([0,0,0,0] ++ [1]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,1,2] = ⟨1 + x + x^2 + x^3, x + x^3, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0,1] ++ [2]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,1,2,1] = ⟨1 + x^2, 0, 1 + x + x^2 + x^3, 1 + x^2⟩ := by
    change word x ([0,0,0,0,1,2] ++ [1]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,1,2,1,2] = ⟨1 + x + x^2 + x^3, 1 + x^2 + x^3, x + x^3, 0⟩ := by
    change word x ([0,0,0,0,1,2,1] ++ [2]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,1,2,1,2,1] = ⟨x, 0, 1 + x + x^2, x⟩ := by
    change word x ([0,0,0,0,1,2,1,2] ++ [1]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,1,2,1,2,1,2] = ⟨x + x^2, x + x^3, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0,1,2,1,2,1] ++ [2]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,1,2,1,2,1,2,1] = ⟨x^2 + x^3, 0, 1 + x + x^2 + x^3, x^2 + x^3⟩ := by
    change word x ([0,0,0,0,1,2,1,2,1,2] ++ [1]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,1,2,1,2,1,2,1,2] = ⟨1 + x^2 + x^3, x + x^2, 1 + x, 0⟩ := by
    change word x ([0,0,0,0,1,2,1,2,1,2,1] ++ [2]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,1,2,1,2,1,2,1,2,1] = ⟨1 + x + x^3, 0, 1 + x^2, 1 + x + x^3⟩ := by
    change word x ([0,0,0,0,1,2,1,2,1,2,1,2] ++ [1]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,1,2,1,2,1,2,1,2,1,2] = ⟨x^2, 1 + x^2, x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,1,2,1,2,1,2,1,2,1] ++ [2]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,1,2,1,2,1,2,1,2,1,2] ++ [1]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_1_2 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x^3) : word x [0,0,2,0,1,0,2,1,0,2,0,2,0,1,2] = ⟨1, 0, 1 + x + x^2 + x^3, x⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,2] = ⟨1 + x, 0, 1 + x, 1 + x⟩ := by
    change word x ([0,0] ++ [2]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,2,0] = ⟨1 + x^2, x + x^2, 0, 1 + x⟩ := by
    change word x ([0,0,2] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,2,0,1] = ⟨1 + x, x + x^2, x + x^2, 0⟩ := by
    change word x ([0,0,2,0] ++ [1]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,2,0,1,0] = ⟨1 + x + x^2 + x^3, x + x^2, 1 + x^2, x + x^2⟩ := by
    change word x ([0,0,2,0,1] ++ [0]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,2,0,1,0,2] = ⟨1 + x, 0, x^2 + x^3, 1 + x^3⟩ := by
    change word x ([0,0,2,0,1,0] ++ [2]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,2,0,1,0,2,1] = ⟨1 + x^3, 1, x^2 + x^3, x + x^3⟩ := by
    change word x ([0,0,2,0,1,0,2] ++ [1]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,2,0,1,0,2,1,0] = ⟨x^3, x^2 + x^3, 1 + x^2, 1 + x + x^3⟩ := by
    change word x ([0,0,2,0,1,0,2,1] ++ [0]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,2,0,1,0,2,1,0,2] = ⟨1 + x + x^2, 1 + x^3, 1, 1 + x⟩ := by
    change word x ([0,0,2,0,1,0,2,1,0] ++ [2]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,2,0,1,0,2,1,0,2,0] = ⟨1 + x^2, 1 + x + x^2 + x^3, x + x^2, x + x^3⟩ := by
    change word x ([0,0,2,0,1,0,2,1,0,2] ++ [0]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,2,0,1,0,2,1,0,2,0,2] = ⟨x^3, x + x^2 + x^3, x^2 + x^3, 1 + x + x^2 + x^3⟩ := by
    change word x ([0,0,2,0,1,0,2,1,0,2,0] ++ [2]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,2,0,1,0,2,1,0,2,0,2,0] = ⟨1 + x^3, 1 + x^3, x^2, 1⟩ := by
    change word x ([0,0,2,0,1,0,2,1,0,2,0,2] ++ [0]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,2,0,1,0,2,1,0,2,0,2,0,1] = ⟨1 + x, 1, 1 + x^2 + x^3, 1⟩ := by
    change word x ([0,0,2,0,1,0,2,1,0,2,0,2,0] ++ [1]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,2,0,1,0,2,1,0,2,0,2,0,1] ++ [2]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_1_3 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x^3) : word x [2,1,0,1,2] = ⟨1, 0, 1 + x + x^2, x^2⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [2] = ⟨1, 0, 1, 1⟩ := by
    change word x ([] ++ [2]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [2,1] = ⟨1, x, 1, 0⟩ := by
    change word x ([2] ++ [1]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [2,1,0] = ⟨1 + x, x, 0, x⟩ := by
    change word x ([2,1] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [2,1,0,1] = ⟨1 + x + x^2, x, x, 1 + x⟩ := by
    change word x ([2,1,0] ++ [1]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  change word x ([2,1,0,1] ++ [2]) = _
  rw [cert_append, h4]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_1_4 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x^3) : word x [0,0,0,0,1,2,0,1,2,1,2,1,0,2,1] = ⟨0, 0, 1 + x, 1 + x^2 + x^3⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,1] = ⟨1 + x^2, 0, 0, 1 + x^2⟩ := by
    change word x ([0,0,0,0] ++ [1]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,1,2] = ⟨1 + x + x^2 + x^3, x + x^3, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0,1] ++ [2]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,1,2,0] = ⟨1 + x^2, x + x^3, x + x^3, x + x^3⟩ := by
    change word x ([0,0,0,0,1,2] ++ [0]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,1,2,0,1] = ⟨1 + x^2, 1 + x + x^2, 0, 1 + x^2⟩ := by
    change word x ([0,0,0,0,1,2,0] ++ [1]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,1,2,0,1,2] = ⟨1 + x + x^2 + x^3, 1 + x^2 + x^3, x, 0⟩ := by
    change word x ([0,0,0,0,1,2,0,1] ++ [2]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,1,2,0,1,2,1] = ⟨1 + x + x^3, 1 + x^3, 1 + x + x^2 + x^3, x⟩ := by
    change word x ([0,0,0,0,1,2,0,1,2] ++ [1]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,1,2,0,1,2,1,2] = ⟨1 + x + x^2 + x^3, x + x^3, 1 + x^2 + x^3, 1 + x^3⟩ := by
    change word x ([0,0,0,0,1,2,0,1,2,1] ++ [2]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,1,2,0,1,2,1,2,1] = ⟨1 + x + x^2, 1 + x^3, 1 + x + x^2, x^2 + x^3⟩ := by
    change word x ([0,0,0,0,1,2,0,1,2,1,2] ++ [1]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,1,2,0,1,2,1,2,1,0] = ⟨1 + x^3, x^3, 0, 1 + x^2⟩ := by
    change word x ([0,0,0,0,1,2,0,1,2,1,2,1] ++ [0]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,1,2,0,1,2,1,2,1,0,2] = ⟨1 + x, x, 1, x^2 + x^3⟩ := by
    change word x ([0,0,0,0,1,2,0,1,2,1,2,1,0] ++ [2]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,1,2,0,1,2,1,2,1,0,2] ++ [1]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_1_5 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x^3) : word x [0,1,0,2,0,1,2,1,0,1,2,0,2,1,2] = ⟨1, 0, 0, 0⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,1] = ⟨1 + x, x, 1, 1⟩ := by
    change word x ([0] ++ [1]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,1,0] = ⟨1, 0, x, 1 + x⟩ := by
    change word x ([0,1] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,1,0,2] = ⟨1 + x + x^2, x, 1 + x, x⟩ := by
    change word x ([0,1,0] ++ [2]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,1,0,2,0] = ⟨1, x + x^2, x^2, 0⟩ := by
    change word x ([0,1,0,2] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,1,0,2,0,1] = ⟨1 + x^3, x + x^2 + x^3, x, 1 + x + x^2⟩ := by
    change word x ([0,1,0,2,0] ++ [1]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,1,0,2,0,1,2] = ⟨1 + x + x^2, x^2, 1 + x^2, x + x^2 + x^3⟩ := by
    change word x ([0,1,0,2,0,1] ++ [2]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,1,0,2,0,1,2,1] = ⟨x^3, x + x^2 + x^3, 1, 1 + x^2 + x^3⟩ := by
    change word x ([0,1,0,2,0,1,2] ++ [1]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,1,0,2,0,1,2,1,0] = ⟨x + x^3, 1 + x^2 + x^3, 1 + x^3, 1 + x⟩ := by
    change word x ([0,1,0,2,0,1,2,1] ++ [0]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,1,0,2,0,1,2,1,0,1] = ⟨1 + x + x^2, x + x^2, x^2, x^2⟩ := by
    change word x ([0,1,0,2,0,1,2,1,0] ++ [1]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,1,0,2,0,1,2,1,0,1,2] = ⟨1 + x + x^2 + x^3, x + x^2, 1 + x^2, 1 + x⟩ := by
    change word x ([0,1,0,2,0,1,2,1,0,1] ++ [2]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,1,0,2,0,1,2,1,0,1,2,0] = ⟨1 + x^2, 0, x + x^3, 1 + x^2⟩ := by
    change word x ([0,1,0,2,0,1,2,1,0,1,2] ++ [0]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,1,0,2,0,1,2,1,0,1,2,0,2] = ⟨1 + x + x^2 + x^3, 1 + x + x^2, 1 + x + x^2 + x^3, 0⟩ := by
    change word x ([0,1,0,2,0,1,2,1,0,1,2,0] ++ [2]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,1,0,2,0,1,2,1,0,1,2,0,2,1] = ⟨x^3, 0, x^3, x^3⟩ := by
    change word x ([0,1,0,2,0,1,2,1,0,1,2,0,2] ++ [1]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,1,0,2,0,1,2,1,0,1,2,0,2,1] ++ [2]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_2_0 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x + x^2 + x^3) : word x [0,0,0,0,1,0,1,0,1,2,1,0,1,0,1] = ⟨1, 0, 1 + x^3, 1 + x + x^2 + x^3⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,1] = ⟨1 + x^2, 0, 0, 1 + x^2⟩ := by
    change word x ([0,0,0,0] ++ [1]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,1,0] = ⟨1 + x^2, x + x^3, 1 + x^2, 1 + x^2⟩ := by
    change word x ([0,0,0,0,1] ++ [0]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,1,0,1] = ⟨1 + x^2, 0, 1 + x + x^2 + x^3, x + x^3⟩ := by
    change word x ([0,0,0,0,1,0] ++ [1]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,1,0,1,0] = ⟨x^2, 1 + x + x^3, x + x^3, x + x^3⟩ := by
    change word x ([0,0,0,0,1,0,1] ++ [0]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,1,0,1,0,1] = ⟨x^2, 0, 1, 1 + x^2⟩ := by
    change word x ([0,0,0,0,1,0,1,0] ++ [1]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,1,0,1,0,1,2] = ⟨x + x^2 + x^3, x^3, 1 + x^2, 1⟩ := by
    change word x ([0,0,0,0,1,0,1,0,1] ++ [2]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,1,0,1,0,1,2,1] = ⟨x + x^2, x, 1 + x^2 + x^3, 1 + x + x^2⟩ := by
    change word x ([0,0,0,0,1,0,1,0,1,2] ++ [1]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,1,0,1,0,1,2,1,0] = ⟨1 + x, x^2 + x^3, 1 + x + x^3, 1 + x^2⟩ := by
    change word x ([0,0,0,0,1,0,1,0,1,2,1] ++ [0]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,1,0,1,0,1,2,1,0,1] = ⟨0, 1 + x^2, 1 + x + x^2, x + x^3⟩ := by
    change word x ([0,0,0,0,1,0,1,0,1,2,1,0] ++ [1]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,1,0,1,0,1,2,1,0,1,0] = ⟨x + x^2 + x^3, x + x^2 + x^3, 1 + x + x^2, 1 + x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,1,0,1,0,1,2,1,0,1] ++ [0]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,1,0,1,0,1,2,1,0,1,0] ++ [1]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_2_1 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x + x^2 + x^3) : word x [0,0,0,0,0,0,0,0,1,2,1,2,1,2,1] = ⟨1, 0, 1 + x^2 + x^3, 1⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,0] = ⟨1 + x^2, 0, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 1 + x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,0,0,0,0] = ⟨x + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,0,0,0,0,1] = ⟨x + x^2 + x^3, 0, 0, x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0] ++ [1]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,0,0,0,0,1,2] = ⟨1 + x^2 + x^3, 1 + x, x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1] ++ [2]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,0,0,0,0,1,2,1] = ⟨x + x^2 + x^3, 0, 1 + x^2 + x^3, x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1,2] ++ [1]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,0,0,0,0,1,2,1,2] = ⟨1 + x^2 + x^3, x + x^2, 1 + x, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1,2,1] ++ [2]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,0,0,0,0,1,2,1,2,1] = ⟨1 + x + x^3, 0, 1 + x^2, 1 + x + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1,2,1,2] ++ [1]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,0,0,0,0,1,2,1,2,1,2] = ⟨x, 1 + x, x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1,2,1,2,1] ++ [2]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,0,0,0,0,1,2,1,2,1,2] ++ [1]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_2_2 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x + x^2 + x^3) : word x [0,0,0,2,1,0,2,0,2,1,2,1,0,1,2] = ⟨1, 0, 1 + x^2, x⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,2] = ⟨1 + x, x + x^2, 0, 1 + x⟩ := by
    change word x ([0,0,0] ++ [2]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,2,1] = ⟨1 + x^2, x + x^2, x + x^2, x + x^2⟩ := by
    change word x ([0,0,0,2] ++ [1]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,2,1,0] = ⟨1 + x^3, x + x^3, 1 + x, 0⟩ := by
    change word x ([0,0,0,2,1] ++ [0]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,2,1,0,2] = ⟨1 + x^3, x^2 + x^3, 0, 1 + x^3⟩ := by
    change word x ([0,0,0,2,1,0] ++ [2]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,2,1,0,2,0] = ⟨1 + x^3, 1, 1 + x^3, 1 + x^2⟩ := by
    change word x ([0,0,0,2,1,0,2] ++ [0]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,2,1,0,2,0,2] = ⟨1 + x, x + x^2, 1, x^2 + x^3⟩ := by
    change word x ([0,0,0,2,1,0,2,0] ++ [2]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,2,1,0,2,0,2,1] = ⟨x + x^2, x^2, 1 + x + x^2, 1 + x^3⟩ := by
    change word x ([0,0,0,2,1,0,2,0,2] ++ [1]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,2,1,0,2,0,2,1,2] = ⟨1 + x + x^3, 1 + x + x^2, 1 + x^2, 1 + x + x^2 + x^3⟩ := by
    change word x ([0,0,0,2,1,0,2,0,2,1] ++ [2]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,2,1,0,2,0,2,1,2,1] = ⟨0, 1 + x^2 + x^3, x, 1 + x⟩ := by
    change word x ([0,0,0,2,1,0,2,0,2,1,2] ++ [1]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,2,1,0,2,0,2,1,2,1,0] = ⟨x^2, 1 + x + x^3, x, x + x^2 + x^3⟩ := by
    change word x ([0,0,0,2,1,0,2,0,2,1,2,1] ++ [0]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,2,1,0,2,0,2,1,2,1,0,1] = ⟨1 + x, 1 + x + x^2 + x^3, 1 + x^3, 1⟩ := by
    change word x ([0,0,0,2,1,0,2,0,2,1,2,1,0] ++ [1]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,2,1,0,2,0,2,1,2,1,0,1] ++ [2]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_2_3 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x + x^2 + x^3) : word x [0,0,0,0,0,0,0,0,1,0,2,1,2,0,1] = ⟨1, 0, x + x^3, x^2⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,0] = ⟨1 + x^2, 0, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 1 + x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,0,0,0,0] = ⟨x + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,0,0,0,0,1] = ⟨x + x^2 + x^3, 0, 0, x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0] ++ [1]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,0,0,0,0,1,0] = ⟨x + x^2 + x^3, 1 + x, x + x^2 + x^3, x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1] ++ [0]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,0,0,0,0,1,0,2] = ⟨1 + x^2 + x^3, 1 + x, 1 + x, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1,0] ++ [2]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,0,0,0,0,1,0,2,1] = ⟨1 + x + x^3, 1 + x^2, 0, x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1,0,2] ++ [1]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,0,0,0,0,1,0,2,1,2] = ⟨x^3, x + x^2, x + x^2 + x^3, 1 + x^2⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1,0,2,1] ++ [2]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,0,0,0,0,1,0,2,1,2,0] = ⟨1 + x + x^3, x^2 + x^3, x + x^2, 1 + x⟩ := by
    change word x ([0,0,0,0,0,0,0,0,1,0,2,1,2] ++ [0]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,0,0,0,0,1,0,2,1,2,0] ++ [1]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_2_4 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x + x^2 + x^3) : word x [0,0,0,0,0,0,0,2,1,0,2,0,1,2,0] = ⟨0, 0, 1 + x^2, x + x^2 + x^3⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,0] = ⟨1 + x^2, 0, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 1 + x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,0,0,0,2] = ⟨1 + x + x^2 + x^3, 1, 0, 1 + x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0] ++ [2]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,0,0,0,2,1] = ⟨x + x^2 + x^3, 1, 1, 1⟩ := by
    change word x ([0,0,0,0,0,0,0,2] ++ [1]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,0,0,0,2,1,0] = ⟨x^2 + x^3, 1 + x, 1 + x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,2,1] ++ [0]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,0,0,0,2,1,0,2] = ⟨x^2 + x^3, x, 0, x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,2,1,0] ++ [2]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,0,0,0,2,1,0,2,0] = ⟨x^2 + x^3, 1 + x^2, x^2 + x^3, x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,2,1,0,2] ++ [0]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,0,0,0,2,1,0,2,0,1] = ⟨x^3, x, 1 + x^3, 1 + x + x^2⟩ := by
    change word x ([0,0,0,0,0,0,0,2,1,0,2,0] ++ [1]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,0,0,0,2,1,0,2,0,1,2] = ⟨x + x^2, 1, 1 + x, 1 + x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,2,1,0,2,0,1] ++ [2]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,0,0,0,2,1,0,2,0,1,2] ++ [0]) = _
  rw [cert_append, h14]
  ext <;> simp [gamma] <;> grobner

set_option maxHeartbeats 1000000 in
private theorem checkedWord_2_5 {R : Type*} [CommRing R] [CharP R 2] (x : R)
    (hx : x^4 = 1 + x + x^2 + x^3) : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1,2,1,0,2] = ⟨1, 0, 0, 0⟩ := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h1 : word x [0] = ⟨1, 0, 1, 0⟩ := by
    change word x ([] ++ [0]) = _
    rw [cert_append, cert_start]
    ext <;> simp [gamma] <;> grobner
  have h2 : word x [0,0] = ⟨1 + x, 0, 0, 0⟩ := by
    change word x ([0] ++ [0]) = _
    rw [cert_append, h1]
    ext <;> simp [gamma] <;> grobner
  have h3 : word x [0,0,0] = ⟨1 + x, 0, 1 + x, 0⟩ := by
    change word x ([0,0] ++ [0]) = _
    rw [cert_append, h2]
    ext <;> simp [gamma] <;> grobner
  have h4 : word x [0,0,0,0] = ⟨1 + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0] ++ [0]) = _
    rw [cert_append, h3]
    ext <;> simp [gamma] <;> grobner
  have h5 : word x [0,0,0,0,0] = ⟨1 + x^2, 0, 1 + x^2, 0⟩ := by
    change word x ([0,0,0,0] ++ [0]) = _
    rw [cert_append, h4]
    ext <;> simp [gamma] <;> grobner
  have h6 : word x [0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h5]
    ext <;> simp [gamma] <;> grobner
  have h7 : word x [0,0,0,0,0,0,0] = ⟨1 + x + x^2 + x^3, 0, 1 + x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h6]
    ext <;> simp [gamma] <;> grobner
  have h8 : word x [0,0,0,0,0,0,0,0] = ⟨x + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h7]
    ext <;> simp [gamma] <;> grobner
  have h9 : word x [0,0,0,0,0,0,0,0,0] = ⟨x + x^2 + x^3, 0, x + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h8]
    ext <;> simp [gamma] <;> grobner
  have h10 : word x [0,0,0,0,0,0,0,0,0,0] = ⟨1 + x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h9]
    ext <;> simp [gamma] <;> grobner
  have h11 : word x [0,0,0,0,0,0,0,0,0,0,0] = ⟨1 + x^2 + x^3, 0, 1 + x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h10]
    ext <;> simp [gamma] <;> grobner
  have h12 : word x [0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h11]
    ext <;> simp [gamma] <;> grobner
  have h13 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x^3, 0, x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h12]
    ext <;> simp [gamma] <;> grobner
  have h14 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨1 + x + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h13]
    ext <;> simp [gamma] <;> grobner
  have h15 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨1 + x + x^2, 0, 1 + x + x^2, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h14]
    ext <;> simp [gamma] <;> grobner
  have h16 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨1 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h15]
    ext <;> simp [gamma] <;> grobner
  have h17 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨1 + x^3, 0, 1 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h16]
    ext <;> simp [gamma] <;> grobner
  have h18 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h17]
    ext <;> simp [gamma] <;> grobner
  have h19 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x^2, 0, x^2, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h18]
    ext <;> simp [gamma] <;> grobner
  have h20 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x^2 + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h19]
    ext <;> simp [gamma] <;> grobner
  have h21 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x^2 + x^3, 0, x^2 + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h20]
    ext <;> simp [gamma] <;> grobner
  have h22 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨1 + x + x^3, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h21]
    ext <;> simp [gamma] <;> grobner
  have h23 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨1 + x + x^3, 0, 1 + x + x^3, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h22]
    ext <;> simp [gamma] <;> grobner
  have h24 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h23]
    ext <;> simp [gamma] <;> grobner
  have h25 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x, 0, x, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h24]
    ext <;> simp [gamma] <;> grobner
  have h26 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x + x^2, 0, 0, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h25]
    ext <;> simp [gamma] <;> grobner
  have h27 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] = ⟨x + x^2, 0, x + x^2, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [0]) = _
    rw [cert_append, h26]
    ext <;> simp [gamma] <;> grobner
  have h28 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] = ⟨x + x^3, x^2 + x^3, x + x^2, x + x^2⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] ++ [1]) = _
    rw [cert_append, h27]
    ext <;> simp [gamma] <;> grobner
  have h29 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] = ⟨x + x^2, 0, x^2 + x^3, x + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] ++ [0]) = _
    rw [cert_append, h28]
    ext <;> simp [gamma] <;> grobner
  have h30 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1] = ⟨x + x^3, 1 + x + x^2, x^2 + x^3, x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] ++ [1]) = _
    rw [cert_append, h29]
    ext <;> simp [gamma] <;> grobner
  have h31 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0] = ⟨1 + x^2 + x^3, 0, x + x^2, 1 + x + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1] ++ [0]) = _
    rw [cert_append, h30]
    ext <;> simp [gamma] <;> grobner
  have h32 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1] = ⟨x^3, x^2 + x^3, x + x^2, x + x^2⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0] ++ [1]) = _
    rw [cert_append, h31]
    ext <;> simp [gamma] <;> grobner
  have h33 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0] = ⟨x^2, 0, x + x^2 + x^3, x + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1] ++ [0]) = _
    rw [cert_append, h32]
    ext <;> simp [gamma] <;> grobner
  have h34 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1] = ⟨x^2 + x^3, 1 + x, x + x^2 + x^3, x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0] ++ [1]) = _
    rw [cert_append, h33]
    ext <;> simp [gamma] <;> grobner
  have h35 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2] = ⟨1 + x + x^2 + x^3, 1 + x, 1, x⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1] ++ [2]) = _
    rw [cert_append, h34]
    ext <;> simp [gamma] <;> grobner
  have h36 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0] = ⟨1 + x^2 + x^3, 1 + x + x^2, x + x^2 + x^3, 1⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2] ++ [0]) = _
    rw [cert_append, h35]
    ext <;> simp [gamma] <;> grobner
  have h37 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1] = ⟨x^2 + x^3, x^2, 1 + x^3, 1 + x + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0] ++ [1]) = _
    rw [cert_append, h36]
    ext <;> simp [gamma] <;> grobner
  have h38 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0] = ⟨1, 1 + x^2 + x^3, 1 + x^2, 1 + x + x^2 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1] ++ [0]) = _
    rw [cert_append, h37]
    ext <;> simp [gamma] <;> grobner
  have h39 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1] = ⟨x + x^3, 1 + x + x^2, x^3, 1 + x⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0] ++ [1]) = _
    rw [cert_append, h38]
    ext <;> simp [gamma] <;> grobner
  have h40 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2] = ⟨x^2 + x^3, x + x^2 + x^3, 1 + x^2, 1 + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1] ++ [2]) = _
    rw [cert_append, h39]
    ext <;> simp [gamma] <;> grobner
  have h41 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1] = ⟨1 + x + x^3, x^2, 1 + x + x^3, 1 + x + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2] ++ [1]) = _
    rw [cert_append, h40]
    ext <;> simp [gamma] <;> grobner
  have h42 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1,2] = ⟨x, x^2, x^2, 0⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1] ++ [2]) = _
    rw [cert_append, h41]
    ext <;> simp [gamma] <;> grobner
  have h43 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1,2,1] = ⟨x + x^3, x^2 + x^3, 0, x + x^2⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1,2] ++ [1]) = _
    rw [cert_append, h42]
    ext <;> simp [gamma] <;> grobner
  have h44 : word x [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1,2,1,0] = ⟨x + x^3, 0, x + x^3, x + x^3⟩ := by
    change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1,2,1] ++ [0]) = _
    rw [cert_append, h43]
    ext <;> simp [gamma] <;> grobner
  change word x ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,2,0,1,0,1,2,1,2,1,0] ++ [2]) = _
  rw [cert_append, h44]
  ext <;> simp [gamma] <;> grobner
private theorem coeffOne {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 from by decide) a ha

private theorem modulus_monic (i : Fin 3) : (modulus i).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 4
  · fin_cases i <;> simp [modulus] <;> compute_degree!
  · fin_cases i <;> simp [modulus, coeff_X_pow, coeff_one, coeff_X]

private theorem modulus_deg (i : Fin 3) : (modulus i).natDegree = 4 := by
  fin_cases i <;> simp [modulus] <;> compute_degree! <;> decide

private theorem no_linear_dvd {h p : P} (hh : Irreducible h)
    (hd : h.natDegree = 4) (hp : p.natDegree = 1) (hi : Irreducible p) : ¬ p ∣ h := by
  intro hy
  have he := hi.associated_of_dvd hh hy
  have ht := Polynomial.natDegree_le_of_dvd he.symm.dvd hi.ne_zero
  omega

set_option maxHeartbeats 1000000 in
private theorem moduli_exhaust {h : P} (hh : Irreducible h) (hd : h.natDegree = 4) :
    ∃ i, h = modulus i := by
  have h0 : h.coeff 0 = 1 := coeffOne (fun he =>
    no_linear_dvd hh hd natDegree_X irreducible_X (X_dvd_iff.mpr he))
  have h1 : h.eval 1 = 1 := coeffOne (fun he => by
    have hj : (X - C (1 : ZMod 2)) ∣ h := dvd_iff_isRoot.mpr he
    exact no_linear_dvd hh hd (natDegree_X_sub_C _) (irreducible_X_sub_C _) hj)
  have h4 : h.coeff 4 = 1 := coeffOne (by rw [← hd, ← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hh.ne_zero)
  have he :
      h = X^4 + C (h.coeff 3)*X^3 + C (h.coeff 2)*X^2 + C (h.coeff 1)*X + 1 := by
    have ht := h.as_sum_range_C_mul_X_pow
    rw [hd] at ht
    conv_lhs => rw [ht]
    norm_num [Finset.sum_range_succ, h4, h0]
    ring
  generalize ha : h.coeff 1 = a at he
  generalize hb : h.coeff 2 = b at he
  generalize hc : h.coeff 3 = c at he
  have enum : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases enum a with rfl | rfl <;> rcases enum b with rfl | rfl <;>
    rcases enum c with rfl | rfl <;> simp at he
  all_goals
    first
    | exact ⟨0, he⟩
    | exact ⟨1, he⟩
    | exact ⟨2, he⟩
    | solve
      | exfalso
        rw [he] at h1
        simp only [eval_add, eval_pow, eval_X, eval_one, one_pow] at h1
        revert h1
        decide
    | exfalso
      have hsq : h = (X^2 + X + 1 : P) * (X^2 + X + 1) := by
        rw [he]
        have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
        grobner
      have hn : ¬ IsUnit (X^2 + X + 1 : P) := by
        intro hu
        have hz := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hz' : (X^2 + X + 1 : P).natDegree = 2 := by compute_degree!
        omega
      exact (hh.isUnit_or_isUnit hsq).elim hn hn

private def reduce (h : P) (n : ℕ) (hn : 0 < n) : AdjoinRoot (h^n) →+* AdjoinRoot h :=
  Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem (Ideal.span {h})).mpr
    (Ideal.mem_span_singleton.mpr (dvd_pow_self _ hn.ne')))

private theorem reduce_mk (h : P) (n : ℕ) (hn : 0 < n) (q : P) :
    reduce h n hn (AdjoinRoot.mk (h^n) q) = AdjoinRoot.mk h q := rfl

private theorem quot_dvd {h : P} {n : ℕ} (hn : 0 < n) {q : AdjoinRoot (h^n)}
    (hq : reduce h n hn q = 0) : AdjoinRoot.mk (h^n) h ∣ q := by
  induction q using AdjoinRoot.induction_on with
  | ih q =>
    rw [reduce_mk, AdjoinRoot.mk_eq_zero] at hq
    exact map_dvd (AdjoinRoot.mk (h^n)) hq

private theorem quo_cancel {h : P} (hh : Irreducible h) {n : ℕ} (hn : 0 < n)
    (k : ℕ) (hk : k < n) {q : AdjoinRoot (h^n)}
    (hq : (AdjoinRoot.mk (h^n) h)^k * q = 0) : reduce h n hn q = 0 := by
  induction q using AdjoinRoot.induction_on with
  | ih q =>
    rw [← map_pow, ← map_mul, AdjoinRoot.mk_eq_zero] at hq
    rw [reduce_mk, AdjoinRoot.mk_eq_zero]
    obtain ⟨r, hr⟩ := hq
    have ht : h^k*q = h^k*(h^(n-k)*r) := by
      rw [← mul_assoc, ← pow_add, show k+(n-k)=n by omega, hr]
    exact ht |> (mul_left_cancel₀ (pow_ne_zero _ hh.ne_zero)) |>.symm ▸ dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega : n-k ≠ 0)) r

private theorem quot_nil {h : P} (n : ℕ) : (AdjoinRoot.mk (h^n) h)^n = 0 := by
  rw [← map_pow, AdjoinRoot.mk_eq_zero]

private theorem quo_finite {h : P} (hh : h.Monic) : Finite (AdjoinRoot h) := by
  letI := hh.finite_adjoinRoot
  exact Module.finite_of_finite (ZMod 2)

private theorem quo_char {h : P} [Nontrivial (AdjoinRoot h)] : CharP (AdjoinRoot h) 2 :=
  charP_of_injective_ringHom (AdjoinRoot.of h).injective 2

private theorem quo_relation {R : Type*} [CommRing R] [CharP R 2]
    (i : Fin 3) (f : P →+* R) (hf : f (modulus i) = 0) :
    let x := f X
    x^4 = if i=0 then x+1 else if i=1 then x^3+1 else x^3+x^2+x+1 := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  fin_cases i <;> simp [modulus] at hf ⊢ <;> grobner

private theorem root_nz {h : P} (hm : h.Monic) (hd : h.natDegree = 4) :
    AdjoinRoot.root h ≠ 0 :=
  AdjoinRoot.mk_ne_zero_of_natDegree_lt hm X_ne_zero (by rw [hd, natDegree_X]; decide)

private theorem elem_expansion {h : P} (hm : h.Monic) (hd : h.natDegree = 4)
    (z : AdjoinRoot h) :
    ∃ (a b c d : ZMod 2), z = AdjoinRoot.of h a +
      AdjoinRoot.of h b * AdjoinRoot.root h + AdjoinRoot.of h c * AdjoinRoot.root h^2 +
      AdjoinRoot.of h d * AdjoinRoot.root h^3 := by
  induction z using AdjoinRoot.induction_on with
  | ih z =>
    let r := z %ₘ h
    have he : AdjoinRoot.mk h z = AdjoinRoot.mk h r := by
      rw [AdjoinRoot.mk_eq_mk]
      exact ⟨z /ₘ h, by
        dsimp [r]
        rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]⟩
    have hrd : r.natDegree < 4 := by
      rw [← hd]
      exact natDegree_modByMonic_lt _ hm (by intro e; simp [e] at hd)
    refine ⟨r.coeff 0, r.coeff 1, r.coeff 2, r.coeff 3, ?_⟩
    change AdjoinRoot.mk h z = _
    rw [he]
    conv_lhs => rw [r.as_sum_range_C_mul_X_pow' hrd]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, AdjoinRoot.of,
      RingHom.comp_apply, AdjoinRoot.root, map_add, map_zero, map_mul, map_pow, pow_zero, pow_one,
      zero_add, mul_one]

private theorem omega_root {R : Type*} [CommRing R] [CharP R 2]
    (i : Fin 3) (f : P →+* R) (hf : f (modulus i) = 0) :
    (f (omegaPoly i))^2 = 1+f (omegaPoly i) := by
  have hx := quo_relation i f hf
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  fin_cases i <;> simp [omegaPoly] at hx ⊢ <;> grobner

private theorem loop_residue {R : Type*} [CommRing R] [CharP R 2]
    (i : Fin 3) (f : P →+* R) (hf : f (modulus i) = 0) :
    word (f X) (loopWord i) = 1 := by
  have hx := quo_relation i f hf
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
    Fin.zero_ne_one, Fin.reduceEq, if_true, if_false] at hx
  · exact checkedWord_0_5 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)
  · exact checkedWord_1_5 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)
  · exact checkedWord_2_5 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)

private theorem loop_odd (i : Fin 3) : Odd (loopWord i).length := by
  fin_cases i <;> decide

private theorem elementary_words {R : Type*} [CommRing R] [CharP R 2]
    (i : Fin 3) (f : P →+* R) (hf : f (modulus i) = 0) :
    (∀ j : Fin 4, ∃ w, matQ (f X) (f (omegaPoly i)) (word (f X) w) = U ((f X)^j.val)) ∧
    (∃ w, matQ (f X) (f (omegaPoly i)) (word (f X) w) = (S : Mat R)) := by
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hx := quo_relation i f hf
  constructor
  · intro j
    fin_cases i <;> fin_cases j
    · refine ⟨[0,0,0,1,0,1,2,1,0,1,0,2,0,1,2], ?_⟩
      rw [checkedWord_0_0 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,0,0,0,0,0,0,0,1,2,1,2,1], ?_⟩
      rw [checkedWord_0_1 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,1,2,1,2,1,0,2,1,2,0,2,1], ?_⟩
      rw [checkedWord_0_2 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,0,0,2,1,0,2,1,2,0,1,2,0], ?_⟩
      rw [checkedWord_0_3 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,0,1,2,0,2,1,2,1,2,0,2,1], ?_⟩
      rw [checkedWord_1_0 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,0,1,2,1,2,1,2,1,2,1,2,1], ?_⟩
      rw [checkedWord_1_1 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,2,0,1,0,2,1,0,2,0,2,0,1,2], ?_⟩
      rw [checkedWord_1_2 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[2,1,0,1,2], ?_⟩
      rw [checkedWord_1_3 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,0,1,0,1,0,1,2,1,0,1,0,1], ?_⟩
      rw [checkedWord_2_0 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,0,0,0,0,0,1,2,1,2,1,2,1], ?_⟩
      rw [checkedWord_2_1 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,2,1,0,2,0,2,1,2,1,0,1,2], ?_⟩
      rw [checkedWord_2_2 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,0,0,0,0,0,1,0,2,1,2,0,1], ?_⟩
      rw [checkedWord_2_3 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, U, omegaPoly] <;> simp at hx <;> grobner
  · fin_cases i
    · refine ⟨[0,0,0,0,0,0,2,0,1,0,2,0,1,0,2], ?_⟩
      rw [checkedWord_0_4 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, S, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,0,1,2,0,1,2,1,2,1,0,2,1], ?_⟩
      rw [checkedWord_1_4 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, S, omegaPoly] <;> simp at hx <;> grobner
    · refine ⟨[0,0,0,0,0,0,0,2,1,0,2,0,1,2,0], ?_⟩
      rw [checkedWord_2_4 _ (by simpa [add_comm, add_left_comm, add_assoc] using hx)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [matQ, S, omegaPoly] <;> simp at hx <;> grobner
private theorem split_map {R K : Type*} [CommRing R] [CommRing K] [CharP R 2] [CharP K 2]
    (f : R →+* K) (x t : R) (ht : t^2 = 1+t) (q : Quat R x) :
    matMap f (splitQ x t ht q) =
      matQ (f x) (f t) (quatMap f x q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matMap, splitQ, matQ, quatMap]

private def wordMonoid {R : Type*} [CommRing R] [CharP R 2] (x t : R) (ht : t^2 = 1+t) :
    Submonoid (MUnits R) where
  carrier := {g | ∃ w, (g : Mat R) = splitQ x t ht (word x w)}
  one_mem' := ⟨[], by simp [word]⟩
  mul_mem' := by
    rintro g q ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v++w, by rw [Units.val_mul, word_mul, map_mul, hv, hw]⟩

private def wordGroup {R : Type*} [CommRing R] [CharP R 2] [Finite R]
    (x t : R) (ht : t^2 = 1+t) : Subgroup (MUnits R) :=
  { wordMonoid x t ht with
    inv_mem' := by
      intro g hg
      have hp : 0 < orderOf g := orderOf_pos g
      have hh := (wordMonoid x t ht).pow_mem hg (orderOf g - 1)
      have e : g^(orderOf g - 1) = g⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel hp, pow_orderOf_eq_one]
      rwa [e] at hh }

private def wunit {R : Type*} [CommRing R] [CharP R 2] (x t : R) (ht : t^2 = 1+t)
    (hu : IsUnit (x+1)) (w : List (Fin 3)) : MUnits R :=
  Matrix.GeneralLinearGroup.mk'' (splitQ x t ht (word x w))
    (by rw [split_det, word_norm]; exact hu.pow _)

private theorem wunit_det {R : Type*} [CommRing R] [CharP R 2] {x t : R} {ht : t^2 = 1+t}
    (u : Rˣ) (hu : ↑u = x+1) (w : List (Fin 3)) :
    Matrix.GeneralLinearGroup.det (wunit x t ht (hu ▸ u.isUnit) w) = u^w.length := by
  apply Units.ext
  change (splitQ x t ht (word x w)).det = _
  rw [split_det, word_norm, Units.val_pow_eq_pow_val, hu]

private theorem wunit_mem {R : Type*} [CommRing R] [CharP R 2] [Finite R]
    {x t : R} {ht : t^2 = 1+t} (hu : IsUnit (x+1)) (w : List (Fin 3)) :
    wunit x t ht hu w ∈ wordGroup x t ht := ⟨w, rfl⟩

private theorem U_add {K : Type*} [CommRing K] (s t : K) : U (s+t) = U s * U t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem genSL {K : Type*} [Field K] [CharP K 2] (T : Set (Mat K))
    (hmul : ∀ ⦃a b : Mat K⦄, a ∈ T → b ∈ T → a*b ∈ T)
    (hs : (S : Mat K) ∈ T) (hu : ∀ a : K, U a ∈ T) :
    ∀ a : Mat K, a.det = 1 → a ∈ T := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hl (a : K) : L a ∈ T := by
    simpa [swap_conj, U, L] using hmul (hmul hs (hu a)) hs
  have hcase (a : Mat K) (hd : a.det = 1) (hn : a 1 0 ≠ 0) : a ∈ T := by
    let c := a 1 0
    let s := (a 0 0 - 1)/c
    let t := (a 1 1 - 1)/c
    have h1 : s*c = a 0 0 - 1 := div_mul_cancel₀ _ hn
    have h2 : c*t = a 1 1 - 1 := by rw [mul_comm]; exact div_mul_cancel₀ _ hn
    have H : a = U s * L c * U t := by
      rw [Matrix.det_fin_two] at hd
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, L, Matrix.mul_apply, Fin.sum_univ_two]
      · change _ = 1+s*c
        rw [h1]; ring
      · apply mul_left_cancel₀ hn
        change c * a 0 1 = c * ((1+s*c)*t+s)
        have hc : c*s = a 0 0 - 1 := by simpa [mul_comm] using h1
        linear_combination -hd - (a 0 0)*(h2) - hc - (c*t)*h1
      · rfl
      · change _ = c*t+1
        rw [h2]; ring
    rw [H]
    exact hmul (hmul (hu s) (hl c)) (hu t)
  intro a ha
  by_cases hn : a 1 0 = 0
  · have ha0 : a 0 0 ≠ 0 := by
      intro he
      simp [Matrix.det_fin_two, hn, he] at ha
    have had : (S*a).det = 1 := by
      rw [Matrix.det_mul, ha, mul_one]
      simp [S, Matrix.det_fin_two]
      grobner
    have hnon : (S*a : Mat K) 1 0 ≠ 0 := by
      simpa [S, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] using ha0
    simpa only [← mul_assoc, S_inv, one_mul] using hmul hs (hcase (S*a) had hnon)
  · exact hcase a ha hn

private theorem liftSL {R : Type*} [CommRing R] [CharP R 2] [Finite R] (i : Fin 3)
    [Fact (Irreducible (modulus i))] [CharP (AdjoinRoot (modulus i)) 2]
    (f : R →+* AdjoinRoot (modulus i)) {x t : R}
    (ht : t^2 = 1+t) (hu : IsUnit (x+1))
    (hx : f x = AdjoinRoot.root (modulus i))
    (hω : f t = AdjoinRoot.mk (modulus i) (omegaPoly i)) :
    ∀ g : MUnits (AdjoinRoot (modulus i)), (g : Mat (AdjoinRoot (modulus i))).det = 1 →
      ∃ w ∈ wordGroup x t ht, glMap f w = g := by
  let h := modulus i
  let T : Set (Mat (AdjoinRoot h)) := {a | ∃ w ∈ wordGroup x t ht, matMap f (w : Mat R) = a}
  have hm : ∀ ⦃a b : Mat (AdjoinRoot h)⦄, a ∈ T → b ∈ T → a*b ∈ T := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a*b, (wordGroup x t ht).mul_mem ha hb, map_mul (matMap f) _ _⟩
  have hlift (a : Mat (AdjoinRoot h))
      (ha : ∃ w, matQ (AdjoinRoot.root h) (AdjoinRoot.mk h (omegaPoly i))
        (word (AdjoinRoot.root h) w) = a) : a ∈ T := by
    obtain ⟨w, hw⟩ := ha
    refine ⟨wunit x t ht hu w, wunit_mem hu w, ?_⟩
    change matMap f (splitQ x t ht (word x w)) = a
    rwa [split_map, word_map, hx, hω]
  obtain ⟨he, hs⟩ := elementary_words i (AdjoinRoot.mk h) AdjoinRoot.mk_self
  have hS : (S : Mat (AdjoinRoot h)) ∈ T := hlift _ hs
  have hU (z : AdjoinRoot h) : U z ∈ T := by
    obtain ⟨a,b,c,d,rfl⟩ := elem_expansion (modulus_monic i) (modulus_deg i) z
    have hterm (j : Fin 4) (b : ZMod 2) :
        U (AdjoinRoot.of h b * (AdjoinRoot.root h)^j.val) ∈ T := by
      rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 from by decide) b with rfl|rfl
      · have hs2 := hm hS hS
        rw [S_inv] at hs2
        have hU0 : U (0 : AdjoinRoot h) = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> rfl
        simpa only [map_zero, zero_mul, hU0] using hs2
      · rw [map_one, one_mul]
        exact hlift _ (he j)
    have H := hm (hm (hm (hterm 0 a) (hterm 1 b)) (hterm 2 c)) (hterm 3 d)
    rw [← U_add, ← U_add, ← U_add] at H
    simpa only [show ((0 : Fin 4) : ℕ) = 0 by decide, show ((1 : Fin 4) : ℕ) = 1 by decide,
      show ((2 : Fin 4) : ℕ) = 2 by decide, show ((3 : Fin 4) : ℕ) = 3 by decide,
      pow_zero, pow_one, mul_one] using H
  intro g hg
  obtain ⟨w, hw, he⟩ := genSL T hm hS hU (g : Mat (AdjoinRoot h)) hg
  exact ⟨w, hw, Units.ext he⟩
private theorem linear_poly_ok {h r : P} (hh : Irreducible h) (hd : h.natDegree = 4)
    (hr : r ≠ 0) (hdr : r.natDegree < 4) : IsCoprime h r := by
  exact (hh.coprime_iff_not_dvd).2 fun he => by
    have := natDegree_le_of_dvd he hr
    omega

private theorem quo_unit {h r : P} (hh : Irreducible h) (hd : h.natDegree = 4)
    (hr : r ≠ 0) (hdr : r.natDegree < 4) (n : ℕ) : IsUnit (AdjoinRoot.mk (h^n) r) := by
  obtain ⟨a, b, hb⟩ := (linear_poly_ok hh hd hr hdr).pow_left (m := n)
  have he := congrArg (AdjoinRoot.mk (h^n)) hb
  simp only [map_add, map_mul, map_one, AdjoinRoot.mk_self, mul_zero, zero_add] at he
  exact ⟨⟨AdjoinRoot.mk (h^n) r, AdjoinRoot.mk (h^n) b, by rwa [mul_comm], he⟩, rfl⟩

private theorem quo_omega (i : Fin 3) {n : ℕ} (hn : 0 < n)
    [CharP (AdjoinRoot ((modulus i)^n)) 2] [CharP (AdjoinRoot (modulus i)) 2] :
    ∃ t : AdjoinRoot ((modulus i)^n), t^2 = 1+t ∧
      reduce (modulus i) n hn t = AdjoinRoot.mk (modulus i) (omegaPoly i) := by
  let h := modulus i
  let f := reduce h n hn
  let p := AdjoinRoot.mk (h^n) h
  let v := AdjoinRoot.mk (h^n) (omegaPoly i)
  let t := v^(2^(2*n))
  have hv := omega_root i (AdjoinRoot.mk h) AdjoinRoot.mk_self
  have hf : f (v^2+v+1) = 0 := by
    change f (v^2+v+1) = 0
    simp only [map_add, map_pow, map_one, f, v, reduce_mk, hv]
    change 1 + (AdjoinRoot.mk h) (omegaPoly i) + (AdjoinRoot.mk h) (omegaPoly i) + 1 = 0
    have hz (a : AdjoinRoot h) : a+a=0 := by
      rw [← two_mul, show (2 : AdjoinRoot h) = 0 from CharP.cast_eq_zero _ 2, zero_mul]
    rw [add_assoc (1 : AdjoinRoot h), hz, add_zero, hz]
  obtain ⟨c, hc⟩ := quot_dvd hn hf
  have hp : p^(2^(2*n)) = 0 := pow_eq_zero_of_le
    (le_trans (by omega : n ≤ 2*n) (Nat.lt_two_pow_self (n := 2*n)).le) (quot_nil n)
  have hh : (v^2+v+1)^(2^(2*n)) = 0 := by rw [hc, mul_pow, hp, zero_mul]
  rw [add_pow_char_pow _ _ 2, add_pow_char_pow _ _ 2, one_pow, pow_right_comm v 2] at hh
  refine ⟨t, ?_, ?_⟩
  · have htwo : (2 : AdjoinRoot (h^n)) = 0 := CharP.cast_eq_zero _ 2
    change t^2 = 1+t
    change t^2+t+1 = 0 at hh
    linear_combination hh - (t+1)*htwo
  · have he : (f v)^2 = 1+f v := hv
    have hfour : (f v)^4 = f v := calc
      (f v)^4 = ((f v)^2)^2 := by rw [← pow_mul]
      _ = (1+f v)^2 := by rw [he]
      _ = 1+(f v)^2 := by
        simpa only [pow_one, one_pow] using (add_pow_char_pow (1 : AdjoinRoot h) (f v) 2 (n := 1))
      _ = f v := by
        rw [he, ← add_assoc, one_add_one_eq_two,
          show (2 : AdjoinRoot h) = 0 from CharP.cast_eq_zero _ 2, zero_add]
    have hun (m : ℕ) : (f v)^(2^(2*m)) = f v := by
      induction m with
      | zero => simp
      | succ m ihm => rw [Nat.mul_succ, pow_add, pow_mul, ihm]; exact hfour
    change f (v^(2^(2*n))) = f v
    rw [map_pow, hun]

private theorem unit_two_power {R K : Type*} [CommRing R] [CommRing K] [CharP R 2]
    {f : R →+* K} {p : R} {n : ℕ} (hpn : p^n = 0)
    (hker : ∀ r : R, f r = 0 → p ∣ r) (u : Rˣ) (hu : Units.map f.toMonoidHom u = 1) :
    u^(2^n) = 1 := by
  have ht : f ((u : R)-1) = 0 := by
    rw [map_sub, map_one]
    exact sub_eq_zero.mpr (congrArg Units.val hu)
  obtain ⟨a, ha⟩ := hker _ ht
  have he : (u : R) = (p*a)+1 := sub_eq_iff_eq_add.mp ha
  apply Units.ext
  change (u : R)^(2^n) = 1
  rw [he, add_pow_char_pow _ _ 2, mul_pow, pow_eq_zero_of_le (Nat.lt_two_pow_self (n := n)).le hpn,
    zero_mul, one_pow, zero_add]

private theorem odd_kernel_power {R K : Type*} [CommRing R] [CommRing K] [CharP R 2]
    {f : R →+* K} {p : R} {n : ℕ} (hpn : p^n = 0)
    (hker : ∀ r : R, f r = 0 → p ∣ r) (u : Rˣ) {d k : ℕ} (hd : Odd d)
    (hud : Units.map f.toMonoidHom (u^d) = 1) (huk : Units.map f.toMonoidHom (u^k) = 1) :
    ∃ j : ℤ, (u^d)^j = u^k := by
  let v := Units.map f.toMonoidHom u
  let m := orderOf v
  have hdm : m ∣ d := orderOf_dvd_iff_pow_eq_one.mpr (by simpa [v] using hud)
  have hkm : m ∣ k := orderOf_dvd_iff_pow_eq_one.mpr (by simpa [v] using huk)
  obtain ⟨s, rfl⟩ := hdm
  obtain ⟨j, rfl⟩ := hkm
  let q := u^m
  have hq : Units.map f.toMonoidHom q = 1 := by simpa [q, m, v] using pow_orderOf_eq_one v
  have hq2 := unit_two_power hpn hker q hq
  have hs : Odd s := (Nat.odd_mul.mp hd).2
  have hcop : (Nat.card (Subgroup.zpowers q)).Coprime s := by
    rw [Nat.card_zpowers]
    exact (hs.coprime_two_left.pow_left n).coprime_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr hq2)
  obtain ⟨a, ha⟩ := (powCoprime hcop).surjective
    ⟨q^j, (Subgroup.zpowers q).pow_mem (Subgroup.mem_zpowers q) j⟩
  obtain ⟨t, ht⟩ := a.property
  have he : (a.val)^s = q^j := congrArg Subtype.val ha
  refine ⟨t, ?_⟩
  rw [pow_mul, pow_mul]
  change (q^s)^t = q^j
  rw [← he, ← ht]
  simpa only [zpow_natCast] using zpow_comm q (s : ℤ) t

private theorem det_map {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (g : MUnits R) : Matrix.GeneralLinearGroup.det (glMap f g) =
      Units.map f.toMonoidHom (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  change (matMap f (g : Mat R)).det = f (g : Mat R).det
  exact (RingHom.map_det _ _).symm

private theorem odd_trace {h : P} (hh : Irreducible h) (hdh : h.natDegree = 4) {n : ℕ}
    (hn : 1 < n) (d : ℕ) (hd : Odd d) (B : Mat (AdjoinRoot (h^n)))
    (he : (1 + AdjoinRoot.mk (h^n) h • B).det = AdjoinRoot.mk (h^n) ((X+1)^d)) :
    (matMap (reduce h n (by omega)) B).trace ≠ 0 := by
  let p := AdjoinRoot.mk (h^n) h
  let f := reduce h n (by omega)
  intro hfalse
  have hb : f B.trace = 0 := by
    simpa [matMap, Matrix.trace, Fin.sum_univ_two, f] using hfalse
  obtain ⟨r, hr⟩ := quot_dvd (by omega : 0 < n) hb
  change B.trace = p*r at hr
  have hq : AdjoinRoot.mk (h^n) ((X+1)^d-1) = p^2*(r+B.det) := by
    rw [map_sub, map_one, ← he, det_expansion, hr]
    change 1 + p * (p*r) + p^2*B.det - 1 = p^2*(r+B.det)
    ring
  obtain ⟨s, hs⟩ := (Ideal.Quotient.mk_surjective (I := Ideal.span {h^n}) :
    Function.Surjective (AdjoinRoot.mk (h^n))) (r+B.det)
  change AdjoinRoot.mk (h^n) s = r+B.det at hs
  rw [← hs, ← map_pow, ← map_mul, AdjoinRoot.mk_eq_mk] at hq
  have hdiv : h^2 ∣ (X+1)^d-1 := by
    have h1 : h^2 ∣ ((X+1)^d-1)-h^2*s := (pow_dvd_pow h (by omega : 2 ≤ n)).trans hq
    simpa only [sub_add_cancel] using dvd_add h1 (dvd_mul_right (h^2) s)
  have hder := pow_sub_one_dvd_derivative_of_pow_dvd hdiv
  have hodd : (d : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add, Nat.cast_one]
  rw [show 2-1 = 1 by decide, pow_one, derivative_sub, derivative_one, sub_zero,
    ← C_1, derivative_X_add_C_pow, hodd, C_1, one_mul] at hder
  have hlin := hh.prime.dvd_of_dvd_pow hder
  have hab : (X+1 : P).natDegree = 1 := by compute_degree!
  have hne : (X+1 : P) ≠ 0 := by intro e; simp [e] at hab
  have hbad := natDegree_le_of_dvd hlin hne
  omega
private theorem contains_det_one {R K : Type*} [CommRing R] [Field K] [CharP R 2]
    {f : R →+* K} {p : R} {n : ℕ} {G : Subgroup (MUnits R)}
    (hpn : p^n = 0) (hker : ∀ r : R, f r = 0 → p ∣ r)
    (hSL : ∀ g : MUnits K, (g : Mat K).det = 1 → ∃ w ∈ G, glMap f w = g)
    (hcontains : ∀ g : MUnits R, Matrix.GeneralLinearGroup.det g = 1 → glMap f g = 1 → g ∈ G)
    (lam : Rˣ) (hdet : ∀ g ∈ G, ∃ k : ℕ, Matrix.GeneralLinearGroup.det g = lam^k)
    (w0 : MUnits R) (hw0 : w0 ∈ G) (hw0f : glMap f w0 = 1)
    {d : ℕ} (hd : Odd d) (hw0d : Matrix.GeneralLinearGroup.det w0 = lam^d)
    (g : MUnits R) (hg : Matrix.GeneralLinearGroup.det g = 1) : g ∈ G := by
  have hgd : Matrix.GeneralLinearGroup.det (glMap f g) = 1 := by simp [det_map, hg]
  obtain ⟨w, hw, hwf⟩ := hSL (glMap f g) (congrArg Units.val hgd)
  obtain ⟨k, hkd⟩ := hdet w hw
  have hfd : Units.map f.toMonoidHom (lam^d) = 1 := by rw [← hw0d, ← det_map, hw0f, map_one]
  have hfk : Units.map f.toMonoidHom (lam^k) = 1 := by rw [← hkd, ← det_map, hwf, hgd]
  obtain ⟨j, hj⟩ := odd_kernel_power hpn hker lam hd hfd hfk
  let a := w * (w0^j)⁻¹
  have ha : a ∈ G := G.mul_mem hw (G.inv_mem (G.zpow_mem hw0 j))
  have had : Matrix.GeneralLinearGroup.det a = 1 := by simp [a, hw0d, hkd, hj]
  have haf : glMap f a = glMap f g := by simp [a, hw0f, hwf]
  have hb : g*a⁻¹ ∈ G := hcontains _ (by simp [hg, had]) (by simp [haf])
  simpa using G.mul_mem hb ha

private theorem word_at_zero {R : Type*} [CommRing R] (w : List (Fin 3)) :
    (word (0 : R) w).re = 1 ∧ (word (0 : R) w).imI = 0 := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    change ((gamma (0 : R) i) * word 0 w).re = 1 ∧
      ((gamma (0 : R) i) * word 0 w).imI = 0
    simp [gamma, ih.1, ih.2]

private theorem X_conditions (w : List (Fin 3)) :
    X ∣ (word (X : P) w).re-1 ∧ X ∣ (word (X : P) w).imI := by
  have hw := word_map (evalRingHom (0 : ZMod 2)) (X : P) w
  have h1 := congrArg QuaternionAlgebra.re hw
  have h2 := congrArg QuaternionAlgebra.imI hw
  have he := word_at_zero (R := ZMod 2) w
  rw [X_dvd_iff, X_dvd_iff]
  change Polynomial.eval 0 (word (X : P) w).re = (word ((evalRingHom (0 : ZMod 2)) X) w).re at h1
  change Polynomial.eval 0 (word (X : P) w).imI = (word ((evalRingHom (0 : ZMod 2)) X) w).imI at h2
  rw [coe_evalRingHom, eval_X, he.1, ← coeff_zero_eq_eval_zero] at h1
  rw [coe_evalRingHom, eval_X, he.2, ← coeff_zero_eq_eval_zero] at h2
  have ha := h1
  have hb := h2
  exact ⟨by simp [coeff_sub, ha], hb⟩

private theorem word_lift (i : Fin 3) (hh : Irreducible (modulus i))
    (n : ℕ) (hn : 0 < n) (v : Quat P (X : P)) (r : ℕ)
    (hv : (modulus i)^n ∣ normQ v - (X+1)^r) :
    ∃ w : List (Fin 3), quatMap (AdjoinRoot.mk ((modulus i)^n)) X (word X w) =
      quatMap (AdjoinRoot.mk ((modulus i)^n)) X v := by
  classical
  let h := modulus i
  let R := AdjoinRoot (h^n)
  let K := AdjoinRoot h
  letI : Fact (Irreducible h) := ⟨hh⟩
  letI : Field K := AdjoinRoot.instField
  haveI : Nontrivial R := AdjoinRoot.nontrivial (h^n) (by
    rw [degree_eq_natDegree (pow_ne_zero n hh.ne_zero), natDegree_pow, modulus_deg]
    exact_mod_cast (show n*4 ≠ 0 by omega))
  letI : CharP R 2 := quo_char
  letI : CharP K 2 := quo_char
  haveI : Finite R := quo_finite ((modulus_monic i).pow n)
  haveI : Finite K := quo_finite (modulus_monic i)
  let f := reduce h n hn
  let p := AdjoinRoot.mk (h^n) h
  let M := AdjoinRoot.mk (h^n)
  let x := M X
  have hpn : p^n = 0 := quot_nil n
  have hp : f p = 0 := AdjoinRoot.mk_self
  have hker (a : R) (ha : f a = 0) : p ∣ a := quot_dvd hn ha
  have hcancel (k : ℕ) (hk : k < n) (a : R) (ha : p^k*a = 0) : f a = 0 :=
    quo_cancel hh hn k hk ha
  obtain ⟨t, ht, hω⟩ := quo_omega i hn
  have hxunit : IsUnit x := quo_unit hh (modulus_deg i) X_ne_zero (by simp) n
  have hunit : IsUnit (x+1) := by
    have hdeg : (X+1 : P).natDegree = 1 := by compute_degree!
    have hne : (X+1 : P) ≠ 0 := by intro e; simp [e] at hdeg
    have he := quo_unit hh (modulus_deg i) hne (by omega) n
    rwa [map_add, map_one] at he
  let lam := hunit.unit
  have hlam : ↑lam = x+1 := hunit.unit_spec
  let G := wordGroup x t ht
  have hSL : ∀ g : MUnits K, (g : Mat K).det = 1 → ∃ w ∈ G, glMap f w = g :=
    liftSL i f ht hunit rfl hω
  let w0 := wunit x t ht hunit (loopWord i)
  have hw0 : w0 ∈ G := wunit_mem hunit _
  have hw0f : glMap f w0 = 1 := by
    apply Units.ext
    change matMap f (splitQ x t ht (word x (loopWord i))) = 1
    rw [split_map, word_map]
    have hh0 := loop_residue i (AdjoinRoot.mk h) AdjoinRoot.mk_self
    change matQ (AdjoinRoot.mk h X) (f t) (word (AdjoinRoot.mk h X) (loopWord i)) = 1
    rw [hh0]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [matQ]
  have hw0d : Matrix.GeneralLinearGroup.det w0 = lam^(loopWord i).length := wunit_det lam hlam _
  have hbig : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
    refine ⟨AdjoinRoot.root h, root_nz (modulus_monic i) (modulus_deg i), ?_⟩
    intro he
    have he' : AdjoinRoot.mk h (X-1) = 0 := by
      rw [map_sub, map_one]
      exact sub_eq_zero.mpr he
    have hd : (X-1 : P).natDegree = 1 := by compute_degree!
    have hn : (X-1 : P) ≠ 0 := by intro e; simp [e] at hd
    exact (AdjoinRoot.mk_ne_zero_of_natDegree_lt (modulus_monic i) hn
      (by rw [hd, modulus_deg]; decide)) he'
  have hcontains (g : MUnits R) (hg : Matrix.GeneralLinearGroup.det g = 1)
      (hgf : glMap f g = 1) : g ∈ G := by
    by_cases hn1 : n = 1
    · have hp0 : p = 0 := by simpa [hn1] using hpn
      have hz : matMap f ((g : Mat R)-1) = 0 := by
        rw [map_sub, map_one, sub_eq_zero]
        exact congrArg Units.val hgf
      obtain ⟨a, ha⟩ := matrix_dvd hker hz
      have hgg : g = 1 := Units.ext (by simpa [hp0, sub_eq_zero] using ha)
      exact hgg ▸ G.one_mem
    · have hz : matMap f ((w0 : Mat R)-1) = 0 := by
        rw [map_sub, map_one, sub_eq_zero]
        exact congrArg Units.val hw0f
      obtain ⟨B, hB⟩ := matrix_dvd hker hz
      have hB' : (w0 : Mat R) = 1+p • B := by simpa [add_comm] using sub_eq_iff_eq_add.mp hB
      have hvB : (matMap f B).trace ≠ 0 :=
        odd_trace hh (modulus_deg i) (by omega) (loopWord i).length (loop_odd i) B (by
          have H := congrArg Units.val hw0d
          change (w0 : Mat R).det = (lam : R)^(loopWord i).length at H
          rwa [hB', hlam, ← map_one M, ← map_add, ← map_pow] at H)
      exact contain_kernel hn hp hpn hker hcancel
        (all_layers hp hSL hbig hw0 hB' hvB) g hg hgf
  have hdet (g : MUnits R) (hg : g ∈ G) : ∃ k, Matrix.GeneralLinearGroup.det g = lam^k := by
    obtain ⟨w, hw⟩ := hg
    have he : g = wunit x t ht hunit w := Units.ext hw
    exact ⟨w.length, he ▸ wunit_det lam hlam w⟩
  let goalQ := quatMap M X v
  have hnorm : normQ goalQ = (x+1)^r := by
    have he := (AdjoinRoot.mk_eq_mk (f := h^n)).2 hv
    dsimp [goalQ, x]
    rwa [norm_map, ← map_one M, ← map_add, ← map_pow]
  let g := Matrix.GeneralLinearGroup.mk'' (splitQ x t ht goalQ)
    (by rw [split_det, hnorm]; exact hunit.pow r)
  let a := wunit x t ht hunit (List.replicate r (0 : Fin 3))
  have ha : a ∈ G := wunit_mem hunit _
  have had : Matrix.GeneralLinearGroup.det a = lam^r := by
    simpa [a] using wunit_det (ht := ht) lam hlam (List.replicate r (0 : Fin 3))
  have hgd : Matrix.GeneralLinearGroup.det g = lam^r := by
    apply Units.ext
    change (splitQ x t ht goalQ).det = _
    rw [split_det, hnorm, Units.val_pow_eq_pow_val, hlam]
  have hd : Matrix.GeneralLinearGroup.det (g*a⁻¹) = 1 := by simp [had, hgd]
  have heg := contains_det_one hpn hker hSL hcontains lam hdet w0 hw0 hw0f (loop_odd i) hw0d _ hd
  have hg : g ∈ G := by simpa using G.mul_mem heg ha
  obtain ⟨w, hw⟩ := hg
  refine ⟨w, ?_⟩
  apply (split_bij ht hxunit).1
  change splitQ x t ht (quatMap M X (word X w)) = (g : Mat R)
  rw [word_map, ← hw]

private theorem answer :
    ∀ (h : P), Irreducible h → h.natDegree = 4 →
    ∀ (r l : ℕ) (a b c d : P), h ^ l ∣ Q a b c d - (Polynomial.X + 1) ^ r →
    ∃ (A B C D : P) (r' : ℕ), Q A B C D = (Polynomial.X + 1) ^ r' ∧
      Polynomial.X ∣ A - 1 ∧ Polynomial.X ∣ B ∧
      h ^ l ∣ A - a ∧ h ^ l ∣ B - b ∧ h ^ l ∣ C - c ∧ h ^ l ∣ D - d := by
  intro h hh hd r l a b c d hwalk
  by_cases hl : l = 0
  · subst l
    exact ⟨1,0,0,0,0,by simp [Q],by simp,by simp,by simp,by simp,by simp,by simp⟩
  obtain ⟨i, rfl⟩ := moduli_exhaust hh hd
  let v : Quat P (X : P) := ⟨a,b,c,d⟩
  have hnorm : normQ v = Q a b c d := by rw [norm_formula]; simp [Q, v]
  obtain ⟨w, hw⟩ := word_lift i hh l (Nat.pos_of_ne_zero hl) v r (hnorm ▸ hwalk)
  let z := word (X : P) w
  have hz : Q z.re z.imI z.imJ z.imK = (X+1)^w.length := by
    rw [← word_norm]
    rw [norm_formula]
    simp only [Q, z]
  obtain ⟨h0,h1⟩ := X_conditions w
  refine ⟨z.re,z.imI,z.imJ,z.imK,w.length,hz,h0,h1,?_,?_,?_,?_⟩
  · exact AdjoinRoot.mk_eq_mk.mp (congrArg QuaternionAlgebra.re hw)
  · exact AdjoinRoot.mk_eq_mk.mp (congrArg QuaternionAlgebra.imI hw)
  · exact AdjoinRoot.mk_eq_mk.mp (congrArg QuaternionAlgebra.imJ hw)
  · exact AdjoinRoot.mk_eq_mk.mp (congrArg QuaternionAlgebra.imK hw)

end
end OMA.S_mo_296160

theorem OMA.solution : type_of% @OMA.S_mo_296160.main :=
  OMA.S_mo_296160.answer
