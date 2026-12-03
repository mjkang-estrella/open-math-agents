import OMAStatements.S_mo_40465

namespace OMA.BandSigns

open OMA.S_mo_40465 Finset Matrix Polynomial

private theorem nextPrev (n : ℕ) (S : Finset ℕ) (i : ℕ) : prevSign n S (i+1)=nextSign n S i := by simp [prevSign]

private theorem windows {n : ℕ} (S : Finset ℕ) (i : Fin n) :
    let M := path n S
    M i.castSucc i.castSucc=sign (prevSign n S i)+sign (nextSign n S i) ∧
    M i.castSucc i.succ= -sign (nextSign n S i) ∧ M i.succ i.castSucc= -sign (nextSign n S i) ∧
    M i.succ i.succ=sign (prevSign n S (i.val+1))+sign (nextSign n S (i.val+1)) := by
  have ne : i.castSucc≠i.succ := by intro h; have := congrArg Fin.val h; simp at this
  simp [path,ne,Ne.symm ne,Fin.val_succ,Fin.val_castSucc] <;> omega

private theorem off {n} (S : Finset ℕ) {i j : Fin (n+1)} (h : i.val+1 < j.val ∨ j.val+1 < i.val) :
    path n S i j=0 := by
  have ne : i≠j := by rintro rfl; omega
  simp [path,ne,show ¬i.val+1=j.val by omega,show ¬j.val+1=i.val by omega]

private theorem acceptPath {n} (hn : 0<n) (S : Finset ℕ) : accepts (path n S) := by
  refine ⟨hn,fun _ _ h => off S h,fun i => (prevSign n S i,nextSign n S i),?_,?_,?_⟩
  · simp [prevSign]
  · simp [nextSign]
  · intro i; exact ⟨(nextPrev n S i).symm,windows S i⟩

private theorem accepted {n} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) :
    accepts M ↔ 0<n ∧ M∈family n := by
  constructor
  · rintro ⟨hn,band,q,first,last,step⟩
    let S := (range n).filter (fun k => if h:k<n then (q (Fin.castSucc (⟨k,h⟩ : Fin n))).2=true else False)
    have sub : S⊆range n := filter_subset _ _
    have R (i : Fin (n+1)) : (q i).2=nextSign n S i := by
      by_cases h : i.val<n
      · cases e : (q i).2 <;> simp [nextSign,S,h,e]
      · have e : i=Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
        subst i; simp [nextSign,last]
    have L (i : Fin (n+1)) : (q i).1=prevSign n S i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [prevSign] using first
      · rw [←(step j).1,R]; exact (nextPrev n S j).symm
    have same (i : Fin n) :
        M i.castSucc i.castSucc=path n S i.castSucc i.castSucc ∧
        M i.castSucc i.succ=path n S i.castSucc i.succ ∧ M i.succ i.castSucc=path n S i.succ i.castSucc ∧
        M i.succ i.succ=path n S i.succ i.succ := by
      have hp := (step i).2
      simp only [L,R] at hp
      have hw := windows S i
      exact ⟨hp.1.trans hw.1.symm,hp.2.1.trans hw.2.1.symm,hp.2.2.1.trans hw.2.2.1.symm,hp.2.2.2.trans hw.2.2.2.symm⟩
    refine ⟨hn,mem_image.mpr ⟨S,mem_powerset.mpr sub,?_⟩⟩
    ext i j
    by_cases ij : i=j
    · subst j
      by_cases hi : i.val<n
      · exact (same ⟨i.val,hi⟩).1.symm
      · let k : Fin n := ⟨n-1,by omega⟩
        have ik : i=k.succ := Fin.ext (by have := i.isLt; simp [k]; omega)
        rw [ik]; exact (same k).2.2.2.symm
    · by_cases inc : i.val+1=j.val
      · let k : Fin n := ⟨i.val,by have := j.isLt; omega⟩
        have jk : j=k.succ := Fin.ext inc.symm
        rw [jk]; exact (same k).2.1.symm
      · by_cases dec : j.val+1=i.val
        · let k : Fin n := ⟨j.val,by have := i.isLt; omega⟩
          have ik : i=k.succ := Fin.ext dec.symm
          rw [ik]; exact (same k).2.2.1.symm
        · have neq : i.val≠j.val := fun h => ij (Fin.ext h)
          have far : i.val+1 < j.val ∨ j.val+1 < i.val := by omega
          rw [off S far,band i j far]
  · rintro ⟨hn,h⟩; obtain ⟨S,_,rfl⟩ := mem_image.mp h; exact acceptPath hn S

private theorem inject {n} {S T : Finset ℕ} (hs : S⊆range n) (ht : T⊆range n)
    (h : path n S=path n T) : S=T := by
  ext k; by_cases hk : k<n
  · let i : Fin n := ⟨k,hk⟩
    have eq := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ => A i.castSucc i.succ) h
    change path n S i.castSucc i.succ=path n T i.castSucc i.succ at eq
    rw [(windows S i).2.1,(windows T i).2.1] at eq
    by_cases s : k∈S <;> by_cases t : k∈T <;> simp_all [i,nextSign,sign] <;> norm_num at eq
  · exact iff_of_false (fun h => hk (mem_range.mp (hs h))) (fun h => hk (mem_range.mp (ht h)))


private abbrev Vec (n : ℕ) := Fin (n+1) → ℚ
private def y (n : ℕ) : ℕ → Vec n →ₗ[ℚ] ℚ
  | 0 => 0
  | i+1 => if h:i<n+1 then LinearMap.proj ⟨i,h⟩ else 0
private def wt (n : ℕ) (S : Finset ℕ) : ℕ → ℚ
  | 0 => 1
  | i+1 => sign (nextSign n S i)
private def flux (n : ℕ) (S : Finset ℕ) (i : ℕ) := wt n S i • (y n (i+1)-y n i)
private def lap (n : ℕ) (S : Finset ℕ) : Vec n →ₗ[ℚ] Vec n :=
  LinearMap.pi (fun i => flux n S i.val-flux n S (i.val+1))

private theorem wprev n S i : wt n S i=sign (prevSign n S i) := by cases i <;> simp [wt,prevSign,sign]
private theorem wsquare n S i : wt n S i*wt n S i=1 := by
  cases i with
  | zero => simp [wt]
  | succ i => simp only [wt,sign]; split <;> norm_num

private theorem singleY {n} (j : Fin (n+1)) (k : ℕ) :
    y n k (Pi.single j 1) = if k=j.val+1 then 1 else 0 := by
  cases k with
  | zero => simp [y]
  | succ k =>
    by_cases h : k<n+1
    · simp [y,h,Pi.single_apply,Fin.ext_iff,eq_comm]
    · simp [y,h,show k≠j.val by have := j.isLt; omega]

private theorem matLap (n : ℕ) (S : Finset ℕ) : LinearMap.toMatrix' (lap n S)=path n S := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [lap,LinearMap.pi_apply,LinearMap.sub_apply,flux,LinearMap.smul_apply,smul_eq_mul,singleY,
    Nat.add_right_cancel_iff]
  by_cases eq : i=j
  · subst j; simp [path,wprev,nextPrev]
  · have ne : i.val≠j.val := fun h => eq (Fin.ext h)
    by_cases a : i.val+1=j.val
    · have b : i.val≠j.val+1 := by omega
      simp [path,eq,a,ne,b,wt]
    · by_cases b : j.val+1=i.val
      · have w : wt n S i.val=sign (nextSign n S j.val) := by rw [←b]; rfl
        simp [path,eq,a,b,ne,w]
      · simp [path,eq,a,b,ne,Ne.symm b]

private def weightSum (n : ℕ) (S : Finset ℕ) (k : ℕ) := ∑ j ∈ range k, wt n S j
private def v (n : ℕ) (S : Finset ℕ) : Vec n := fun i => weightSum n S (i.val+1)
private theorem prefixStep n S k : weightSum n S (k+1)=weightSum n S k+wt n S k := sum_range_succ _ _

private theorem solutionShape {n S} {x : Vec n} (hx : x∈(lap n S).ker) :
    ∃ c : ℚ, x=c • v n S ∧ c*weightSum n S (n+2)=0 := by
  let c := flux n S 0 x
  have equalF (k : ℕ) (hk : k≤n+1) : flux n S k x=c := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have z := congrFun (LinearMap.mem_ker.mp hx) (⟨k,by omega⟩ : Fin (n+1))
      change flux n S k x-flux n S (k+1) x=0 at z
      rw [←ih (by omega)]; linarith
  have sol (k : ℕ) (hk : k≤n+2) : y n k x=c*weightSum n S k := by
    induction k with
    | zero => simp [y,weightSum]
    | succ k ih =>
      have h:=equalF k (by omega)
      change wt n S k*(y n (k+1) x-y n k x)=c at h
      have hh := congrArg (fun t : ℚ => wt n S k*t) h
      change wt n S k*(wt n S k*(y n (k+1) x-y n k x))=wt n S k*c at hh; rw [←mul_assoc,wsquare,one_mul] at hh
      rw [prefixStep]; rw [ih (by omega)] at hh; linarith
  refine ⟨c,?_,?_⟩
  · funext i; have h:=sol (i.val+1) (by have := i.isLt; omega)
    simpa [y,i.isLt,v] using h
  · have h:=sol (n+2) le_rfl
    simpa [y] using h.symm

private theorem vKer {n S} (hz : weightSum n S (n+2)=0) : v n S∈(lap n S).ker := by
  have val (k : ℕ) (hk : k≤n+2) : y n k (v n S)=weightSum n S k := by
    cases k with
    | zero => simp [weightSum,y]
    | succ k =>
      by_cases h : k<n+1
      · simp [y,h,v]
      · have e : k=n+1 := by omega
        subst k; simp [y,hz]
  have one (k : ℕ) (hk : k≤n+1) : flux n S k (v n S)=1 := by
    change wt n S k*(y n (k+1) (v n S)-y n k (v n S))=1
    rw [val _ (by omega),val _ (by omega),prefixStep,add_sub_cancel_left,wsquare]
  apply LinearMap.mem_ker.mpr; funext i
  change flux n S i.val (v n S)-flux n S (i.val+1) (v n S)=0
  rw [one _ (by have := i.isLt; omega),one _ (by have := i.isLt; omega),sub_self]

private theorem nullity (n : ℕ) (S : Finset ℕ) : n+1-(path n S).rank =
    if weightSum n S (n+2)=0 then 1 else 0 := by
  have rk := (lap n S).finrank_range_add_finrank_ker
  have id : (path n S).mulVecLin=lap n S := by rw [←matLap,←Matrix.toLin'_apply',Matrix.toLin'_toMatrix']
  have rk' : Module.finrank ℚ (lap n S).range + Module.finrank ℚ (lap n S).ker = n+1 :=
    rk.trans (by simp [Vec])
  clear rk
  rw [Matrix.rank,id,show n+1-Module.finrank ℚ (lap n S).range=Module.finrank ℚ (lap n S).ker by omega]
  split_ifs with hz
  · have vk : v n S≠0 := by
      intro h; have := congrFun h 0
      norm_num [v,weightSum,wt] at this
    have eq : (lap n S).ker=ℚ ∙ v n S := by
      apply le_antisymm
      · intro x hx; obtain ⟨c,h,_⟩ := solutionShape hx
        exact Submodule.mem_span_singleton.mpr ⟨c,h.symm⟩
      · exact (Submodule.span_singleton_le_iff_mem ..).mpr (vKer hz)
    rw [eq,finrank_span_singleton vk]
  · have eq : (lap n S).ker=⊥ := by
      apply le_antisymm _ bot_le; intro x hx
      obtain ⟨c,eq,prod⟩ := solutionShape hx
      rw [(mul_eq_zero.mp prod).resolve_right hz,zero_smul] at eq; simpa using eq
    simp [eq]


private theorem weightTotal (n : ℕ) (S : Finset ℕ) (hS : S⊆range n) :
    weightSum n S (n+2)=2*(S.card:ℚ)-n := by
  unfold weightSum
  rw [sum_range_succ' _ (n+1),sum_range_succ]
  simp only [wt]
  have term (i : ℕ) (hi : i∈range n) : sign (nextSign n S i)=(if i∈S then (2:ℚ) else 0)-1 := by
    by_cases h : i∈S <;> simp [sign,nextSign,mem_range.mp hi,h] <;> norm_num
  rw [sum_congr rfl term,sum_sub_distrib,sum_ite_mem,inter_eq_right.mpr hS]
  simp [nextSign,sign]; ring

private theorem coeffSum (n : ℕ) (hn : n≠0) : coeff n =
    ((range n).powerset.filter (fun S => 2*S.card=n)).card := by
  classical
  unfold OMA.S_mo_40465.coeff family; rw [if_neg hn,sum_image (fun S hS T hT eq => inject (mem_powerset.mp hS) (mem_powerset.mp hT) eq)]
  apply Eq.trans _ (by simpa only [Nat.cast_id] using (sum_boole (R:=ℕ) (fun S : Finset ℕ => 2*S.card=n) (range n).powerset))
  apply sum_congr rfl; intro S hS
  rw [nullity,weightTotal _ _ (mem_powerset.mp hS)]
  congr 1
  exact propext (by rw [sub_eq_zero]; norm_cast)

private theorem coeffEven (k : ℕ) (hk : k≠0) : coeff (2*k)=k.centralBinom := by
  rw [coeffSum _ (by omega)]
  have eq : ((range (2*k)).powerset.filter (fun S => 2*S.card=2*k))=(range (2*k)).powersetCard k := by
    ext S; simp only [mem_filter,mem_powerset,mem_powersetCard]; exact and_congr_right (fun _ => by omega)
  rw [eq,card_powersetCard,card_range]; rfl

private theorem coeffOdd (k : ℕ) : coeff (2*k+1)=0 := by
  rw [coeffSum _ (by omega)]; simp [show ∀ S : Finset ℕ, ¬2*S.card=2*k+1 from fun S => by omega]

private theorem binom (k : ℕ) : Ring.choose (-1/2:ℝ) k*(-4)^k=k.centralBinom := by
  induction k with
  | zero => norm_num [Nat.centralBinom]
  | succ k ih =>
    have chooseStep := Ring.choose_smul_choose (-1/2:ℝ) (n:=k+1) (k:=k) (by omega)
    simp [Nat.choose_succ_self_right,nsmul_eq_mul] at chooseStep
    have natrec : ((k:ℝ)+1)*((k+1).centralBinom:ℝ)=2*(2*(k:ℝ)+1)*(k.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    apply (mul_left_cancel₀ (by positivity : (k:ℝ)+1≠0))
    rw [←mul_assoc,pow_succ,natrec]
    linear_combination (-4)*(-4:ℝ)^k*chooseStep + (2*(2*(k:ℝ)+1))*ih

private theorem centralSum {x : ℝ} (hx : |x|<1/2) :
    HasSum (fun k : ℕ => (k.centralBinom:ℝ)*(x^2)^k) (Real.sqrt (1-4*x^2))⁻¹ := by
  have h : |(-4:ℝ)*x^2|<1 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
    rw [abs_mul,abs_of_nonneg (a:=x^2) (sq_nonneg _)]; norm_num
    nlinarith [mul_pos (by linarith : 0<1/2-x) (by linarith : 0<1/2+x)]
  have ball : (-4:ℝ)*x^2 ∈ Metric.eball 0 1 := by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal,Metric.mem_ball,Real.dist_eq,sub_zero]; exact h
  have series := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:= -1/2)).hasSum ball
  have pos : 0≤1-4*x^2 := by linarith [(abs_lt.mp h).1]
  have f : (1+(-4)*x^2:ℝ)^(-1/2:ℝ)=(Real.sqrt (1-4*x^2))⁻¹ := by
    rw [show (-1/2:ℝ)= -(1/2:ℝ) by norm_num,Real.rpow_neg (by linarith),←Real.sqrt_eq_rpow]
    congr 2; ring
  simp only [zero_add,f] at series
  apply series.congr_fun
  intro k; rw [binomialSeries_apply]; simp only [List.ofFn_const,List.prod_replicate,smul_eq_mul,mul_pow,←mul_assoc,binom]

private theorem gen {x : ℝ} (hx : |x|<1/2) : HasSum (fun n => (coeff n:ℝ)*x^(n+1)) (value x) := by
  have h := ((centralSum hx).sub (hasSum_ite_eq 0 (1:ℝ))).mul_left x
  apply (Function.Injective.hasSum_iff (g:=fun k : ℕ => 2*k) (fun a b h => by dsimp at h; omega) ?_).mp
  · change HasSum (fun k : ℕ => (coeff (2*k):ℝ)*x^(2*k+1)) _
    apply h.congr_fun; intro k; by_cases hk : k=0
    · subst k; simp [OMA.S_mo_40465.coeff,Nat.centralBinom]
    · simp only [Pi.sub_apply,if_neg hk,sub_zero,coeffEven k hk,pow_succ,pow_mul]; ring
  · intro n hn
    have odd : n=2*(n/2)+1 := by
      by_contra eq; exact hn ⟨n/2,by dsimp; omega⟩
    rw [odd,coeffOdd]; simp


private theorem algebraic {x : ℝ} (hx : |x|<1/2) : (1-4*x^2)*(value x+x)^2=x^2 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  have pos : 0<1-4*x^2 := by nlinarith [mul_pos (by linarith : 0<1/2-x) (by linarith : 0<1/2+x)]
  have sq := Real.sq_sqrt pos.le
  unfold value; field_simp [ne_of_gt (Real.sqrt_pos.2 pos)]; nlinarith [congrArg (fun z : ℝ => z*x^2) sq]

private theorem noRat : ¬ ∃ P Q : ℂ[X], Q≠0 ∧ ∀ x : ℝ, 0<x → x<1/2 → Q.eval (x:ℂ)*(value x:ℂ)=P.eval (x:ℂ) := by
  rintro ⟨P,Q,Qne,h⟩
  let a : ℂ := 1/2
  let B : ℂ[X] := C (-4)*(X+C a)
  let H := P+X*Q
  let D := X*Q
  have id : ((X-C a)*B)*(H*H)=D*D := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.Ioo_infinite (show (0:ℝ)<1/2 by norm_num)).image Complex.ofReal_injective.injOn).mono
    rintro _ ⟨x,⟨lo,hi⟩,rfl⟩
    have ax : (1-4*(x:ℂ)^2)*((value x:ℂ)+(x:ℂ))^2=(x:ℂ)^2 := by
      exact_mod_cast algebraic (abs_lt.mpr ⟨by linarith,hi⟩)
    simp only [a,B,H,D,eval_mul,eval_C,eval_X,eval_sub,eval_add,Set.mem_setOf_eq,←h x lo hi]
    linear_combination (Q.eval (x:ℂ))^2*ax
  have Dne : D≠0 := mul_ne_zero X_ne_zero Qne
  have nn : ((X-C a)*B)*(H*H)≠0 := id ▸ mul_ne_zero Dne Dne
  have Hne : H≠0 := fun z => by simp [z] at nn
  have Broot : ¬B.IsRoot a := by norm_num [B,a,Polynomial.IsRoot]
  have Bne : B≠0 := fun z => Broot (by simp [z,Polynomial.IsRoot])
  have mult := congrArg (Polynomial.rootMultiplicity a) id
  simp only [rootMultiplicity_mul nn,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero a) Bne),
    rootMultiplicity_mul (mul_ne_zero Hne Hne),rootMultiplicity_mul (mul_ne_zero Dne Dne),
    rootMultiplicity_X_sub_C,if_pos rfl,rootMultiplicity_eq_zero Broot] at mult
  simp at mult
  omega

private theorem numeric : Irrational (value (1/3)) := by
  have root : Real.sqrt (1-4*(1/3:ℝ)^2)=Real.sqrt 5/3 := by
    rw [show 1-4*(1/3:ℝ)^2=5/9 by norm_num,Real.sqrt_div (by norm_num)]; norm_num
  have sq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have e : value (1/3)=((1/5:ℚ):ℝ)*Real.sqrt 5-((1/3:ℚ):ℝ) := by
    unfold value; rw [root]; push_cast; field_simp; nlinarith
  rw [e]
  exact (Irrational.ratCast_mul (by simpa using (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)))
    (by norm_num : (1/5:ℚ)≠0)).sub_ratCast _

end OMA.BandSigns

theorem OMA.solution : type_of% @OMA.S_mo_40465.main := by
  exact ⟨fun _ M => OMA.BandSigns.accepted M,fun _ => OMA.BandSigns.gen,fun _ => OMA.BandSigns.algebraic,
    OMA.BandSigns.noRat,OMA.BandSigns.numeric⟩
