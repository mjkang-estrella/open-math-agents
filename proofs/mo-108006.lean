import OMAStatements.S_mo_108006
import Mathlib

open Finset OMA.S_mo_108006

theorem OMA.solution : type_of% @OMA.S_mo_108006.main := by
  classical
  constructor
  · intro m n hnm
    obtain ⟨p,hp,hmp,hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hmax : HasLargePrime m n (m+1) := by
      refine ⟨p,hp,by omega,?_⟩
      have hd := dvd_prod_of_mem (fun j => m+j) (mem_range.mpr (show p-m < m+1 by omega))
      simpa [show m+(p-m)=p by omega] using hd
    have hP : ∃ k, HasLargePrime m n k := ⟨m+1,hmax⟩
    exact ⟨Nat.find hP,Nat.find_min' hP hmax,Nat.find_spec hP,fun j hj => Nat.find_min hP hj⟩
  · intro n p _ hp hnp _ hmin
    constructor
    · refine ⟨p,hp,hnp,?_⟩
      have hd := dvd_prod_of_mem (fun j => n+1+j) (mem_range.mpr (show p-(n+1) < p-n by omega))
      simpa [show n+1+(p-(n+1))=p by omega] using hd
    · rintro j hj ⟨q,hq,hqn,hd⟩
      obtain ⟨i,hi,hqi⟩ := (hq.prime.dvd_finsetProd_iff (fun i => n+1+i)).mp hd
      have hi' := mem_range.mp hi
      have hqle := Nat.le_of_dvd (show 0 < n+1+i by omega) hqi
      have hpq := hmin q hq hqn
      omega
