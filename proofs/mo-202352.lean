import OMAStatements.S_mo_202352

open OMA.S_mo_202352 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_202352.main := by
  classical
  intro D k l P trim
  have strict (s : Finset ℕ) : StrictMonoOn (lineRank s) (s : Set ℕ) := by
    intro i hi j hj hij
    apply card_lt_card
    apply (ssubset_iff_of_subset (show s.filter (· < i) ⊆ s.filter (· < j) from fun v hv =>
      mem_filter.mpr ⟨(mem_filter.mp hv).1,lt_trans (mem_filter.mp hv).2 hij⟩)).mpr
    exact ⟨i,mem_filter.mpr ⟨hi,hij⟩,by simp⟩
  have rankMap {m : ℕ} {r : Fin m → ℕ} (h : StrictMono r) (i : Fin m) :
      lineRank (univ.image r) (r i) = i.val := by
    rw [lineRank,filter_image,card_image_of_injective _ h.injective]
    convert Fin.card_Iio i using 1
    congr 1
    ext j
    simp [h.lt_iff_lt]
  have small {m : ℕ} {r : Fin m → ℕ} (h : StrictMono r) (i : Fin m) : i.val ≤ r i := by
    rw [← rankMap h i]
    calc
      _ ≤ (range (r i)).card := card_le_card (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
      _ = _ := card_range _
  constructor
  · constructor
    · rintro ⟨S,hSD,hS⟩
      let R := S.image Prod.fst
      let C := S.image Prod.snd
      have cell (i : Fin k) (j : Fin l) (h : (i,j) ∈ P) :
          ∃ p ∈ S, lineRank R p.1 = i.val ∧ lineRank C p.2 = j.val := by
        have hh : (i.val,j.val) ∈ compress S := hS ▸ mem_image_of_mem _ h
        obtain ⟨p,hp,he⟩ := mem_image.mp hh
        exact ⟨p,hp,congrArg Prod.fst he,congrArg Prod.snd he⟩
      have rs (i : Fin k) : ∃ r ∈ R, lineRank R r = i.val := by
        obtain ⟨j,hj⟩ := trim.1 i
        obtain ⟨p,hp,hr,_⟩ := cell i j hj
        exact ⟨_,mem_image_of_mem _ hp,hr⟩
      have cs (j : Fin l) : ∃ c ∈ C, lineRank C c = j.val := by
        obtain ⟨i,hi⟩ := trim.2 j
        obtain ⟨p,hp,_,hc⟩ := cell i j hi
        exact ⟨_,mem_image_of_mem _ hp,hc⟩
      choose r rm rr using rs
      choose c cm cr using cs
      refine ⟨r,c,?_,?_,?_⟩
      · intro i j hij
        apply ((strict R).lt_iff_lt (rm i) (rm j)).mp
        rw [rr,rr]; exact hij
      · intro i j hij
        apply ((strict C).lt_iff_lt (cm i) (cm j)).mp
        rw [cr,cr]; exact hij
      · intro i j h
        obtain ⟨⟨u,v⟩,hp,hu,hv⟩ := cell i j h
        have eu := (strict R).injOn (rm i) (mem_image_of_mem Prod.fst hp) ((rr i).trans hu.symm)
        have ev := (strict C).injOn (cm j) (mem_image_of_mem Prod.snd hp) ((cr j).trans hv.symm)
        rw [eu,ev]
        exact hSD hp
    · rintro ⟨r,c,hr,hc,inside⟩
      let S := P.image fun p => (r p.1,c p.2)
      have rows : S.image Prod.fst = univ.image r := by
        ext u
        simp only [S,mem_image,mem_univ,true_and]
        constructor
        · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact ⟨_,rfl⟩
        · rintro ⟨i,rfl⟩; obtain ⟨j,hj⟩ := trim.1 i; exact ⟨_,⟨(i,j),hj,rfl⟩,rfl⟩
      have cols : S.image Prod.snd = univ.image c := by
        ext u
        simp only [S,mem_image,mem_univ,true_and]
        constructor
        · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact ⟨_,rfl⟩
        · rintro ⟨j,rfl⟩; obtain ⟨i,hi⟩ := trim.2 j; exact ⟨_,⟨(i,j),hi,rfl⟩,rfl⟩
      refine ⟨S,?_,?_⟩
      · intro z hz
        obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hz
        exact inside _ _ h
      · unfold compress toCells
        rw [rows,cols]
        simp only [S,image_image,Function.comp_def,rankMap hr,rankMap hc]
  · intro young
    constructor
    · rintro ⟨r,c,hr,hc,inside⟩ z hz
      obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hz
      exact young (inside i j h) (small hr i) (small hc j)
    · intro h
      exact ⟨Fin.val,Fin.val,fun _ _ hh => hh,fun _ _ hh => hh,
        fun i j hh => h (mem_image_of_mem _ hh)⟩
