import OMAStatements.S_mo_439233

namespace OMA.X_mo_439233
open OMA.S_mo_439233 Finset
abbrev V := Fin 3 → ZMod 3
abbrev p0 : V := ![0,0,1]
abbrev p1 : V := ![0,1,0]
abbrev p2 : V := ![0,1,1]
abbrev p3 : V := ![0,1,2]
abbrev p4 : V := ![1,0,0]
abbrev p5 : V := ![1,0,1]
abbrev p6 : V := ![1,0,2]
abbrev p7 : V := ![1,1,0]
abbrev p8 : V := ![1,1,1]
abbrev p9 : V := ![1,1,2]
abbrev p10 : V := ![1,2,0]
abbrev p11 : V := ![1,2,1]
abbrev p12 : V := ![1,2,2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem count (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool) :
    b1.toNat + b4.toNat + b7.toNat + b10.toNat ≤ 2 →
    b0.toNat + b4.toNat + b5.toNat + b6.toNat ≤ 2 →
    b3.toNat + b4.toNat + b9.toNat + b11.toNat ≤ 2 →
    b2.toNat + b4.toNat + b8.toNat + b12.toNat ≤ 2 →
    b0.toNat + b1.toNat + b2.toNat + b3.toNat ≤ 2 →
    b1.toNat + b6.toNat + b9.toNat + b12.toNat ≤ 2 →
    b1.toNat + b5.toNat + b8.toNat + b11.toNat ≤ 2 →
    b0.toNat + b10.toNat + b11.toNat + b12.toNat ≤ 2 →
    b3.toNat + b6.toNat + b8.toNat + b10.toNat ≤ 2 →
    b2.toNat + b5.toNat + b9.toNat + b10.toNat ≤ 2 →
    b0.toNat + b7.toNat + b8.toNat + b9.toNat ≤ 2 →
    b2.toNat + b6.toNat + b7.toNat + b11.toNat ≤ 2 →
    b3.toNat + b5.toNat + b7.toNat + b12.toNat ≤ 2 →
    b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat + b8.toNat + b9.toNat + b10.toNat + b11.toNat + b12.toNat ≤ 4 := by
  revert b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem bound (A : Finset V) (ha : IsArc A) : A.card ≤ 4 := by
  let b (p : V) := decide (p ∈ A)
  have hcard (s : Finset V) : (∑ p ∈ s, (b p).toNat) = (s ∩ A).card := by
    have eq (v : V) : (b v).toNat = if v ∈ A then 1 else 0 := by by_cases h : v ∈ A <;> simp [b,h]
    simp [eq,Finset.sum_boole,Finset.filter_mem_eq_inter]
  have hline (w : V) (hw : w ∈ points) :
      (∑ p ∈ points.filter (fun v => OnLine v w), (b p).toNat) ≤ 2 := by
    rw [hcard]
    have eq : points.filter (fun v => OnLine v w) ∩ A = A.filter (fun v => OnLine v w) := by
      ext v; simp only [mem_inter,mem_filter]; exact ⟨fun h => ⟨h.2,h.1.2⟩,
        fun h => ⟨⟨ha.1 h.1,h.2⟩,h.1⟩⟩
    rw [eq]
    exact ha.2 _ hw
  have ht : (∑ p ∈ points, (b p).toNat) = A.card := by rw [hcard,inter_eq_right.mpr ha.1]
  rw [← ht,show points = {p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12} by decide]
  simp (disch := decide) only [sum_insert,sum_singleton, ← add_assoc]
  apply count
  · have h := hline p0 (by decide)
    rw [show points.filter (fun v => OnLine v p0) = {p1,p4,p7,p10} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p1 (by decide)
    rw [show points.filter (fun v => OnLine v p1) = {p0,p4,p5,p6} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p2 (by decide)
    rw [show points.filter (fun v => OnLine v p2) = {p3,p4,p9,p11} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p3 (by decide)
    rw [show points.filter (fun v => OnLine v p3) = {p2,p4,p8,p12} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p4 (by decide)
    rw [show points.filter (fun v => OnLine v p4) = {p0,p1,p2,p3} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p5 (by decide)
    rw [show points.filter (fun v => OnLine v p5) = {p1,p6,p9,p12} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p6 (by decide)
    rw [show points.filter (fun v => OnLine v p6) = {p1,p5,p8,p11} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p7 (by decide)
    rw [show points.filter (fun v => OnLine v p7) = {p0,p10,p11,p12} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p8 (by decide)
    rw [show points.filter (fun v => OnLine v p8) = {p3,p6,p8,p10} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p9 (by decide)
    rw [show points.filter (fun v => OnLine v p9) = {p2,p5,p9,p10} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p10 (by decide)
    rw [show points.filter (fun v => OnLine v p10) = {p0,p7,p8,p9} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p11 (by decide)
    rw [show points.filter (fun v => OnLine v p11) = {p2,p6,p7,p11} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
  · have h := hline p12 (by decide)
    rw [show points.filter (fun v => OnLine v p12) = {p3,p5,p7,p12} by decide] at h
    simpa (disch := decide) only [sum_insert,sum_singleton,← add_assoc] using h
end OMA.X_mo_439233

theorem OMA.solution : type_of% @OMA.S_mo_439233.main := OMA.X_mo_439233.bound
