import OMAStatements.S_oeis_a360917
import Mathlib

namespace OMA.S_oeis_a360917

abbrev Mask := Fin 16

abbrev Phase := Fin 11

abbrev Used := Fin 3

def sum4 (f : Fin 4 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3

theorem sum4_eq (f : Fin 4 → ℕ) : sum4 f = ∑ i, f i := by
  simp [sum4, Fin.sum_univ_succ, add_assoc]

def hasCell (a : Mask) (r : Fin 4) : Bool := a.val.testBit r.val

def cellCount (a : Mask) : ℕ := sum4 fun r => (hasCell a r).toNat

def above (r : Fin 4) : Fin 4 := ⟨r.val - 1, by omega⟩

def below (r : Fin 4) : Fin 4 := ⟨(r.val + 1) % 4, by omega⟩

def localDegree (a b c : Mask) (r : Fin 4) : ℕ :=
  (hasCell a r).toNat + (hasCell c r).toNat +
    (if r.val = 0 then 0 else (hasCell b (above r)).toNat) +
    (if r.val = 3 then 0 else (hasCell b (below r)).toNat)

-- Three makes a window unusable whenever an occupied cell has invalid degree.
def contribution (a b c : Mask) (r : Fin 4) : ℕ :=
  if hasCell b r then
    let d := localDegree a b c r
    if d = 1 then 1 else if d = 2 then 0 else 3
  else 0

def degreeOneCount (a b c : Mask) : ℕ := sum4 (contribution a b c)

def upperValue (n : ℕ) : ℕ := (8 * n + 4) / 3 - if n = 4 then 1 else 0

def nextPhase (j : Phase) : Phase :=
  if h : j.val < 10 then ⟨j.val + 1, by omega⟩ else 8

def bonus (j : Phase) : ℕ := if j.val = 10 then 8 else 0

def phase (n : ℕ) : Phase :=
  if h : n < 8 then ⟨n, by omega⟩ else ⟨8 + (n - 8) % 3, by omega⟩

def offset (n : ℕ) : ℕ := 8 * ((n - 8) / 3)

theorem phase_step (n : ℕ) : phase (n + 1) = nextPhase (phase n) := by
  apply Fin.ext
  by_cases h : n < 7
  · have h0 : n < 8 := by omega
    have h1 : n + 1 < 8 := by omega
    have h2 : n < 10 := by omega
    simp [phase, nextPhase, h0, h1, h2]
  · by_cases he : n = 7
    · subst n
      decide
    · have hn : ¬ n < 8 := by omega
      have hn' : ¬ n + 1 < 8 := by omega
      simp only [phase, nextPhase, dif_neg hn, dif_neg hn', Fin.val_mk]
      split
      · change 8 + (n + 1 - 8) % 3 = 8 + (n - 8) % 3 + 1
        omega
      · change 8 + (n + 1 - 8) % 3 = 8
        omega

theorem offset_step (n : ℕ) : offset (n + 1) = offset n + bonus (phase n) := by
  by_cases h : n < 8
  · have h10 : n ≠ 10 := by omega
    have h0 : n - 8 = 0 := by omega
    have h1 : n + 1 - 8 = 0 := by omega
    simp [offset, bonus, phase, h, h10, h0, h1]
  · simp only [offset, bonus, phase, dif_neg h, Fin.val_mk]
    split <;> omega

theorem bound_phase (n : ℕ) : upperValue n = upperValue (phase n).val + offset n := by
  by_cases h : n < 8
  · have hz : n - 8 = 0 := by omega
    simp [phase, h, offset, hz]
  · have h1 : n ≠ 4 := by omega
    have h2 : 8 + (n - 8) % 3 ≠ 4 := by omega
    simp only [upperValue, offset, phase, dif_neg h, Fin.val_mk, if_neg h1,
      if_neg h2, Nat.sub_zero]
    omega

theorem zero_middle (a c : Mask) : degreeOneCount a 0 c = 0 := by
  rfl
def scoreWord (j : Phase) : ℕ :=
  match j.val with
  | 0 => 0x1
  | 1 => 0x1400040001000030001000030000c00020001000030000c00020000c0002000080001
  | 2 => 0x1c01800000000000000000000000000000060050000000000000000000000001c00060060001400000000000000000000060001401400040000080000000070000001c00000001800000001c00000001800000000000000000000000000001c00060001800050060001400050001000060001400050001001400040001000030000080070001c00000000070060001800000000000000000000000000000000000000000001c00060000000000001800050000000000000000000000000000000000000000000000001c00000001800000001800000001400000000000000000000000000000000000000000000060001400050001000050001000040000c00000000000000000000000000000000000000000000000001c01800000000000060050000000000000001801400000000000050040000001c00060060001400060001401400040000001800050050001000050001001000030001c00000001800000000000000000000000001800000001400000000000000000000000000060001400050001000000000000000000000050001000040000c00000000000000000000001c01800060050000001801400050040000001801400050040000001401000040030000060001400000000000050001000000000000050001000000000000040000c00000000000060000000050000000050000000040000000050000000040000000040000000030000000001400040001000030001000030000c00020001000030000c00020000c0002000080001
  | 3 => 0x1c01c00000000000000000000000000000070070000000000000000000000001c00060080001c000000000000000000000700018020000700000a0090000090080002402802402002402002800000002400000000090080000080070002401c80062001870050090002000080001c00070001800060001402001c70061c018600500a00a0002402802400090090002002402002400000000090080002000000000080070002802890090090002002402480080080001c00090002002000070000080001c01c00060002802c028024028024024028024020024020000a00900000900800000900800000800700000a0002400090002000090002000080001c02400080002000070002000070001c00060000000000000001c01c00000000000080080000000000000001801800000000000070070000001c00060080001c00080001c01c01c60060001800050070001800070001801801850052802802402402402000090080000080070002402402002002001c00080070000070060000090002000080001c02000070001c00060000080001c00070001801c00060001800050002401c01c00090080072001801800080070062001801800080070061c01401400070060050090002002000070000080001c01c00060000080001c01c000600000700018018000500000a0090000090080000090080000080070000090080000080070000080070000070060002401480042001070032001070031c00c60022001070031c00c60021c00c6002180085001
  | 4 => 0x2c01c02c000000000000000000000000000000b00a00b0000000000000000003001cb00600a00024000000000000000000000c0002c02c028a00900d00c00000c00b0003003002c02c02c02803003403002c03002c000c00b00000b00a0003002cb00a2c028a00900b00028000a00024000c0002c000b0002802c01ca00628018900500d00c00d30030030000c00b00c2c02c02c030000030000b00b0002c00002c000a00a00034030c00b00b0002803002cb00a00a00024000b00028028000900000a0002402400080003003403002c03002c02c03002c02802c028000c00b00000b00a00000b00a00000a00900000c0002c000b00028000b00028000a0002402c000a0002800090002800090002400080000000000003001c030000000000000a00b00a0000000002c01802c000000000000900a0093401cc00600b00028000b0002802801c900630018b00500a00024000a0002402401880053403002c03002c028000b00a00000a0090003002c02802c028024000a00900000900800000b00028000a00024028000900024000800000a0002400090002002400080002000070003002c030000b00b0072c02802c000a00a0062c02802c000a00a00628024028000900900500b00028028000900000a00024024000800000a00024024000800000900020020000700000c00b00000b00a00000b00a00000a00900000b00a00000a00900000a0090000090080002c024a0082802090072802090072401c80062802090072401c80062401c8006200187005
  | 5 => 0x3402c034000000000000000000000000000000d00c00d0000000000000000003802cd00a00e00034000000000000000000000e00034034038c00d00f00e00000e00d0003c03803403803403003c03c038038038034000e00d00000d00c0003c02ce00a38028d00900f00038000e00034000f00038000e0003403802cd00a34028c00900f00f00f3c038038000e00e00e38034034038000038000d00d00034000034000c00c0003c040e00f00f0003803803cd00e00e00034000f00038038000d00000e00034034000c0003c03c038038038034038038034034034030000e00d00000d00c00000d00c00000c00b00000f00038000e00034000e00034000d00030038000d00034000c00034000c00030000b0000000000003802c038000000000000e00d00e00000000034028034000000000000d00c00d3c02ce00a00f00038000f0003803801cd00638028d00900e00034000e00034034018c0053c04003c03803c038000f00e00000e00d0003803c038034038034000e00d00000d00c00000f00038000e00034038000d00034000c00000e00034000d00030034000c00030000b0003c02c03c000f00e00b38028038000e00d00a38028038000e00d00a34024034000d00c00900f00038038000d00000e00034034000c00000e00034034000c00000d00030030000b00000f00e00000e00d00000e00d00000d00c00000e00d00000d00c00000d00c00000c00b0003803cd00e34038c00d34038c00d30034b00c34038c00d30034b00c30034b00c2c030a00b
  | 6 => 0x40044040000000000000000000000000000001000f00f0000000000000000004404500100110004000000000000000000000100003c040040f00f0130120000120110004804804404404404004804404004404003c001101000001000f00048045101044041000f0110004000100003c00110004000100003c04002cf00a3c028e0090130120114804804400120110104404404004800004000110100004400003c001000f0004804910110110004004404500100100003c001100040040000f0000100003c03c000e0004804404004404003c04404003c04003c038001000f00000f00e00000f00e00000e00d0000120004400110004000110004000100003c040000f0003c000e0003c000e00038000d0000000000004404404000000000000110100100000000004004003c000000000001000f00f4404500100110004000110004004002cf00a40040f00f0100003c00100003c03c028e00948048044044044040001101000001000f0004404404004004003c001000f00000f00e0000110004000100003c040000f0003c000e0000100003c000f0003803c000e00038000d00048044044001101000b44040040001000f00a44040040001000f00a4003c03c000f00e00901100040040000f0000100003c03c000e0000100003c03c000e00000f00038038000d00001201000001100f00001100f00001000e00001100f00001000e00001000e00000f00d00040044f0103c040e00f3c040e00f3803cd00e3c040e00f3803cd00e3803cd00e34038c00d
  | 7 => 0x4804c04c00000000000000000000000000000130120110000000000000000004c04d20120130004800000000000000000000130004804c04920110150140000140130005005004c04c04c04805405405005005004c00140130000130120005004d30124c04920110130004800120004400140004c00130004804c045201048041100f0150150155005005000140140144c04c04c05000005000130130004c00004c00120120005405140130130004805004d30120120004400130004804800110000120004404400100005405405005005004c05005004c04c04c04800140130000130120000130120000120110000140004c00130004800130004800120004404c00120004800110004800110004400100000000000004c04c04c00000000000130130120000000004804804800000000000120120114c04d201201300048001300048048045101048049101101200044001200044044041000f5405004c05004c04800130120000120110005004c04804c048044001201100001101000001300048001200044048001100044001000001200044001100040044001000040000f0005004c05000130130114c04804c00120120104c04804c001201201048044048001101100f01300048048001100001200044044001000001200044044001000001100040040000f0000140130000130120000130120000120110000130120000120110000120110000110100004c04d201248049101148049101144045001048049101144045001044045001040040f00f
  | 8 => 0x5405405400000000000000000000000000000150150150000000000000000005805550140160005400000000000000000000160005405805950150170160000160150005c05805405805405005c05c05805805805400160150000150140005c05560145805150130160005400150005000170005800160005405804d50125404940110170170175c05805800160160165805405405800005800150150005400005400140140006006170170170005805c05d60160160005400170005805800150000160005405400140005c05c05805805805405805805405405405000160150000150140000150140000140130000170005800160005400160005400150005005800150005400140005400140005000130000000000005805405800000000000160160160000000005405005400000000000150150155c05560140170005800170005805804d50125805150130160005400160005405404940116006005c05c05c05800170160000160150005c05c05805805805400160150000150140000170005800160005405800150005400140000160005400150005005400140005000130005c05405c00160160135805005800150150125805005800150150125404c05400140140110170005805800150000160005405400140000160005405400140000150005005000130000170160000160150000160150000150140000160150000150140000150140000140130005805550145405140135405140135004d30125405140135004d30125004d30124c0492011
  | 9 => 0x6005c06000000000000000000000000000000180170170000000000000000006405d80160190006000000000000000000000180005c060061701701a0190000190180006806806406406406006806406006406005c00190180000180170006805d90166405980150190006000180005c00190006000180005c06005570145c051601301a01a0196806806400190190186406406006400006000190180006000005c00180170006806990190190006006406580180180005c00190006006000170000180005c05c00160006806406006406005c06406005c06005c058001801700001701600001701600001601500001a0006400190006000190006000180005c06000170005c00160005c00160005800150000000000006405c06000000000000190180180000000006005805c00000000000180170176405d80160190006000190006006005570146005970150180005c00180005c05c05160136806806406406406000190180000180170006406406006006005c00180170000170160000190006000180005c06000170005c00160000180005c00170005805c00160005800150006805c06400190180156405806000180170146405806000180170146005405c00170160130190006006000170000180005c05c00160000180005c05c001600001700058058001500001a0180000190170000190170000180160000190170000180160000180160000170150006406580186006170176006170175c05d60166006170175c05d60165c05d6016580595015
  | _ => 0x6c06c06c000000000000000000000000000001b01a0190000000000000000006c06da01a01b00068000000000000000000001b0006806c069a01901d01c00001c01b0007007006c06c06c06807407407007007006c001c01b00001b01a0007006db01a6c069a01901b00068001a00064001c0006c001b0006806c05da01668059901501d01d01d70070070001c01c01c6c06c06c070000070001b01b0006c00006c001a01a00074071c01b01b0006807006db01a01a00064001b00068068001900001a0006406400180007407407007007006c07007006c06c06c068001c01b00001b01a00001b01a00001a01900001c0006c001b00068001b00068001a0006406c001a0006800190006800190006400180000000000006c06c06c000000000001b01b01a00000000068068068000000000001a01a0196c06da01a01b00068001b0006806805d901668069901901a00064001a0006406405980157407006c07006c068001b01a00001a0190007006c06806c068064001a01900001901800001b00068001a00064068001900064001800001a0006400190006006400180006000170007006c070001b01b0176c06806c001a01a0166c06806c001a01a01668064068001901901501b00068068001900001a00064064001800001a00064064001800001900060060001700001c01b00001b01a00001b01a00001a01900001b01a00001a01900001a0190000190180006c06da01a680699019680699019640658018680699019640658018640658018600617017

-- Each six-bit field of scoreWord is one plus the reachable vertex count.
-- A zero field marks an unreachable state.
def score (j : Phase) (a b : Mask) (e : Used) : ℕ :=
  (scoreWord j >>> (6 * (48 * a.val + 3 * b.val + e.val))) &&& 63

def transitionOK (j : Phase) (a : Mask) (e : Used) : Bool :=
  (List.finRange 16).all fun b =>
    if score j a b e = 0 then true else
    (List.finRange 16).all fun c =>
      if h : e.val + degreeOneCount a b c < 3 then
        let t := score (nextPhase j) b c ⟨e.val + degreeOneCount a b c, h⟩
        decide (0 < t ∧ score j a b e + cellCount c ≤ t + bonus j)
      else true

def terminalOK (j : Phase) (a : Mask) (e : Used) : Bool :=
  (List.finRange 16).all fun b =>
    if e.val + degreeOneCount a b 0 = 2 then
      decide (score j a b e ≤ upperValue j.val + 1)
    else true

def phaseOK (j : Phase) : Bool :=
  (List.finRange 16).all fun a =>
    (List.finRange 3).all fun e => transitionOK j a e && terminalOK j a e

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase0 : phaseOK 0 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase1 : phaseOK 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase2 : phaseOK 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase3 : phaseOK 3 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase4 : phaseOK 4 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase5 : phaseOK 5 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase6 : phaseOK 6 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase7 : phaseOK 7 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase8 : phaseOK 8 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase9 : phaseOK 9 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def checkPhase10 : phaseOK 10 = true := by decide +kernel

theorem checkPhase (j : Phase) : phaseOK j = true := by
  fin_cases j
  · exact checkPhase0
  · exact checkPhase1
  · exact checkPhase2
  · exact checkPhase3
  · exact checkPhase4
  · exact checkPhase5
  · exact checkPhase6
  · exact checkPhase7
  · exact checkPhase8
  · exact checkPhase9
  · exact checkPhase10

theorem phaseChecks (j : Phase) (a : Mask) (e : Used) :
    transitionOK j a e = true ∧ terminalOK j a e = true := by
  have h := checkPhase j
  simp only [phaseOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at h
  exact h a e

theorem transition_bound (j : Phase) (a b c : Mask) (e : Used)
    (he : e.val + degreeOneCount a b c < 3) (hs : 0 < score j a b e) :
    let t := score (nextPhase j) b c ⟨e.val + degreeOneCount a b c, he⟩
    0 < t ∧ score j a b e + cellCount c ≤ t + bonus j := by
  have h := (phaseChecks j a e).1
  simp only [transitionOK, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hb := h b
  simp only [if_neg (Nat.ne_of_gt hs), List.all_eq_true, List.mem_finRange, true_implies] at hb
  simpa only [dif_pos he, decide_eq_true_eq] using hb c

theorem terminal_bound (j : Phase) (a b : Mask) (e : Used)
    (he : e.val + degreeOneCount a b 0 = 2) :
    score j a b e ≤ upperValue j.val + 1 := by
  have h := (phaseChecks j a e).2
  simp only [terminalOK, List.all_eq_true, List.mem_finRange, true_implies] at h
  simpa only [if_pos he, decide_eq_true_eq] using h b

-- After reading n columns, all columns strictly before n have been finalized.
-- At the initial state both previous columns are the padding column w 0.
def used (w : ℕ → Mask) : ℕ → ℕ
  | 0 => 0
  | n + 1 => used w n + degreeOneCount (w (n - 1)) (w n) (w (n + 1))

def area (w : ℕ → Mask) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, cellCount (w (i + 1))

theorem state_bound (w : ℕ → Mask) (h0 : w 0 = 0) (n : ℕ) (h : used w n < 3) :
    let t := score (phase n) (w (n - 1)) (w n) ⟨used w n, h⟩
    0 < t ∧ area w n + 1 ≤ t + offset n := by
  induction n with
  | zero =>
    simpa only [area, Finset.range_zero, Finset.sum_empty, used, h0] using
      (show 0 < score (phase 0) 0 0 ⟨0, by decide⟩ ∧
          0 + 1 ≤ score (phase 0) 0 0 ⟨0, by decide⟩ + offset 0 by decide +kernel)
  | succ n ih =>
    have he : used w n < 3 := by
      rw [used] at h
      omega
    have hold := ih he
    have ht := transition_bound (phase n) (w (n - 1)) (w n) (w (n + 1))
      ⟨used w n, he⟩ (show used w n + _ < 3 from h) hold.1
    have ht' : 0 < score (nextPhase (phase n)) (w n) (w (n + 1)) ⟨used w (n + 1), h⟩ ∧
        score (phase n) (w (n - 1)) (w n) ⟨used w n, he⟩ + cellCount (w (n + 1)) ≤
          score (nextPhase (phase n)) (w n) (w (n + 1)) ⟨used w (n + 1), h⟩ +
            bonus (phase n) := ht
    rw [phase_step, offset_step]
    simp only [Nat.add_sub_cancel, area, Finset.sum_range_succ]
    exact ⟨ht'.1, by
      change area w n + cellCount (w (n + 1)) + 1 ≤ _ at *
      have h1 := hold.2
      have h2 := ht'.2
      omega⟩

theorem transfer_upper (w : ℕ → Mask) (n : ℕ) (h0 : w 0 = 0) (hn : w (n + 1) = 0)
    (he : used w (n + 1) = 2) : area w n ≤ upperValue n := by
  rw [used, hn] at he
  have h : used w n < 3 := by omega
  have hs := state_bound w h0 n h
  have ht := terminal_bound (phase n) (w (n - 1)) (w n) ⟨used w n, h⟩ he
  have hp := bound_phase n
  have ha := hs.2
  omega

abbrev Point := ℕ × ℕ

def consecutive (i j : ℕ) : Prop := i + 1 = j ∨ j + 1 = i

instance (i j : ℕ) : Decidable (consecutive i j) := by
  unfold consecutive
  infer_instance

def pointAdj (p q : Point) : Prop :=
  consecutive p.1 q.1 ∧ p.2 = q.2 ∨ consecutive p.2 q.2 ∧ p.1 = q.1

instance (p q : Point) : Decidable (pointAdj p q) := by
  unfold pointAdj
  infer_instance

theorem consecutive_symm (i j : ℕ) : consecutive i j ↔ consecutive j i :=
  or_comm

theorem pointAdj_symm (p q : Point) : pointAdj p q ↔ pointAdj q p := by
  simp only [pointAdj, ← consecutive_symm q.1 p.1, ← consecutive_symm q.2 p.2,
    eq_comm (a := q.1), eq_comm (a := q.2)]

structure Trace (k : ℕ) where
  cell : Fin k → Point
  inj : Function.Injective cell
  adj : ∀ i j, pointAdj (cell i) (cell j) ↔ consecutive i.val j.val

def fromGrid {n : ℕ} (p : Fin 4 × Fin n) : Point := (p.1.val, p.2.val)

theorem fromGrid_inj {n : ℕ} : Function.Injective (@fromGrid n) := by
  intro p q h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem fromGrid_adj {n : ℕ} (p q : Fin 4 × Fin n) :
    pointAdj (fromGrid p) (fromGrid q) ↔ (grid 4 n).Adj p q := by
  simp only [pointAdj, fromGrid, consecutive, grid, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, Fin.ext_iff]

def traceOfEmbedding {n k : ℕ} (p : SimpleGraph.pathGraph k ↪g grid 4 n) : Trace k where
  cell i := fromGrid (p i)
  inj := fromGrid_inj.comp p.injective
  adj i j := (fromGrid_adj (p i) (p j)).trans
    (SimpleGraph.Embedding.map_adj_iff p |>.trans SimpleGraph.pathGraph_adj)

def embeddingOfTrace {n k : ℕ} (p : Trace k)
    (hp : ∀ i, (p.cell i).1 < 4 ∧ (p.cell i).2 < n) :
    SimpleGraph.pathGraph k ↪g grid 4 n where
  toFun i := (⟨(p.cell i).1, (hp i).1⟩, ⟨(p.cell i).2, (hp i).2⟩)
  inj' _i _j h := p.inj (congrArg fromGrid h)
  map_rel_iff' := (fromGrid_adj _ _).symm.trans
    ((p.adj _ _).trans SimpleGraph.pathGraph_adj.symm)

def traceSet {k : ℕ} (p : Trace k) : Finset Point :=
  Finset.univ.image p.cell

theorem mem_traceSet {k : ℕ} (p : Trace k) (x : Point) :
    x ∈ traceSet p ↔ ∃ i, p.cell i = x := by
  simp [traceSet]

theorem traceSet_filter_card {k : ℕ} (p : Trace k) (P : Point → Prop) [DecidablePred P] :
    ((traceSet p).filter P).card = (Finset.univ.filter fun i => P (p.cell i)).card := by
  rw [← Finset.card_image_of_injective _ p.inj]
  congr 1
  ext x
  simp only [Finset.mem_filter, mem_traceSet, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨i, h⟩, hx⟩ => ⟨i, h ▸ hx, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, h⟩, h ▸ hi⟩⟩

theorem traceSet_card {k : ℕ} (p : Trace k) : (traceSet p).card = k := by
  simp [traceSet, Finset.card_image_of_injective _ p.inj]

def degreeOf (s : Finset Point) (x : Point) : ℕ := (s.filter (pointAdj x)).card

def direction (x : Point) (i : Fin 4) : Point :=
  ![(x.1, x.2 - 1), (x.1, x.2 + 1), (x.1 - 1, x.2), (x.1 + 1, x.2)] i

theorem direction_inj (x : Point) :
    Set.InjOn (direction x) {i | pointAdj x (direction x i)} := by
  intro i hi j hj he
  simp only [Set.mem_ofPred_eq] at hi hj
  fin_cases i <;> fin_cases j <;>
    simp [direction, pointAdj, consecutive] at hi hj he ⊢ <;> omega

theorem direction_complete (x y : Point) (h : pointAdj x y) :
    ∃ i, direction x i = y := by
  rcases x with ⟨r, c⟩
  rcases y with ⟨s, d⟩
  simp only [pointAdj, consecutive] at h
  rcases h with ⟨h | h, e⟩ | ⟨h | h, e⟩
  · exact ⟨3, by simp [direction]; omega⟩
  · exact ⟨2, by simp [direction]; omega⟩
  · exact ⟨1, by simp [direction]; omega⟩
  · exact ⟨0, by simp [direction]; omega⟩

theorem degree_direction (s : Finset Point) (x : Point) :
    degreeOf s x = ∑ i : Fin 4,
      if pointAdj x (direction x i) ∧ direction x i ∈ s then 1 else 0 := by
  rw [degreeOf, Finset.sum_boole]
  let dirs := Finset.univ.filter fun i => pointAdj x (direction x i) ∧ direction x i ∈ s
  change (s.filter (pointAdj x)).card = dirs.card
  have h : dirs.image (direction x) = s.filter (pointAdj x) := by
    ext y
    simp only [dirs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hi, hmem⟩, rfl⟩
      exact ⟨hmem, hi⟩
    · rintro ⟨hy, hadj⟩
      obtain ⟨i, rfl⟩ := direction_complete x y hadj
      exact ⟨i, ⟨hadj, hy⟩, rfl⟩
  rw [← h]
  exact Finset.card_image_of_injOn (fun _ hi _ hj e =>
    direction_inj x (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1 e)

theorem degree_formula (s : Finset Point) (r c : ℕ) :
    degreeOf s (r, c) =
      (if c = 0 then 0 else if (r, c - 1) ∈ s then 1 else 0) +
      (if (r, c + 1) ∈ s then 1 else 0) +
      (if r = 0 then 0 else if (r - 1, c) ∈ s then 1 else 0) +
      (if (r + 1, c) ∈ s then 1 else 0) := by
  have hc : pointAdj (r, c) (r, c - 1) ↔ c ≠ 0 := by
    change ((r + 1 = r ∨ r + 1 = r) ∧ c = c - 1 ∨
      (c + 1 = c - 1 ∨ c - 1 + 1 = c) ∧ r = r) ↔ c ≠ 0
    omega
  have hr : pointAdj (r, c) (r - 1, c) ↔ r ≠ 0 := by
    change ((r + 1 = r - 1 ∨ r - 1 + 1 = r) ∧ c = c ∨
      (c + 1 = c ∨ c + 1 = c) ∧ r = r - 1) ↔ r ≠ 0
    omega
  have hc' : pointAdj (r, c) (r, c + 1) := by
    exact Or.inr ⟨Or.inl rfl, rfl⟩
  have hr' : pointAdj (r, c) (r + 1, c) := by
    exact Or.inl ⟨Or.inl rfl, rfl⟩
  rw [degree_direction, ← sum4_eq]
  change (if pointAdj (r, c) (r, c - 1) ∧ (r, c - 1) ∈ s then 1 else 0) +
      (if pointAdj (r, c) (r, c + 1) ∧ (r, c + 1) ∈ s then 1 else 0) +
      (if pointAdj (r, c) (r - 1, c) ∧ (r - 1, c) ∈ s then 1 else 0) +
      (if pointAdj (r, c) (r + 1, c) ∧ (r + 1, c) ∈ s then 1 else 0) = _
  simp only [hc, hr, hc', hr', true_and]
  by_cases ce : c = 0 <;> by_cases re : r = 0 <;> simp [ce, re]

theorem index_degree {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun j : Fin k => consecutive i.val j.val).card =
      (if 0 < i.val then 1 else 0) + (if i.val + 1 < k then 1 else 0) := by
  by_cases hp : 0 < i.val <;> by_cases hs : i.val + 1 < k
  · let a : Fin k := ⟨i.val - 1, by omega⟩
    let b : Fin k := ⟨i.val + 1, hs⟩
    have h : (Finset.univ.filter fun j : Fin k => consecutive i.val j.val) = {a, b} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
      unfold consecutive
      omega
    have hab : a ≠ b := by
      intro hab
      have hh : i.val - 1 = i.val + 1 := congrArg Fin.val hab
      omega
    simp [h, hp, hs, hab]
  · let a : Fin k := ⟨i.val - 1, by omega⟩
    have h : (Finset.univ.filter fun j : Fin k => consecutive i.val j.val) = {a} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, a]
      unfold consecutive
      omega
    simp [h, hp, hs]
  · let b : Fin k := ⟨i.val + 1, hs⟩
    have h : (Finset.univ.filter fun j : Fin k => consecutive i.val j.val) = {b} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, b]
      unfold consecutive
      omega
    simp [h, hp, hs]
  · have h : (Finset.univ.filter fun j : Fin k => consecutive i.val j.val) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      have hcon := (Finset.mem_filter.mp hj).2
      unfold consecutive at hcon
      have hjlt := j.isLt
      omega
    simp [h, hp, hs]

theorem trace_degree {k : ℕ} (p : Trace k) (i : Fin k) :
    degreeOf (traceSet p) (p.cell i) =
      (if 0 < i.val then 1 else 0) + (if i.val + 1 < k then 1 else 0) := by
  rw [degreeOf, traceSet_filter_card]
  simpa only [p.adj] using index_degree i

theorem trace_goodDegree {k : ℕ} (p : Trace k) (hk : 2 ≤ k) (x : Point)
    (hx : x ∈ traceSet p) : degreeOf (traceSet p) x = 1 ∨ degreeOf (traceSet p) x = 2 := by
  obtain ⟨i, rfl⟩ := (mem_traceSet p x).mp hx
  rw [trace_degree]
  split <;> split <;> omega

theorem trace_endpoints {k : ℕ} (p : Trace k) (hk : 2 ≤ k) :
    ((traceSet p).filter fun x => degreeOf (traceSet p) x = 1).card = 2 := by
  rw [traceSet_filter_card]
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  have hf : (Finset.univ.filter fun i => degreeOf (traceSet p) (p.cell i) = 1) = {a, b} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, trace_degree,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
    split <;> split <;> omega
  have hab : a ≠ b := by
    intro hab
    have hh : 0 = k - 1 := congrArg Fin.val hab
    omega
  simp [hf, hab]

def pack (a b c d : Bool) : Mask :=
  ⟨a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat, by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

theorem pack_bit (a b c d : Bool) :
    ∀ r : Fin 4, hasCell (pack a b c d) r = ![a, b, c, d] r := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def column (s : Finset Point) (c : ℕ) : Mask :=
  pack (decide ((0, c) ∈ s)) (decide ((1, c) ∈ s))
       (decide ((2, c) ∈ s)) (decide ((3, c) ∈ s))

def word (s : Finset Point) : ℕ → Mask
  | 0 => 0
  | c + 1 => column s c

theorem column_bit (s : Finset Point) (c : ℕ) (r : Fin 4) :
    hasCell (column s c) r = decide ((r.val, c) ∈ s) := by
  rw [column, pack_bit]
  fin_cases r <;> rfl

theorem column_empty (s : Finset Point) (c : ℕ) (h : ∀ r : Fin 4, (r.val, c) ∉ s) :
    column s c = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  change (0, c) ∉ s at h0
  change (1, c) ∉ s at h1
  change (2, c) ∉ s at h2
  change (3, c) ∉ s at h3
  simp [column, h0, h1, h2, h3]
  rfl

theorem toNat_of_decide (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem left_bit (s : Finset Point) (c : ℕ) (r : Fin 4) :
    (hasCell (word s c) r).toNat =
      if c = 0 then 0 else if (r.val, c - 1) ∈ s then 1 else 0 := by
  cases c with
  | zero => simp [word, hasCell]
  | succ c => simp [word, column_bit, toNat_of_decide]

theorem localDegree_word (s : Finset Point) (h : ∀ x ∈ s, x.1 < 4) (c : ℕ) (r : Fin 4) :
    localDegree (word s c) (word s (c + 1)) (word s (c + 2)) r =
      degreeOf s (r.val, c) := by
  rw [degree_formula]
  unfold localDegree
  rw [left_bit]
  simp only [word, column_bit, toNat_of_decide, above, below]
  by_cases hr : r.val = 3
  · have hmem : (r.val + 1, c) ∉ s := fun hm => by
      have hd := h _ hm
      change r.val + 1 < 4 at hd
      omega
    have hmem' : (4, c) ∉ s := by simpa [hr] using hmem
    simp [hr, hmem']
  · have hf : (r.val + 1) % 4 = r.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp [hr, hf]

theorem contribution_word (s : Finset Point) (h : ∀ x ∈ s, x.1 < 4)
    (hd : ∀ x ∈ s, degreeOf s x = 1 ∨ degreeOf s x = 2) (c : ℕ) (r : Fin 4) :
    contribution (word s c) (word s (c + 1)) (word s (c + 2)) r =
      if (r.val, c) ∈ s ∧ degreeOf s (r.val, c) = 1 then 1 else 0 := by
  have hbit : hasCell (word s (c + 1)) r = decide ((r.val, c) ∈ s) := column_bit s c r
  unfold contribution
  rw [hbit, localDegree_word s h]
  by_cases hm : (r.val, c) ∈ s
  · rcases hd _ hm with h1 | h2
    · simp [hm, h1]
    · simp [hm, h2]
  · simp [hm]

theorem column_sum_card (s : Finset Point) (n : ℕ)
    (hs : ∀ x ∈ s, x.1 < 4 ∧ x.2 < n)
    (P : Point → Prop) [DecidablePred P] :
    (∑ c ∈ Finset.range n, ∑ r : Fin 4, if (r.val, c) ∈ s ∧ P (r.val, c) then 1 else 0) =
      (s.filter P).card := by
  rw [← Fin.sum_univ_eq_sum_range]
  let f : Fin 4 × Fin n → ℕ := fun p => if fromGrid p ∈ s ∧ P (fromGrid p) then 1 else 0
  change (∑ c : Fin n, ∑ r : Fin 4, f (r, c)) = _
  rw [← Fintype.sum_prod_type_right f]
  simp only [f, Finset.sum_boole]
  let a : Finset (Fin 4 × Fin n) := Finset.univ.filter fun p =>
    fromGrid p ∈ s ∧ P (fromGrid p)
  change a.card = _
  have he : a.image fromGrid = s.filter P := by
    ext x
    simp only [a, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hx
      exact ⟨(⟨x.1, (hs _ hx.1).1⟩, ⟨x.2, (hs _ hx.1).2⟩), hx, rfl⟩
  rw [← he, Finset.card_image_of_injective _ fromGrid_inj]

theorem area_word (s : Finset Point) (n : ℕ) (hs : ∀ x ∈ s, x.1 < 4 ∧ x.2 < n) :
    area (word s) n = s.card := by
  unfold area
  simp only [cellCount, sum4_eq, word, column_bit, toNat_of_decide]
  simpa using column_sum_card s n hs (fun _ => True)

theorem used_word (s : Finset Point) (n : ℕ) :
    used (word s) (n + 1) =
      ∑ c ∈ Finset.range n, degreeOneCount (word s c) (word s (c + 1)) (word s (c + 2)) := by
  induction n with
  | zero => simp [used, word, zero_middle]
  | succ n ih => rw [used, ih, Finset.sum_range_succ, Nat.add_sub_cancel]

theorem used_word_card (s : Finset Point) (n : ℕ) (hs : ∀ x ∈ s, x.1 < 4 ∧ x.2 < n)
    (hd : ∀ x ∈ s, degreeOf s x = 1 ∨ degreeOf s x = 2) :
    used (word s) (n + 1) = (s.filter fun x => degreeOf s x = 1).card := by
  rw [used_word]
  simp only [degreeOneCount, sum4_eq, contribution_word s (fun x hx => (hs x hx).1) hd]
  exact column_sum_card s n hs (fun x => degreeOf s x = 1)

theorem embedded_upper {n k : ℕ} (hn : 1 ≤ n) (e : SimpleGraph.pathGraph k ↪g grid 4 n) :
    k ≤ upperValue n := by
  by_cases hk : 2 ≤ k
  · let p := traceOfEmbedding e
    let s := traceSet p
    have hs : ∀ x ∈ s, x.1 < 4 ∧ x.2 < n := by
      intro x hx
      obtain ⟨i, rfl⟩ := (mem_traceSet p x).mp hx
      exact ⟨(e i).1.isLt, (e i).2.isLt⟩
    have hw : word s (n + 1) = 0 := column_empty s n (fun r hr => by
      have h := (hs _ hr).2
      exact (lt_irrefl n) h)
    have hu : used (word s) (n + 1) = 2 :=
      (used_word_card s n hs (trace_goodDegree p hk)).trans (trace_endpoints p hk)
    have ha := transfer_upper (word s) n rfl hw hu
    rwa [area_word s n hs, traceSet_card p] at ha
  · unfold upperValue
    split <;> omega

def shiftPoint (w : ℕ) (x : Point) : Point := (x.1, w + x.2)

theorem shift_adj (w : ℕ) (p q : Point) :
    pointAdj (shiftPoint w p) (shiftPoint w q) ↔ pointAdj p q := by
  unfold pointAdj consecutive shiftPoint
  dsimp only
  omega

def Trace.shift {k : ℕ} (p : Trace k) (w : ℕ) : Trace k where
  cell i := shiftPoint w (p.cell i)
  inj := by
    intro i j h
    apply p.inj
    simpa [shiftPoint, Prod.mk.injEq, Prod.ext_iff] using h
  adj i j := (shift_adj w _ _).trans (p.adj i j)

def Trace.reverse {k : ℕ} (p : Trace k) : Trace k where
  cell i := p.cell i.rev
  inj := p.inj.comp Fin.rev_injective
  adj i j := by
    rw [p.adj]
    simp only [consecutive, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega

def Trace.flip {k : ℕ} (p : Trace k) (h : ∀ i, (p.cell i).1 < 4) : Trace k where
  cell i := (3 - (p.cell i).1, (p.cell i).2)
  inj := by
    intro i j he
    apply p.inj
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact Prod.ext (by simpa only using (show (p.cell i).1 = (p.cell j).1 from by
      have hi := h i
      have hj := h j
      change 3 - (p.cell i).1 = 3 - (p.cell j).1 at h1
      omega)) h2
  adj i j := by
    rw [← p.adj i j]
    have hi := h i
    have hj := h j
    unfold pointAdj consecutive
    dsimp only
    omega

def Trace.concat {k l : ℕ} (p : Trace k) (q : Trace l)
    (disjoint : ∀ i j, p.cell i ≠ q.cell j)
    (bridge : ∀ i j, pointAdj (p.cell i) (q.cell j) ↔ i.val + 1 = k ∧ j.val = 0) :
    Trace (k + l) where
  cell := Fin.append p.cell q.cell
  inj := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · intro h
      simp only [Fin.append_left] at h
      rw [p.inj h]
    · intro h
      simp only [Fin.append_left, Fin.append_right] at h
      exact (disjoint _ _ h).elim
    · intro h
      simp only [Fin.append_left, Fin.append_right] at h
      exact (disjoint _ _ h.symm).elim
    · intro h
      simp only [Fin.append_right] at h
      rw [q.inj h]
  adj i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simp only [Fin.append_left, p.adj, Fin.val_castAdd]
    · rw [Fin.append_left, Fin.append_right, bridge]
      simp only [consecutive, Fin.val_castAdd, Fin.val_natAdd]
      omega
    · rw [Fin.append_left, Fin.append_right, pointAdj_symm, bridge]
      simp only [consecutive, Fin.val_castAdd, Fin.val_natAdd]
      omega
    · simp only [Fin.append_right, q.adj, consecutive, Fin.val_natAdd]
      omega

structure BoundaryPath (w k : ℕ) where
  trace : Trace k
  inside : ∀ i, (trace.cell i).1 < 4 ∧ (trace.cell i).2 < w
  first : ∀ i, i.val = 0 → trace.cell i = (0, w - 1)
  last : ∀ i, i.val + 1 = k → trace.cell i = (3, w - 1)
  boundary : ∀ i, (trace.cell i).2 = w - 1 → (trace.cell i).1 ≠ 2

structure Arms (w a b : ℕ) where
  top : Trace a
  bot : Trace b
  topInside : ∀ i, (top.cell i).1 < 4 ∧ (top.cell i).2 < w
  botInside : ∀ i, (bot.cell i).1 < 4 ∧ (bot.cell i).2 < w
  distinct : ∀ i j, top.cell i ≠ bot.cell j
  separate : ∀ i j, ¬pointAdj (top.cell i) (bot.cell j)
  topFirst : ∀ i, i.val = 0 → top.cell i = (0, 0)
  botFirst : ∀ i, i.val = 0 → bot.cell i = (3, 0)
  topContact : ∀ i, (top.cell i).2 = 0 → (top.cell i).1 ≠ 2 → i.val = 0
  botContact : ∀ i, (bot.cell i).2 = 0 → (bot.cell i).1 ≠ 2 → i.val = 0

-- The missing row on the boundary leaves only one contact for this arm.
theorem arm_contact {w k l : ℕ} (p : BoundaryPath w k) (q : Trace l) (r : ℕ)
    (exit : Fin k) (entry : Fin l)
    (hx : p.trace.cell exit = (r, w - 1)) (he : q.cell entry = (r, 0))
    (hq : ∀ j, (q.cell j).2 = 0 → (q.cell j).1 ≠ 2 → j.val = entry.val)
    (i : Fin k) (j : Fin l) :
    pointAdj (p.trace.cell i) (shiftPoint w (q.cell j)) ↔ i = exit ∧ j = entry := by
  have hi := (p.inside i).2
  have hav : pointAdj (p.trace.cell i) (shiftPoint w (q.cell j)) ↔
      (p.trace.cell i).2 + 1 = w + (q.cell j).2 ∧ (p.trace.cell i).1 = (q.cell j).1 := by
    unfold pointAdj consecutive shiftPoint
    dsimp only
    omega
  rw [hav]
  constructor
  · rintro ⟨hc, hr⟩
    have hi' : (p.trace.cell i).2 = w - 1 := by omega
    have hj' : (q.cell j).2 = 0 := by omega
    have hn := p.boundary i hi'
    have hj : j = entry := Fin.ext (hq j hj' (hr ▸ hn))
    refine ⟨p.trace.inj (Prod.ext ?_ (hi'.trans (congrArg Prod.snd hx).symm)), hj⟩
    rw [hr, hj, he, hx]
  · rintro ⟨rfl, rfl⟩
    rw [hx, he]
    have hw := (p.inside i).2
    rw [hx] at hw
    dsimp only at hw ⊢
    omega

def attachLeft {w k a : ℕ} (p : BoundaryPath w k) (q : Trace a)
    (hk : 0 < k) (ha : 0 < a)
    (h0 : ∀ i, i.val = 0 → q.cell i = (0, 0))
    (hcontact : ∀ i, (q.cell i).2 = 0 → (q.cell i).1 ≠ 2 → i.val = 0) :
    Trace (a + k) :=
  Trace.concat (q.shift w).reverse p.trace
    (fun i j h => by
      have hb := (p.inside j).2
      have hh := congrArg Prod.snd h
      change w + (q.cell i.rev).2 = (p.trace.cell j).2 at hh
      omega)
    (fun i j => by
      rw [pointAdj_symm]
      change pointAdj (p.trace.cell j) (shiftPoint w (q.cell i.rev)) ↔ _
      rw [arm_contact p q 0 ⟨0, hk⟩ ⟨0, ha⟩ (p.first _ rfl) (h0 _ rfl) hcontact]
      simp only [Fin.ext_iff, Fin.val_rev]
      have hi := i.isLt
      omega)

-- Follow the top arm backwards, the old path forwards, and the bottom arm forwards.
def attached {w k l a b : ℕ} (p : BoundaryPath w k) (arms : Arms l a b)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) : Trace (a + k + b) :=
  Trace.concat (attachLeft p arms.top hk ha arms.topFirst arms.topContact) (arms.bot.shift w)
    (fun i j => by
      induction i using Fin.addCases with
      | left i =>
        simp only [attachLeft, Trace.concat, Fin.append_left, Trace.reverse, Trace.shift]
        intro he
        exact arms.distinct i.rev j (by simpa [shiftPoint, Prod.mk.injEq, Prod.ext_iff] using he)
      | right i =>
        simp only [attachLeft, Trace.concat, Fin.append_right, Trace.shift]
        intro he
        have hh := congrArg Prod.snd he
        change (p.trace.cell i).2 = w + (arms.bot.cell j).2 at hh
        have hi := (p.inside i).2
        omega)
    (fun i j => by
      induction i using Fin.addCases with
      | left i =>
        simp only [attachLeft, Trace.concat, Fin.append_left, Trace.reverse, Trace.shift]
        have h := arms.separate i.rev j
        have he : ¬pointAdj (shiftPoint w (arms.top.cell i.rev))
            (shiftPoint w (arms.bot.cell j)) := by
          exact fun ha => h ((shift_adj w _ _).mp ha)
        simp only [he, false_iff, Fin.val_castAdd]
        have hi := i.isLt
        omega
      | right i =>
        simp only [attachLeft, Trace.concat, Fin.append_right, Trace.shift]
        rw [arm_contact p arms.bot 3 ⟨k - 1, by omega⟩ ⟨0, hb⟩
          (p.last _ (by change k - 1 + 1 = k; omega)) (arms.botFirst _ rfl) arms.botContact]
        simp only [Fin.ext_iff, Fin.val_natAdd]
        omega)

theorem attached_inside {w k l a b : ℕ} (p : BoundaryPath w k) (arms : Arms l a b)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (i : Fin (a + k + b)) :
    ((attached p arms hk ha hb).cell i).1 < 4 ∧
      ((attached p arms hk ha hb).cell i).2 < w + l := by
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      simpa only [attached, attachLeft, Trace.concat, Trace.shift, Trace.reverse,
        Fin.append_left, shiftPoint] using
          And.intro (arms.topInside i.rev).1 (Nat.add_lt_add_left (arms.topInside i.rev).2 w)
    | right i =>
      simpa [attached, attachLeft, Trace.concat] using
        And.intro (p.inside i).1 (lt_of_lt_of_le (p.inside i).2 (Nat.le_add_right w l))
  | right i =>
    simpa only [attached, Trace.concat, Trace.shift, Fin.append_right, shiftPoint] using
      And.intro (arms.botInside i).1 (Nat.add_lt_add_left (arms.botInside i).2 w)

def traceFromCoordinates {k : ℕ} (f : Fin k → Point)
    (hDistinct : ∀ i j, f i = f j → i = j)
    (hAdj : ∀ i j, pointAdj (f i) (f j) ↔ consecutive i.val j.val) : Trace k :=
  ⟨f, hDistinct, hAdj⟩

def singleColumn : Trace 4 :=
  traceFromCoordinates ![(0, 0), (1, 0), (2, 0), (3, 0)] (by decide) (by decide)

def startBlock : BoundaryPath 2 6 where
  trace := traceFromCoordinates
    ![(0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (3, 1)] (by decide) (by decide)
  inside := by decide
  first := by decide
  last := by decide
  boundary := by decide

def blockB : Arms 3 3 5 where
  top := traceFromCoordinates ![(0, 0), (0, 1), (0, 2)] (by decide) (by decide)
  bot := traceFromCoordinates ![(3, 0), (2, 0), (2, 1), (2, 2), (3, 2)]
    (by decide) (by decide)
  topInside := by decide
  botInside := by decide
  distinct := by decide
  separate := by decide
  topFirst := by decide
  botFirst := by decide
  topContact := by decide
  botContact := by decide

def blockBOne : Arms 1 1 2 where
  top := traceFromCoordinates ![(0, 0)] (by decide) (by decide)
  bot := traceFromCoordinates ![(3, 0), (2, 0)] (by decide) (by decide)
  topInside := by decide
  botInside := by decide
  distinct := by decide
  separate := by decide
  topFirst := by decide
  botFirst := by decide
  topContact := by decide
  botContact := by decide

def blockBTwo : Arms 2 2 3 where
  top := traceFromCoordinates ![(0, 0), (0, 1)] (by decide) (by decide)
  bot := traceFromCoordinates ![(3, 0), (2, 0), (2, 1)] (by decide) (by decide)
  topInside := by decide
  botInside := by decide
  distinct := by decide
  separate := by decide
  topFirst := by decide
  botFirst := by decide
  topContact := by decide
  botContact := by decide

def blockC : Arms 5 1 13 where
  top := traceFromCoordinates ![(0, 0)] (by decide) (by decide)
  bot := traceFromCoordinates
    ![(3, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2), (0, 3),
      (0, 4), (1, 4), (2, 4), (2, 3), (3, 3), (3, 2)] (by decide) (by decide)
  topInside := by decide
  botInside := by decide
  distinct := by decide
  separate := by decide
  topFirst := by decide
  botFirst := by decide
  topContact := by decide
  botContact := by decide

theorem blockB_top_row (i : Fin 3) : (blockB.top.cell i).1 ≠ 1 := by
  fin_cases i <;> decide

theorem blockB_bot_row (i : Fin 5) : (blockB.bot.cell i).1 ≠ 1 := by
  fin_cases i <;> decide

theorem attached_B_no_row_one {w k : ℕ} (p : BoundaryPath w k) (hk : 0 < k)
    (i : Fin (3 + k + 5)) (hi : ((attached p blockB hk (by decide) (by decide)).cell i).2 =
      w + 2) :
    ((attached p blockB hk (by decide) (by decide)).cell i).1 ≠ 1 := by
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      simpa only [attached, attachLeft, Trace.concat, Trace.reverse, Trace.shift,
        Fin.append_left, shiftPoint] using blockB_top_row i.rev
    | right i =>
      simp only [attached, attachLeft, Trace.concat, Fin.append_left, Fin.append_right] at hi
      have h := (p.inside i).2
      omega
  | right i =>
    simpa only [attached, Trace.concat, Trace.shift, Fin.append_right, shiftPoint] using
      blockB_bot_row i

-- Reflect and reverse after a full block to restore the boundary invariant.
def extendBlock {w k : ℕ} (p : BoundaryPath w k) (hk : 0 < k) :
    BoundaryPath (w + 3) (3 + k + 5) := by
  let q := attached p blockB hk (by decide) (by decide)
  have hq := attached_inside p blockB hk (by decide) (by decide)
  refine ⟨(q.flip (fun i => (hq i).1)).reverse, ?_, ?_, ?_, ?_⟩
  · intro i
    change 3 - (q.cell i.rev).1 < 4 ∧ (q.cell i.rev).2 < w + 3
    exact ⟨by omega, (hq i.rev).2⟩
  · intro i hi
    have hrev : i.rev = (4 : Fin 5).natAdd (3 + k) := by
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_natAdd]
      change 3 + k + 5 - (i.val + 1) = 3 + k + 4
      omega
    change (3 - (q.cell i.rev).1, (q.cell i.rev).2) = _
    rw [hrev]
    simp only [q, attached, Trace.concat, Trace.shift, Fin.append_right, shiftPoint]
    change (0, w + 2) = (0, w + 3 - 1)
    congr 1
  · intro i hi
    have hrev : i.rev = ((0 : Fin 3).castAdd k).castAdd 5 := by
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_castAdd]
      change 3 + k + 5 - (i.val + 1) = 0
      omega
    change (3 - (q.cell i.rev).1, (q.cell i.rev).2) = _
    rw [hrev]
    simp only [q, attached, attachLeft, Trace.concat, Trace.shift, Trace.reverse,
      Fin.append_left, shiftPoint]
    change (3, w + 2) = (3, w + 3 - 1)
    congr 1
  · intro i hi
    change (q.cell i.rev).2 = w + 3 - 1 at hi
    change 3 - (q.cell i.rev).1 ≠ 2
    have h := attached_B_no_row_one p hk i.rev (by
      change (q.cell i.rev).2 = w + 2
      omega)
    change (q.cell i.rev).1 ≠ 1 at h
    omega

def repeatBlocks : (q : ℕ) → BoundaryPath (2 + 3 * q) (6 + 8 * q)
  | 0 => startBlock
  | q + 1 => by
    have p := extendBlock (repeatBlocks q) (by omega)
    have hw : 2 + 3 * q + 3 = 2 + 3 * (q + 1) := by omega
    have hk : 3 + (6 + 8 * q) + 5 = 6 + 8 * (q + 1) := by omega
    exact hw ▸ hk ▸ p

theorem repeated_witness (q : ℕ) :
    Nonempty (SimpleGraph.pathGraph (6 + 8 * q) ↪g grid 4 (2 + 3 * q)) := by
  let p := repeatBlocks q
  exact ⟨embeddingOfTrace p.trace p.inside⟩

theorem B_one_witness (q : ℕ) :
    Nonempty (SimpleGraph.pathGraph (9 + 8 * q) ↪g grid 4 (3 + 3 * q)) := by
  let p := repeatBlocks q
  let tr := attached p blockBOne (by omega) (by decide) (by decide)
  have e := embeddingOfTrace tr (attached_inside p blockBOne (by omega) (by decide) (by decide))
  have hw : 2 + 3 * q + 1 = 3 + 3 * q := by omega
  have hk : 1 + (6 + 8 * q) + 2 = 9 + 8 * q := by omega
  exact ⟨hw ▸ hk ▸ e⟩

theorem B_two_witness :
    Nonempty (SimpleGraph.pathGraph 11 ↪g grid 4 4) :=
  ⟨embeddingOfTrace (attached startBlock blockBTwo (by decide) (by decide) (by decide))
    (attached_inside startBlock blockBTwo (by decide) (by decide) (by decide))⟩

theorem C_witness (q : ℕ) :
    Nonempty (SimpleGraph.pathGraph (20 + 8 * q) ↪g grid 4 (7 + 3 * q)) := by
  let p := repeatBlocks q
  let tr := attached p blockC (by omega) (by decide) (by decide)
  have e := embeddingOfTrace tr (attached_inside p blockC (by omega) (by decide) (by decide))
  have hw : 2 + 3 * q + 5 = 7 + 3 * q := by omega
  have hk : 1 + (6 + 8 * q) + 13 = 20 + 8 * q := by omega
  exact ⟨hw ▸ hk ▸ e⟩

theorem sharp_witness (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (SimpleGraph.pathGraph (upperValue n) ↪g grid 4 n) := by
  by_cases h1 : n = 1
  · subst n
    exact ⟨embeddingOfTrace singleColumn (by decide)⟩
  let q := (n - 2) / 3
  have hn2 : 2 ≤ n := by omega
  have hrem : (n - 2) % 3 = 0 ∨ (n - 2) % 3 = 1 ∨ (n - 2) % 3 = 2 := by omega
  rcases hrem with h0 | h1' | h2
  · have hw : n = 2 + 3 * q := by dsimp [q]; omega
    have hv : upperValue n = 6 + 8 * q := by
      unfold upperValue
      split <;> dsimp [q] at * <;> omega
    rw [hv, hw]
    exact repeated_witness q
  · have hw : n = 3 + 3 * q := by dsimp [q]; omega
    have hv : upperValue n = 9 + 8 * q := by
      unfold upperValue
      split <;> dsimp [q] at * <;> omega
    rw [hv, hw]
    exact B_one_witness q
  · by_cases h4 : n = 4
    · subst n
      exact B_two_witness
    · have hw : n = 7 + 3 * (q - 1) := by dsimp [q]; omega
      have hv : upperValue n = 20 + 8 * (q - 1) := by
        simp only [upperValue, if_neg h4, Nat.sub_zero]
        dsimp [q]
        omega
      rw [hv, hw]
      exact C_witness (q - 1)

theorem upperValue_formula (n : ℕ) :
    upperValue n = a047408 (n + 1) - (if n = 4 then 1 else 0) := by
  have hf : (8 * n + 4) / 3 = a047408 (n + 1) := by
    simp only [a047408, Nat.add_sub_cancel]
    split
    · omega
    · split <;> omega
  simp only [upperValue, hf]

theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    T 4 n = a047408 (n + 1) - (if n = 4 then 1 else 0) := by
  intro n hn
  rw [← upperValue_formula]
  apply IsGreatest.csSup_eq
  refine ⟨sharp_witness n hn, ?_⟩
  rintro k ⟨e⟩
  exact embedded_upper hn e

end OMA.S_oeis_a360917

theorem OMA.solution : type_of% @OMA.S_oeis_a360917.main :=
  OMA.S_oeis_a360917.main_proof
