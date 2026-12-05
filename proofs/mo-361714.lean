import OMAStatements.S_mo_361714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361714.main := by
  intro n h a b c ha hb hc
  have hn : FermatLastTheoremFor n :=
    h.elim (fun h3 => fermatLastTheoremThree.mono h3) (fun h4 => fermatLastTheoremFour.mono h4)
  exact hn a b c ha.ne' hb.ne' hc.ne'
