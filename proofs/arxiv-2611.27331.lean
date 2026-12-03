import OMAStatements.S_arxiv_2611_27331

open OMA.S_arxiv_2611_27331

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331.main := by
  intro E W V _ _ _ _ B A Adual hspan
  have kill (z : V →ₗ[ℂ] V) (hA : z.comp A = 0)
      (hB : ∀ e, z.comp (B e) = (B e).comp z) : z = 0 := by
    have hw (w : List E) (u : W) : z (wordAction (fun e => B e) w (A u)) = 0 := by
      induction w with
      | nil => exact LinearMap.congr_fun hA u
      | cons e w ih =>
        change z (B e (wordAction (fun e => B e) w (A u))) = 0
        rw [show z (B e (wordAction (fun e => B e) w (A u))) =
            B e (z (wordAction (fun e => B e) w (A u))) from LinearMap.congr_fun (hB e) _, ih, map_zero]
    have hle : Submodule.span ℂ (Set.range fun wu : List E × W =>
        wordAction (fun e => B e) wu.1 (A wu.2)) ≤ LinearMap.ker z :=
      Submodule.span_le.mpr (by
        rintro v ⟨⟨w,u⟩,hv⟩
        exact LinearMap.mem_ker.mpr (hv ▸ hw w u))
    apply LinearMap.ext
    intro v
    exact LinearMap.mem_ker.mp (hle (hspan.symm ▸ Submodule.mem_top))
  refine ⟨?_,fun z hA hB _ => kill z hA hB⟩
  intro g hA hB _
  have e : g.toLinearMap - LinearMap.id = 0 := kill _ (by
    rw [LinearMap.sub_comp, hA, LinearMap.id_comp, sub_self]) (fun e => by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, hB, LinearMap.comp_id, LinearMap.id_comp])
  ext v
  exact LinearMap.congr_fun (sub_eq_zero.mp e) v
