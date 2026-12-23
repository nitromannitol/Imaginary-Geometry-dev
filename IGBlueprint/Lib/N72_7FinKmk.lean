import IGBlueprint.Lib.N72_7FinKmkOne
import IGBlueprint.Lib.N72_7FinFmk

/-!
# Node 72.7, `MarkovP`: the strong Markov property at the landings with the mark at the tip

The pair after the collision has the law of the word of the collision, whose marks are all at the driver (`N72_4Fin.given_fut`). For such a word `badP_ae` holds at each stop
`stp s n` (`s` a level in `ℚ`, `n` a natural number), and each landing `t` of `s` is the stop `stp s n` for `n > t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kmk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_2Fin
open _root_.IGBlueprint.Lib.N21_3 (Cset)
open IGBlueprint.Lib.N21_2Fin (radC_of_mem)
open IGBlueprint.Lib.N72_3Fin (Fit T used72)
open IGBlueprint.Lib.N72_4Fin (fut rcd)
open IGBlueprint.Lib.N72_7Fin.Fnr (aft)
open IGBlueprint.Lib.N72_7Fin.Fkr (MarkovP)
open IGBlueprint.Lib.N72_7Fin.Fmk (At mg mg_eq at_fut)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **The strong Markov property at the landings with the mark at the tip.** -/
theorem markovP : MarkovP := fun p hp 𝒜 hA hU => by
  have := N72_4Fin.prob_marked hp
  obtain ⟨ε, hε, -, hgood⟩ := N72_4Fin.ae_goodW hp
  have h1 : ∀ᵐ x ∂markedLaw p, Good (markedWord p) ε p.K (-p.b / Real.sqrt p.K) x.1 ∧ AllGen x.1.W :=
    N72_3Fin.pairStep p hp _ (hgood.and ((N72_3Fin.ae_all used72 hp).mono fun r h => h.2.gen))
  have key : ∀ (s : ℚ) (n : ℕ), ∀ᵐ x ∂markedLaw p, rcd p x ∈ {z : N72_3Fin.Rec | At z.2.2 ε 0 ∧ z.2.2.total = p.c} →
      (rcd p x, fut p x) ∉ {z : N72_3Fin.Rec × DiskPair | z.2 ∈ BadP p 𝒜 s n} := fun s n =>
    N72_3Fin.giv_out (N72_4Fin.given_fut used72 hp) (measurable_snd (meas_badP hA s n)) fun z hz => badP_ae hp hA hU hz.1 hz.2 s n
  filter_upwards [h1, ae_all_iff.2 fun s => ae_all_iff.2 (key s)] with x ⟨hg, hgen⟩ hk hf s _ t ht hgap
  have hC : (fut p x).1 ∈ Cset := ⟨hg.contW.comp (continuous_const.add continuous_id), fun i => (hg.contV i).comp (continuous_const.add continuous_id)⟩
  have hgen' : AllGen (fut p x).1.W := N28_1Fin.allGen_shift hgen (T p x.1)
  have hC' : (fut p x).1.rest t ∈ Cset := ⟨hC.1.comp (continuous_const.add continuous_id), fun i => (hC.2 i).comp (continuous_const.add continuous_id)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have h2 := hk s n (at_fut hε hg hf)
  have h3 : (mg ((fut p x).1.rest t), (aft p (fut p x) t).2) ∈ 𝒜 := by
    by_contra h4
    refine h2 ⟨?_, ?_⟩
    · rw [radC_of_mem hC, stp_eq hgen', lanP_stop hgen' ht hn]; exact hgap
    · rw [radC_of_mem hC, stp_eq hgen', lanP_stop hgen' ht hn]; exact h4
  have e1 : (mg ((fut p x).1.rest t)).W = ((fut p x).1.rest t).W := by rw [mg_eq hC']
  have e2 : (mg ((fut p x).1.rest t)).life = ((fut p x).1.rest t).life := by rw [mg_eq hC']
  exact ⟨(mg ((fut p x).1.rest t), (aft p (fut p x) t).2), e1, e2, rfl, h3⟩

end IGBlueprint.Lib.N72_7Fin.Kmk
