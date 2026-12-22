import IGBlueprint.Lib.N19_4FinInj
import IGBlueprint.Lib.N19_4FinDefs
import IGBlueprint.Lib.N19_3Fin
import IGBlueprint.Lib.N3_2Cancel

/-!
# Node 19.4: the weights which are not negative

`star_compl`: by 19.3 the reversed reflection of the chord with weights `0 ≤ l, r ≤ crit K` has the weights
`crit K - l`, `crit K - r`. `band`: since the law determines the weights, it is invariant only if both are
`crit K / 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath star_map ordered_adj adj_mirror mapsTo_exchange continuous_antiExchange
  exchange_exchange)

/-- The complementary word of an adjacent word. -/
theorem compl_adj (K l r : ℝ) :
    (Word.adjacent l r).complement K = Word.adjacent (crit K - r) (crit K - l) := by
  have hL : (Word.adjacent l r).total .left = l := Fin.sum_univ_one (fun i => ((Word.adjacent l r).left.get i).2)
  have hR : (Word.adjacent l r).total .right = r := Fin.sum_univ_one (fun i => ((Word.adjacent l r).right.get i).2)
  have f1 : ((Word.adjacent l r).atSide .left).filter (fun m => m.1 ≠ 0) = [] := by
    show List.filter _ [((0 : ℝ), l)] = []
    simp
  have f2 : ((Word.adjacent l r).atSide .right).filter (fun m => m.1 ≠ 0) = [] := by
    show List.filter _ [((0 : ℝ), r)] = []
    simp
  unfold Word.complement Word.complementSide
  rw [hL, hR, f1, f2]
  rfl

/-- **The reversed reflection has the complementary weights.** -/
theorem star_compl {K l r : ℝ} (hK : 8 ≤ K) (hl : 0 ≤ l) (hr : 0 ≤ r) (hl' : l ≤ crit K) (hr' : r ≤ crit K) :
    (adjLaw K l r).map starPath = adjLaw K (crit K - l) (crit K - r) := by
  have hK0 : 0 < K := by linarith
  have hcum : ∀ s x, 0 ≤ x → (Word.adjacent l r).cum s x = s.select l r := fun s x hx => by
    cases s
    · exact N7_1.cum_adj_left _ _ hx
    · exact N7_1.cum_adj_right _ _ hx
  have hw : (Word.adjacent l r).filling K := by
    refine ⟨N7_1.legal_adj (by linarith) (by linarith), fun s x hx => ?_⟩
    rw [hcum s x hx]; cases s <;> assumption
  have hn : (Word.adjacent l r).nonneg := fun s x hx => by
    rw [hcum s x hx]; cases s <;> assumption
  have h1 := N19_3Fin.n19_3 K hK _ hw hn half (pt 0) pole id N17_2Close.stripChart_id
  rw [compl_adj] at h1
  have e1 : chordIn id K (Word.adjacent l r) = adjLaw K l r := N1_1.inChart_id _
  rw [e1] at h1
  rw [star_map, show (adjLaw K l r).map Curve.rev = backwards (adjLaw K l r) from rfl, h1]
  show inChart antiExchange (inChart (id ∘ exchange) (adjLaw K (crit K - r) (crit K - l))) = _
  rw [Function.id_comp, N17_2Comp.inChart_inChart (P := adjLaw K (crit K - r) (crit K - l))
    (N3_2.ae_trace hK0 (ordered_adj _ _)) continuous_antiExchange.continuousOn
    N17_2Rev.continuous_exchange.continuousOn mapsTo_exchange]
  have e : antiExchange ∘ exchange = mirror := funext fun x => congrArg mirror (exchange_exchange x)
  rw [e]
  exact adj_mirror K _ _ hK0

/-- **The band of weights.** -/
theorem band : Band := by
  intro K l r hK hl hr hl' hr'
  have hK0 : 0 < K := by linarith
  rw [Sym, star_compl hK hl hr hl' hr']
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := adj_inj hK0 (sub_nonneg.2 hl') (sub_nonneg.2 hr') hl hr h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    congr 1 <;> linarith

end IGBlueprint.Lib.N19_4Fin
