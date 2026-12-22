import IGBlueprint.Lib.N19_3FinDefs
import IGBlueprint.Lib.N17_2Close

/-!
# Node 19.3 from its steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.N19_1Rep (ccl)
open IGBlueprint.Lib.N19_1Cor (swap_swap)

attribute [-instance] curveTopology

variable {K : ℝ} {w v : Word}

local notation "cl" => closure (half : Set Sph)

theorem nice_id : Nice id := ⟨half, pt 0, pole, Subset.rfl, Or.inl N17_2Close.stripChart_id⟩

theorem inChart_id (μ : Measure Curve) : inChart id μ = μ := by
  have : (fun c : Curve => c.map id) = id := funext fun c => N15_8Fin.map_ident c fun _ => rfl
  rw [inChart, this, Measure.map_id]

theorem prob_star (hK : 0 < K) (hw : w.ordered) : IsProbabilityMeasure ((chordal K w).map starPath) := by
  have := StageLaw.isProbabilityMeasure_chordal hK hw
  exact (Measure.isProbabilityMeasure_map_iff N3_2.measurable_starPath.aemeasurable).2 inferInstance

theorem close_all (hm : MoveStep) (hK : 8 ≤ K) {ε : ℝ} (hε : 0 < ε) : ∀ m, Close K ε m := by
  have hK0 : 0 < K := by linarith
  intro m
  induction m with
  | zero =>
    intro w v h g hg
    have := prob_star hK0 h.fillL.1.1
    have := StageLaw.isProbabilityMeasure_chordal hK0 h.fillR.1.1
    have : IsProbabilityMeasure (inChart g ((chordal K w).map starPath)) := by unfold inChart; infer_instance
    have : IsProbabilityMeasure (inChart g (chordal K v)) := by unfold inChart; infer_instance
    exact N17_2Raw.coupledOn_zero ε _ _
  | succ m ih => exact hm K hK ε hε m ih

/-- **The reversed and reflected chord is the chord of the mate.** -/
theorem mate_law (hm : MoveStep) (hK : 8 ≤ K) (h : Mate K w v) : (chordal K w).map starPath = chordal K v := by
  have hK0 : 0 < K := by linarith
  have := prob_star hK0 h.fillL.1.1
  have := StageLaw.isProbabilityMeasure_chordal hK0 h.fillR.1.1
  refine N17_2Couple.eq_of_couplings _ _ (N17_2Raw.couplings_of_coupledOn _ _ fun ε hε m => ?_)
  have h1 := close_all hm hK hε m w v h id nice_id
  rwa [inChart_id, inChart_id] at h1

theorem anti_eq (z : Sph) : antiExchange z = exchange (mirror z) := by
  induction z using OnePoint.rec with
  | infty => exact N3_2.anti_pole.trans N6_3.exchange_pole.symm
  | coe z =>
    show mirror (exchange (pt z)) = exchange (mirror (pt z))
    by_cases hz : z = 0
    · rw [hz, show mirror (pt 0) = pt 0 by show pt (-(star (0 : ℂ))) = pt 0; simp, N6_3.exchange_zero]; rfl
    · rw [N6_3.exchange_pt hz, show mirror (pt z) = pt (-(star z)) from rfl,
        N6_3.exchange_pt (neg_ne_zero.2 (star_ne_zero.2 hz))]
      show pt (-(star (-z⁻¹))) = pt (-(-(star z))⁻¹)
      congr 1
      simp [inv_neg]

/-- **Node 19.3 from its steps.** -/
theorem n19_3_of (hm : MoveStep) (hc : CompStep) (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (hn : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    backwards (chordIn f K w) = chordIn (f ∘ exchange) K (w.complement K) := by
  have hK0 : 0 < K := by linarith
  have hM := hc K hK w hw hn
  have h1 := mate_law hm hK hM
  have hfc := hf.1.1.2
  have ho : (w.complement K).ordered := by
    have := N15_3.ordered_swap hM.fillR.1.1
    rwa [swap_swap] at this
  have ht := N3_2.ae_trace hK0 hw.1.1
  have ht' := N3_2.ae_trace hK0 hM.fillR.1.1
  have e1 : chordal K (w.complement K) = inChart mirror (chordal K (w.complement K).swap) := by
    rw [← N19_1Rep.chord_swap hK0 hM.fillR.1.1, swap_swap]
  have hfe : ContinuousOn (f ∘ exchange) cl := hfc.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  have hfm : ContinuousOn ((f ∘ exchange) ∘ mirror) cl :=
    hfe.comp N3_2.continuous_mirror.continuousOn N19_1Rep.mirror_maps
  have hstar : ∀ c : Curve, c.trace ⊆ cl → (starPath c).trace ⊆ cl := fun c hc => by
    show (c.rev.map antiExchange).trace ⊆ cl
    rw [N6_3Fin.map_trace_of N3_2.continuous_antiExchange]
    rintro _ ⟨z, hz, rfl⟩
    exact N3_2.mapsTo_mirror (N17_2Raw.mapsTo_exchange (N17_2Raw.trace_rev_subset isClosed_closure hc hz))
  rw [chordIn, chordIn, e1, N19_1Rep.inChart_comp ht' N3_2.continuous_mirror.continuousOn N19_1Rep.mirror_maps hfe, ← h1]
  have m1 : AEMeasurable (fun c : Curve => c.map f) (chordal K w) := N17_2Chart.aemeasurable_map ccl hfc ht
  have m2 : AEMeasurable (fun c : Curve => c.map ((f ∘ exchange) ∘ mirror)) ((chordal K w).map starPath) :=
    N17_2Chart.aemeasurable_map ccl hfm (by rw [h1]; exact ht')
  unfold backwards inChart
  rw [AEMeasurable.map_map_of_aemeasurable N17_2Rev.continuous_rev.measurable.aemeasurable m1,
    AEMeasurable.map_map_of_aemeasurable m2 N3_2.measurable_starPath.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [ht] with c hc
  show (c.map f).rev = (c.rev.map antiExchange).map ((f ∘ exchange) ∘ mirror)
  have hcr : c.rev.trace ⊆ cl := N17_2Raw.trace_rev_subset isClosed_closure hc
  rw [N3_2.rev_map ccl hc hfc, N17_2Chart.map_map ccl ccl hcr N3_2.continuous_antiExchange.continuousOn
    (fun z hz => N3_2.mapsTo_mirror (N17_2Raw.mapsTo_exchange hz)) hfm]
  refine N17_2Chart.map_congr hcr fun z _ => ?_
  show f z = f (exchange (mirror (antiExchange z)))
  rw [← anti_eq, N3_2.anti_invol]

end IGBlueprint.Lib.N19_3Fin
