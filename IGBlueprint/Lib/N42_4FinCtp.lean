import IGBlueprint.Lib.N42_4FinSwo
import IGBlueprint.Lib.N47_2FinPieRay
import IGBlueprint.Lib.N47_2FinTipAsm

/-!
# Node 42.4: the tips of walks lie on the chord

`outer_tip`: by node 42.2 the tip of a walk with ordinary angles from the outward data of the critical pair lies on the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_3Fin (chord)
open IGBlueprint.Lib.N47_2Fin (Open42_2 ret_out)
open IGBlueprint.Lib.N47_2Fin.Pie (out_law)

variable {K : ℝ} {v : BoundaryPlan}

/-- Node 42.2 for the target `∞` and the start `0`. -/
theorem comp_pole {w : Word} {f : SphereMap} (h : N47_2Fin.tipComparison K w pole 0 v f) : ∀ᵐ h ∂w.field K,
    (Outward.result (dual K) (w.outerSteps K) v (centeredOut (dual K) h)).insideTip →
      ((Outward.result (dual K) (w.outerSteps K) v (centeredOut (dual K) h)).state.past.map (f ∘ exchange)).finish ∈
        ((graphPath K w h).map f).trace := by
  have e1 : ∀ g : HField, moveField hWin ((0 : ℝ) : ℂ) 0 g = g := fun g => N47_2FinTip.pull_zero g
  have e2 : f ∘ id ∘ exchange ∘ translate ((0 : ℝ) : ℂ) = f ∘ exchange := by
    funext z; show f (exchange (translate ((0 : ℝ) : ℂ) z)) = _
    rw [N42_3Fin.translate_zero]; rfl
  have e3 : ∀ h, N47_2Fin.targetBranch K w pole h = graphPath K w h := fun h => by
    unfold N47_2Fin.targetBranch
    rw [ite_eq_right (show ¬ pole = pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]
  unfold N47_2Fin.tipComparison at h
  simp only [ite_true, e1, e2, e3, N47_2FinTip.moved_zero] at h
  have h2 := ae_imp_of_ae_restrict (h (Or.inl rfl)).2.1
  filter_upwards [h2] with g h3 h4
  exact (h3 h4).2.2.1

theorem outer_tip (h42 : Open42_2) (hK : 4 < K) (hv : v.strict) : ∀ᵐ g ∂((criticalPair K).outerSteps K).law,
    (chord K (criticalPair K) g).trace ⊆ closure half →
    (Outward.result (dual K) ((criticalPair K).outerSteps K) v g).state.past.trace ⊆ closure half →
      (Outward.result (dual K) ((criticalPair K).outerSteps K) v g).insideTip →
        (Outward.result (dual K) ((criticalPair K).outerSteps K) v g).state.past.finish ∈ (chord K (criticalPair K) g).trace := by
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hP := N7_1F.isProb_word K (criticalPair K)
  have hpole : pole ∈ frontier half := N17_2Far.pole_mem_frontier
  have h2 := comp_pole (h42 K (criticalPair K) disc _ _ pole (roundIn Complex.I) 0 v hK (crit_legal hK) (N47_2Fin.strip_roundIn hI)
    hpole (OnePoint.infty_ne_coe _) (fun h => absurd h (by simp)) hv)
  obtain ⟨m1, m2⟩ := out_law K (criticalPair K)
  rw [← m2]
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine N27_3Fin.ae_map_std' (N24_2Fin.stdAe_std _) m1 (N24_2Fin.stdAe_std _) ?_
  filter_upwards [h2] with h h3 c1 c2 c3
  have h4 := h3 c3
  set q := (Outward.result (dual K) ((criticalPair K).outerSteps K) v (centeredOut (dual K) h)).state.past
  have hq : chord K (criticalPair K) (centeredOut (dual K) h) = (graphPath K (criticalPair K) h).map exchange := by
    unfold N42_3Fin.chord
    rw [N42_3Fin.signedIn_eq]
    exact congrArg (fun x => (graphPath K (criticalPair K) x).map exchange) (ret_out (dual K) h)
  rw [hq] at c1 ⊢
  have t1 : ((graphPath K (criticalPair K) h).map exchange).trace = exchange '' (graphPath K (criticalPair K) h).trace :=
    N6_3Fin.map_trace_of N17_2Rev.continuous_exchange _
  have c4 : (graphPath K (criticalPair K) h).trace ⊆ closure half := fun z hz => by
    have h5 : exchange z ∈ closure half := c1 (by rw [t1]; exact ⟨z, hz, rfl⟩)
    rw [← N3_2.exchange_exchange z]; exact N17_2Raw.mapsTo_exchange h5
  have hc := N47_2Fin.continuousOn_roundIn hI
  rw [(N7_3Fin.map_facts c2 (f := roundIn Complex.I ∘ exchange)
    (hc.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange)).2.1, (N7_3Fin.map_facts c4 hc).2.2] at h4
  obtain ⟨z, hz, h5⟩ := h4
  have h6 := N47_2Fin.injOn_roundIn hI (c4 hz) (N17_2Raw.mapsTo_exchange (subset_closure c3.1)) h5
  rw [t1]
  exact ⟨z, hz, by rw [h6]; exact N3_2.exchange_exchange _⟩

end IGBlueprint.Lib.N42_4Fin
