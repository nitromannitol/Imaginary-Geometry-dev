import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N47_3FinEar
import IGBlueprint.Lib.N47_3FinLgs
import IGBlueprint.Lib.N42_4FinStr

/-!
# Node 47.4, `InStep`: a run inside a closed set

`run_in`: the path of a plan stays in a closed set `T` when `T` contains the points of the active pieces at the times inside the half-plane and the
points of the pieces along the boundary, as long as the path before them is in `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {b : Steps} {v : BoundaryPlan} {h : HField}

/-- The points of an active piece are limits of its earlier points inside the half-plane. -/
theorem strand_in {T : Set Sph} (hT : IsClosed T) {F : SphereMap} (hF : ContinuousOn F (closure half)) {w : Word} {a : Stage} (ha : Reg w a)
    {τ : ℝ≥0∞} (hτ : τ ≤ a.life) (h : ∀ r : ℝ≥0, (r : ℝ≥0∞) < τ → a.η r ∈ H → F (pt (a.η r)) ∈ T) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ τ) :
    F (pt (a.η t)) ∈ T := by
  have hc : Continuous fun r : ℝ≥0 => F (pt (a.η r)) :=
    hF.comp_continuous (OnePoint.continuous_coe.comp ha.cont) fun r => N47_3Fin.mem_cl (N47_3Fin.eta_im ha r)
  refine hT.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds (hc.continuousAt.preimage_mem_nhds hU) ⟨0, ht0⟩
  obtain ⟨r, hr, hr'⟩ := N42_4Fin.strand_int ha hl (ht.trans hτ)
  exact ⟨_, hl' ⟨hr.1, hr.2.le⟩, h r ((ENNReal.coe_lt_coe.2 hr.2).trans_le ht) hr'⟩

/-- **A run inside a closed set.** -/
theorem run_in (hk : flowing k) (hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π) (hP : N42_1Fin.Path k b v h) {T : Set Sph} (hT : IsClosed T)
    (h0 : pt 0 ∈ T) (hp : pole ∈ T)
    (hf : ∀ n i, ¬ (Outward.atStage k b v h n).ended v → v[(Outward.atStage k b v h n).index]? = some i →
      (Outward.atStage k b v h n).state.runs k i.θ → ∀ r : ℝ≥0, (r : ℝ≥0∞) < ftime (Outward.atStage k b v h n) k i →
        ((Outward.atStage k b v h n).state.strand k i.θ).η r ∈ H →
          (Outward.atStage k b v h n).state.chart (pt (((Outward.atStage k b v h n).state.strand k i.θ).η r)) ∈ T)
    (hw : ∀ n i, ¬ (Outward.atStage k b v h n).ended v → v[(Outward.atStage k b v h n).index]? = some i →
      ¬ (Outward.atStage k b v h n).state.runs k i.θ → (Outward.atStage k b v h n).state.past.trace ⊆ T →
        ∀ x ∈ (wside (Outward.atStage k b v h n) k i).ray,
          (∀ z ∈ ((Outward.atStage k b v h n).state.turn k i.θ).sites (wside (Outward.atStage k b v h n) k i),
            z ∈ (wside (Outward.atStage k b v h n) k i).ray →
              (wside (Outward.atStage k b v h n) k i).sign * x ≤ (wside (Outward.atStage k b v h n) k i).sign * z) →
          (Outward.atStage k b v h n).state.chart (realPt x) ∈ T) (n : ℕ) :
    (Outward.atStage k b v h n).state.past.trace ⊆ T := by
  induction n with
  | zero =>
    intro p hp'
    have h1 : p = realPt 0 := N47_2Fin.Pie.const_eq hp'
    rw [h1, N7_3Fin.realPt_zero]; exact h0
  | succ n ih =>
    rw [atStage_succ]
    set c := Outward.atStage k b v h n with hc
    by_cases he : c.ended v
    · rw [step_ended he]; exact ih
    obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    obtain ⟨hfit, -⟩ := (hP.st n).live hd
    have htip : c.state.chart (pt 0) ∈ T := by rw [hfit.geo.tip]; exact ih (N7_3Fin.finish_mem _)
    by_cases hr : c.state.runs k i.θ
    · have hg := (hP.launch n i hidx hr).ok
      have key : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ftime c k i → c.state.chart (pt ((c.state.strand k i.θ).η t)) ∈ T := by
        intro t ht
        rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with e | e
        · obtain rfl : (0 : ℝ≥0) = t := e
          rw [hg.reg.gen.1.1]; exact htip
        · exact strand_in hT hfit.geo.cont hg.reg (min_le_right _ _) (hf n i he hidx hr) e ht
      rw [step_flow he hidx hr]
      rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        have ht' : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
          rw [ENNReal.coe_toNNReal ht.ne]; exact min_le_right _ _
        refine ((flow_fit hk hu hfit hi hg ht').2).subset.trans (union_subset ih ?_)
        rw [N42_4Fin.seg_trace hg.reg]
        rintro _ ⟨_, ⟨t, ht1, rfl⟩, rfl⟩
        exact key t (by rw [← ENNReal.coe_toNNReal ht.ne]; exact ENNReal.coe_le_coe.2 ht1)
      · rw [flow_top ht]
        have hl : (c.state.strand k i.θ).life = ⊤ := top_le_iff.1 (ht ▸ min_le_right _ _)
        refine ((flow_path hk hfit hi hg hl).2.2).subset.trans (union_subset ih ?_)
        rintro _ ⟨p, hp1, rfl⟩
        rcases N47_3Fin.top_pt hg.reg hl hp1 with rfl | ⟨s, rfl⟩
        · rw [hfit.geo.inf]; exact hp
        · exact key s (by rw [ht]; exact le_top)
    · have hn : ¬ (c.state.turn k i.θ).ready := fun h1 => hr ⟨hd, h1⟩
      have hcum := wside_dead (turnW_ordered hfit.ord _) hn
      have hx := hw n i he hidx hr ih
      rw [step_walk he hidx hr]
      rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        refine ((walk_fit hk hu hfit hi hcum wend_nonneg fun x hx hx' => wend_free hx hx').2).subset.trans (union_subset ih ?_)
        rw [linePiece_trace wend_nonneg]
        rintro _ ⟨_, ⟨x, ⟨h1, h2⟩, rfl⟩, rfl⟩
        rcases h1.eq_or_lt with h3 | h3
        · rw [(mul_eq_zero.1 h3.symm).resolve_left (N7_3Fin.sign_ne _), N7_3Fin.realPt_zero]; exact htip
        · exact hx x h3 fun z hz hz' => h2.trans (wend_free hz hz')
      · have hfree : ∀ z ∈ (c.state.turn k i.θ).sites (wside c k i), z ∉ (wside c k i).ray := fun z hz hz' =>
          absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top)
        rw [walk_top ht]
        refine ((walk_ray hk hfit hi hcum hfree).2.2).subset.trans (union_subset ih ?_)
        rw [N7_3Fin.alongRay_trace]
        rintro _ ⟨_, rfl | ⟨x, h1, rfl⟩, rfl⟩
        · rw [hfit.geo.inf]; exact hp
        · rcases (show 0 ≤ _ * x from h1).eq_or_lt with h3 | h3
          · rw [(mul_eq_zero.1 h3.symm).resolve_left (N7_3Fin.sign_ne _), N7_3Fin.realPt_zero]; exact htip
          · exact hx x h3 fun z hz hz' => absurd hz' (hfree z hz)

end IGBlueprint.Lib.N47_4Fin
