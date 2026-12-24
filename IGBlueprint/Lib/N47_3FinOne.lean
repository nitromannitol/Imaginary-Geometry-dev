import IGBlueprint.Lib.N47_3FinRet
import IGBlueprint.Lib.N47_2FinPieStp
import IGBlueprint.Lib.N47_2FinWalAt
import IGBlueprint.Lib.N10_6FinSeg
import IGBlueprint.Lib.N51_1FinTreBdy

/-!
# Node 47.3, `JoinStep`: the first strand of a program at an interior tip

`step_pre`, `run_pre`: the pasts of a run are beginnings of the later ones. `ready_tip`: at an interior tip every turn of the plan is ready.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N7_3Fin

local notation "𝕀" => unitInterval

variable {k : ℝ} {b : Steps} {v : BoundaryPlan} {i : BoundaryTurn} {T : ℝ≥0}

/-- A map of a beginning is a beginning of the map. -/
theorem pre_map {A c : Curve} (h : A.Prefix c) {F : SphereMap} (hF : ContinuousOn F c.trace) : (A.map F).Prefix (c.map F) := by
  obtain ⟨τ, hτ, rfl⟩ := h
  have hc : ContinuousOn (F ∘ c.run) 𝕀 := hF.comp (N17_2Window.continuous_run c).continuousOn fun x hx => ⟨x, hx, rfl⟩
  have e : (c.part 0 τ).map F = Curve.ofFun fun x => (F ∘ c.run) (τ * x) :=
    N5_2.ofFun_congr fun x hx => congrArg F (N1_1.part_run c hτ hx)
  by_cases hne : ∃ s ∈ 𝕀, ∃ t ∈ 𝕀, (F ∘ c.run) s ≠ (F ∘ c.run) t
  · obtain ⟨s, hs, t, ht, h⟩ := hne
    have hL := N16_1Fin.clock_of_ne hc hs ht h
    exact ⟨_, (N4_3Rep.Phi (N5_2.rawOf (F ∘ c.run)) ⟨τ, hτ⟩).2, (N47_2Fin.part_Phi0 hc hL ⟨τ, hτ⟩).trans e.symm⟩
  · push Not at hne
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, (N1_1.part_zero_one _).trans (Eq.trans ?_ e.symm)⟩
    exact N5_2.ofFun_congr fun x hx => hne x hx _ (unitInterval.mul_mem hτ hx)

theorem seg_sub {a : Stage} {w : Word} (h : Reg w a) (hT : (T : ℝ≥0∞) ≤ a.life) : (a.segment T).trace ⊆ closure half := by
  rintro p hp
  obtain ⟨r, hr, rfl⟩ := segment_pt h T hp
  exact N40_1Fin.pt_half h ((ENNReal.coe_le_coe.2 hr).trans hT)

theorem seg_start {a : Stage} {w : Word} (h : Reg w a) : (a.segment T).start = pt 0 := by
  obtain ⟨R, hR, hRu⟩ := h.segment_eq T
  rw [hR, N4_3Rep.start_ofRaw, hRu 0]
  simp only [Set.Icc.coe_zero, mul_zero, Real.toNNReal_zero, h.gen.1.1]

/-- **The past grows.** -/
theorem step_pre (hk : flowing k) {c : Outward} (h : St k b v c) (hg : N42_1Fin.Launch k v c) :
    c.state.past.Prefix (c.step k v).state.past := by
  by_cases he : c.ended v
  · rw [step_ended he]; exact N43_1Fin.prefix_refl _
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  obtain ⟨hfit, -⟩ := h.live hd
  have key : ∀ X : Curve, X.trace ⊆ closure half → X.start = pt 0 → c.state.past.Prefix (c.state.past.join (X.map c.state.chart)) := fun X h1 h2 =>
    N10_9Fin.prefix_join (by rw [(map_facts h1 hfit.geo.cont).1, h2, hfit.geo.tip])
  by_cases hr : c.state.runs k i.θ
  · rw [step_flow he hidx hr]
    have hs := (hg _ hidx hr).ok
    rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht]
      exact key _ (seg_sub hs.reg ((ENNReal.coe_toNNReal ht.ne).trans_le (min_le_right _ _))) (seg_start hs.reg)
    · rw [flow_top ht]
      have hl : (c.state.strand k i.θ).life = ⊤ := top_le_iff.1 (ht.symm.trans_le (min_le_right _ _))
      exact key _ (N4_1.trace_path_subset hs.reg.gen) (hs.reg.path_facts hs.pos hl).1
  · rw [step_walk he hidx hr]
    have hn : ¬ (c.state.turn k i.θ).ready := fun h => hr ⟨hd, h⟩
    rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
    · rw [walk_fin ht]
      have hy := wend_nonneg (c := c) (k := k) (i := i)
      refine key _ ?_ ?_
      · rw [linePiece_trace hy]; rintro _ ⟨x, -, rfl⟩; exact N6_4Fin.realPt_mem x
      · have hcum := wside_dead (turnW_ordered hfit.ord _) hn
        exact (piece_walk hk (turnW_ordered (k := k) hfit.ord _) hy hcum fun x hx hx' => wend_free hx hx').geo.start
    · rw [walk_top ht]
      refine key _ ?_ (N14_1.alongRay_start _)
      rw [alongRay_trace]
      rintro _ (rfl | ⟨x, -, rfl⟩)
      · exact N1_1.pole_mem_closure_half
      · exact N6_4Fin.realPt_mem x

theorem run_pre (hk : flowing k) {h : HField} (hP : Path k b v h) {m n : ℕ} (hmn : m ≤ n) :
    (Outward.atStage k b v h m).state.past.Prefix (Outward.atStage k b v h n).state.past := by
  induction n, hmn using Nat.le_induction with
  | base => exact N43_1Fin.prefix_refl _
  | succ n _ ih => rw [atStage_succ]; exact StrongMarkov.prefix_trans ih (step_pre hk (hP.st n) (hP.launch n))

/-- **At an interior tip every turn of the plan is ready.** -/
theorem ready_tip (hk : flowing k) {c : Outward} (hfit : Fit k b v c.state.chart c.state.past c.state.w c.state.last) (ht : c.state.past.finish ∈ half) (hi : i ∈ v) :
    ((Outward.initial k (c.stepMean k) c.state.h).state.turn k i.θ).ready := by
  have hf := fit_tipV hk hfit
  set f := c.state.chart ∘ translate ((0 : ℝ) : ℂ) with hfd
  let c' : Outward := ⟨⟨⟨f, (c.stepMean k).word k 0 0, c.state.h, c.state.past, false⟩, 0, []⟩, [], 0⟩
  have near : ∀ᶠ y in 𝓝 (0 : ℝ), f (realPt y) ∈ half := by
    have h1 : Tendsto realPt (𝓝 0) (𝓝[closure half] (realPt 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0, Eventually.of_forall fun y => N6_4Fin.realPt_mem y⟩
    have h2 := (hf.geo.cont (realPt 0) (N6_4Fin.realPt_mem 0)).tendsto.comp h1
    have h3 : f (realPt 0) = c.state.past.finish := hf.geo.tip
    rw [h3] at h2
    exact h2.eventually (N17_2Far.isOpen_half.mem_nhds ht)
  refine ready_iff.2 ⟨turnW_ordered hf.ord _, fun e => ?_⟩
  refine Wal.back_read (c := c') hk hf hi (e := e) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds near, self_mem_nhdsWithin] with y hy hy'
  have h1 : y ∈ e.ray := by
    have : e.sign * 0 < e.sign * y := hy'
    rwa [mul_zero] at this
  by_contra hcon
  exact real_off hf.geo h1 hcon hy

end IGBlueprint.Lib.N47_3Fin
