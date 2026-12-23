import IGBlueprint.Lib.N78_MvcHrm
import IGBlueprint.Lib.N78_MvcNul
import IGBlueprint.Lib.N78_MvcEvt
import IGBlueprint.Lib.N78_Kme
import IGBlueprint.Lib.N78_KmvReg
import IGBlueprint.Lib.N42_1FinNull
import IGBlueprint.Lib.N78_KmvOff
import IGBlueprint.Lib.N56_3Fin
import IGBlueprint.Lib.N78_MspStp

/-!
# Node 78.1, `PathWideStep'`: the events of one run as events of (word, curve)

`lim_iff`: the limit of the means over countably many parameters. `um_lims`, `um_wall`, `um_reg`: the limits off the path, the values on the walls and
the regularity of the run are universally measurable conditions on the pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Kmv IGBlueprint.Lib.N78_Kme
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N18_1Fin (toClose eventually_lt_close)
open IGBlueprint.Lib.N4_5ClosingMean (closing)
open IGBlueprint.Lib.N4_5K (offTr)
open InteractingSLE.MartChar.RealFlow (rightImg)

local notation "QH" => QuantumZipper.H

variable {k : ℝ} {w : Word} {a : Stage}

/-- The limit at the closing time, along the times before it. -/
theorem lim_alive (hF : Facts w a) (hl : 0 < a.life) {z : ℂ} (hz : z ∈ QH) (l : ℝ) :
    Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 l) ↔
      Tendsto (fun t : aliveTimes a z => runMeanAt k w a t z) atTop (𝓝 l) := by
  have : Nonempty (aliveTimes a z) := ⟨⟨0, Or.inl rfl⟩⟩
  have he : ∀ t ∈ aliveTimes a z, runMeanAt k w a t z = N4_5W.stageMean k w a t z := by
    rintro t (rfl | ⟨-, h2⟩)
    · exact runMeanAt_stage hF hz (by rw [hull_zero hF]; exact notMem_empty z)
    · exact runMeanAt_stage hF hz h2
  constructor
  · exact fun h => (h.comp (alive_tendsto hF hl hz)).congr fun t => (he t t.2).symm
  · intro h U hU
    obtain ⟨t₀, h0⟩ := eventually_atTop.1 (h.eventually hU)
    have h1 : ((t₀ : ℝ≥0) : ℝ≥0∞) < closing a z := by
      obtain ⟨t, rfl | ⟨h1, h2⟩⟩ := t₀
      · exact closing_pos' hF hl hz
      · exact lt_min h1 ((lt_swallow hz t).1 h2)
    have h2 : ∀ᶠ s : ℝ≥0 in toClose a z, ((t₀ : ℝ≥0) : ℝ≥0∞) < s := by
      unfold toClose
      exact (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds h1)).comap _
    show ∀ᶠ s in toClose a z, N4_5W.stageMean k w a s z ∈ U
    filter_upwards [h2, eventually_lt_close (a := a) z] with s hs hs'
    have hm : s ∈ aliveTimes a z := Or.inr ⟨hs'.trans_le (min_le_left _ _), (lt_swallow hz s).2 (hs'.trans_le (min_le_right _ _))⟩
    rw [← he s hm]
    exact h0 ⟨s, hm⟩ (ENNReal.coe_le_coe.1 hs.le)

/-- The same limit over the rational parameters. -/
theorem lim_iff {c : Cod} (hF : Facts w (dcd c)) (hl : 0 < (dcd c).life) {z : ℂ} (hz : z ∈ QH) (l : ℝ) :
    Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w (dcd c) s z) (toClose (dcd c) z) (𝓝 l) ↔
      Tendsto (fun u : Par => val k ((u : ℚ) : ℝ) (w, z, c)) atTop (𝓝 l) := by
  rw [lim_alive hF hl hz, aliveTimes_eq hz c, tendsto_iff (mean_cont k w c hz) l]
  exact tendsto_congr fun u => (val_eq k w c hz u).symm

variable {R : Word × Curve → Cod}

/-- **The means have limits off the path.** -/
theorem um_lims (hR : Measurable R) : UMeas {p : Word × Curve | ∀ z : ℂ, z ∈ (offTr p.2 : Set ℂ) →
    ∃ l : ℝ, Tendsto (fun u : Par => val k ((u : ℚ) : ℝ) (p.1, z, R p)) atTop (𝓝 l)} := by
  have : StandardBorelSpace Word := standard_word
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hx : Measurable fun y : (Word × Curve) × ℂ => (y.1.1, y.2, R y.1) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (hR.comp measurable_fst))
  have h1 : MeasurableSet {y : (Word × Curve) × ℂ | y.2 ∈ (offTr y.1.2 : Set ℂ)} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) measurable_off
  have h2 : MeasurableSet {y : (Word × Curve) × ℂ | ∃ l : ℝ, Tendsto (fun u : Par => val k ((u : ℚ) : ℝ) (y.1.1, y.2, R y.1)) atTop (𝓝 l)} :=
    MeasureTheory.measurableSet_exists_tendsto fun u => (val_meas k _).comp hx
  exact UMeas.forall (S := {y : (Word × Curve) × ℂ | y.2 ∈ (offTr y.1.2 : Set ℂ) → _}) (h1.imp h2)

/-- The mean of the word at a point is measurable in the word. -/
theorem meas_word_mean (q : ℝ) {z : ℂ} (hz : z ∈ QH) : Measurable fun v : Word => v.mean q z := by
  have e : (fun v : Word => v.mean q z) = fun v => expl q v (fun i => ((v.atSide .left).getD i (0, 0)).1) (fun i => ((v.atSide .right).getD i (0, 0)).1) z :=
    funext fun v => mean_eq q v hz
  rw [e]
  exact meas_expl q measurable_id (fun i => measurable_fst.comp (N42_1WordReads.measurable_getD .left i))
    (fun i => measurable_fst.comp (N42_1WordReads.measurable_getD .right i)) measurable_const

/-- The values at the walls, over a countable dense set. -/
def WallQ (q : ℝ) (v : Word) (c : Curve) : Prop :=
  ∀ t : ℝ, realPt t ∉ c.trace → ∀ n : ℕ, ∃ m : ℕ, ∀ i : ℕ, TopologicalSpace.denseSeq ℂ i ∈ QH →
    dist (TopologicalSpace.denseSeq ℂ i) (t : ℂ) < 1 / ((m : ℝ) + 1) →
      |flowMean q v c (TopologicalSpace.denseSeq ℂ i) - v.mean q (TopologicalSpace.denseSeq ℂ i)| ≤ 1 / ((n : ℝ) + 1)

/-- **The values at the walls** are a universally measurable condition. -/
theorem um_wall {q : ℝ} (hq : flowing q) : UMeas {p : Word × Curve | WallQ q p.1 p.2} := by
  have : StandardBorelSpace Word := standard_word
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have h1 : MeasurableSet {y : (Word × Curve) × ℝ | realPt y.2 ∉ y.1.2.trace} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) meas_on.compl
  refine UMeas.forall (S := {y : (Word × Curve) × ℝ | realPt y.2 ∉ y.1.2.trace → ∀ n : ℕ, ∃ m : ℕ, ∀ i : ℕ, TopologicalSpace.denseSeq ℂ i ∈ QH →
    dist (TopologicalSpace.denseSeq ℂ i) (y.2 : ℂ) < 1 / ((m : ℝ) + 1) →
      |flowMean q y.1.1 y.1.2 (TopologicalSpace.denseSeq ℂ i) - y.1.1.mean q (TopologicalSpace.denseSeq ℂ i)| ≤ 1 / ((n : ℝ) + 1)}) (h1.imp ?_)
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
  have h2 : MeasurableSet {y : (Word × Curve) × ℝ | dist (TopologicalSpace.denseSeq ℂ i) (y.2 : ℂ) < 1 / ((m : ℝ) + 1)} :=
    measurableSet_lt (measurable_const.dist (Complex.measurable_ofReal.comp measurable_snd)) measurable_const
  have hv : Measurable fun y : (Word × Curve) × ℝ => y.1.1 := measurable_fst.comp measurable_fst
  have h3 : Measurable fun y : (Word × Curve) × ℝ => flowMean q y.1.1 y.1.2 (TopologicalSpace.denseSeq ℂ i) :=
    (flowMeas q hq.1 hq.2).comp (hv.prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_const))
  have h4 : Measurable fun y : (Word × Curve) × ℝ => |flowMean q y.1.1 y.1.2 (TopologicalSpace.denseSeq ℂ i) - y.1.1.mean q (TopologicalSpace.denseSeq ℂ i)| :=
    (continuous_abs.measurable).comp (h3.sub ((meas_word_mean q hi).comp hv))
  exact h2.imp (measurableSet_le h4 measurable_const)

theorem wallQ_of {q : ℝ} {v : Word} {c : Curve} (h : WallValues q v c.finiteTrace (flowMean q v c)) : WallQ q v c := by
  intro t ht n
  have h1 := h t (by rw [(ChartChoice.isClosed_finiteTrace _).closure_eq]; exact ht)
  obtain ⟨δ, hδ, h2⟩ := (Metric.tendsto_nhdsWithin_nhds.1 h1) (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun i hi hd => ?_⟩
  have h3 := h2 hi (hd.trans hm)
  rw [Real.dist_eq, sub_zero] at h3
  exact h3.le

theorem wall_ofQ {q : ℝ} {v : Word} {c : Curve} (hH : Harmonic (H \ c.finiteTrace) (flowMean q v c)) (h : WallQ q v c) :
    WallValues q v c.finiteTrace (flowMean q v c) := by
  intro t ht
  have hcl := ChartChoice.isClosed_finiteTrace c
  rw [hcl.closure_eq] at ht
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ ht
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := h t ht n
  refine ⟨min δ (1 / ((m : ℝ) + 1)), lt_min hδ (by positivity), fun {u} hu hd => ?_⟩
  set O : Set ℂ := H ∩ ball (t : ℂ) (min δ (1 / ((m : ℝ) + 1))) with hO
  have hOo : IsOpen O := QuantumZipper.isOpen_H.inter isOpen_ball
  have hOs : O ⊆ H \ c.finiteTrace := fun x hx => ⟨hx.1, hb (ball_subset_ball (min_le_left _ _) hx.2)⟩
  have hf : ContinuousOn (fun x => |flowMean q v c x - v.mean q x|) O := fun x hx =>
    (((hH x (hOs hx)).1.continuousAt.sub ((N78_Msp.mean_harmonic q v) x hx.1).1.continuousAt).abs).continuousWithinAt
  have huO : u ∈ O := ⟨hu, hd⟩
  have hdn := (TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter hOo huO
  have hmem : u ∈ closure {x ∈ O | |flowMean q v c x - v.mean q x| ≤ 1 / ((n : ℝ) + 1)} := by
    refine closure_mono ?_ hdn
    rintro x ⟨hx, i, rfl⟩
    exact ⟨hx, hm i hx.1 ((mem_ball.1 hx.2).trans_le (min_le_right _ _))⟩
  have h5 : |flowMean q v c u - v.mean q u| ≤ 1 / ((n : ℝ) + 1) := by
    by_contra hc
    have h6 := (hf.continuousAt (hOo.mem_nhds huO)).eventually (lt_mem_nhds (not_le.1 hc))
    obtain ⟨x, hx, hx'⟩ := _root_.mem_closure_iff_nhds.1 hmem _ h6
    exact absurd hx'.2 (not_le.2 hx)
  rw [Real.dist_eq, sub_zero]
  exact h5.trans_lt hn

end IGBlueprint.Lib.N78_Mvc
