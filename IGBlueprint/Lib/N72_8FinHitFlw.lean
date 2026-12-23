import IGBlueprint.Lib.N72_8FinHitTrn
import IGBlueprint.Lib.N72_6FinWlkLeg
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N47_2FinTipAsm

/-!
# Node 72.8, `HitStep`: a flow stage without its stop

`clk_one`: the clock of a stage at the end of a curve (without the condition that the curve goes to `∞`). `flow_full`: the walk which follows the strand of a flow stage to its
end is a simple curve `B`, and on its last part it is a flow stage in the sense of `N59_1Fin.Flow`. `flow_stop`: the walk with the stop is this curve until the time of the stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample)
open QuantumZipper (Hbar)

variable {A B : Curve} {G : SphereMap} {X : Stage} {t₀ : ℝ} {v : Word}

/-- **The clock of a flow stage at the end of a curve.** -/
theorem clk_one (hA : A.Simple) (h0 : 0 ≤ t₀) (h01 : t₀ < 1) (hX : Reg v X)
    (hl : 0 < X.life) (hc : ContinuousOn G (closure half)) (hi : InjOn G X.path.trace)
    (h : X.path.map G = A.part t₀ 1) : ∃ κ, Clk A G X t₀ 1 κ := by
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hX hl 0
  obtain ⟨φ, hφ⟩ := map_param hA h0 h01 le_rfl (hc.mono (N4_1.trace_path_subset hX.gen)) hi (reg_simple hX hl) h
  have h01' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  choose! ψ hψ hψ' using fun t (ht : t ∈ Icc t₀ 1) => hφ.surj ht
  have hlt : ∀ t ∈ Ico t₀ 1, ψ t ∈ Ico (0 : ℝ) 1 := fun t ht => by
    have h2 := hψ t ⟨ht.1, ht.2.le⟩
    refine ⟨h2.1, h2.2.lt_of_ne fun e => ht.2.ne ?_⟩
    rw [← hψ' t ⟨ht.1, ht.2.le⟩, e, hφ.one]
  have hend : A.run 1 = G X.endPoint := by
    rw [← hφ.one, hφ.run 1 h11, path_one hX.gen]
  refine ⟨fun t => τ (ψ t), h0, h01, le_rfl, fun s hs t ht hst ht1 => ?_, ?_, fun t ht => R.lt _ (hlt t ht), fun t ht ht1 => (R.lt _ (hlt t ⟨ht.1, ht1⟩)).le,
    fun t ht ht1 => ?_, fun T hT => ?_, hend⟩
  · refine R.mono (hlt s ⟨hs.1, hst.trans ht1⟩) (hlt t ⟨ht.1, ht1⟩) ?_
    by_contra hc
    have h4 := hφ.mono.monotoneOn (hψ t ht) (hψ s hs) (not_lt.1 hc)
    rw [hψ' t ht, hψ' s hs] at h4
    exact absurd hst (not_lt.2 h4)
  · rw [← R.zero]
    refine congrArg τ (hφ.mono.injOn (hψ t₀ ⟨le_rfl, h01.le⟩) h01' ?_)
    rw [hψ' t₀ ⟨le_rfl, h01.le⟩, hφ.zero]
  · rw [← hrun _ (hlt t ⟨ht.1, ht1⟩), ← hφ.run _ (hψ t ht), hψ' t ht]
  · obtain ⟨u, hu, rfl⟩ := R.surj T hT
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
    have h2 : φ u ∈ Ico t₀ 1 := by
      constructor
      · rw [← hφ.zero]; exact hφ.mono.monotoneOn h01' hu' hu.1
      · rw [← hφ.one]; exact hφ.mono hu' h11 hu.2
    refine ⟨φ u, h2, ?_⟩
    exact congrArg τ (hφ.mono.injOn (hψ _ ⟨h2.1, h2.2.le⟩) hu' (hψ' _ ⟨h2.1, h2.2.le⟩))

variable {k : ℝ} {C : Set Sample} {b : Steps} {u : BoundaryPlan} {ω : HField} {a : Outward} {i : BoundaryTurn}

/-- What is known at the start of a flow stage `a` with the turn `i`. -/
structure Sta (k : ℝ) (C : Set Sample) (b : Steps) (u : BoundaryPlan) (ω : HField) (a : Outward) (i : BoundaryTurn) : Prop where
  hk : flowing k
  mem : i ∈ u
  fit : Fit k b u a.state.chart a.state.past a.state.w a.state.last
  view : ∃ f θ, View k id a ω f θ
  ok : StrandOK k (a.state.turn k i.θ) (a.state.strand k i.θ)
  test : Tested k C (a.state.turn k i.θ) (a.state.strand k i.θ) (shift a.state.h (i.θ * chi k))

/-- The position of a curve at the start of a stage. -/
theorem pos_of (hf : Fit k b u a.state.chart a.state.past a.state.w a.state.last) (hi : i ∈ u) {f : ℂ → ℂ} {θ : ℂ → ℝ} (hv : View k id a ω f θ)
    (hB : B.part 0 t₀ = a.state.past) : Pos k b i 0 stem0 B t₀ a.state.chart a.state.past a.state.w a.state.last f θ := by
  refine ⟨by rw [N47_2FinTip.moved_zero]; exact N47_2Fin.fit_mono hf fun j hj => by rw [List.mem_singleton.1 hj]; exact hi, fun z hz => ?_, hv.plate, hv.tame,
    fun z => ?_, ?_⟩
  · rw [N42_1Fin.translate_zero]; exact hv.eq z hz
  · rw [Complex.ofReal_zero, sub_zero, hB, DefectA06.trace_const, mem_union, mem_singleton_iff]
    refine ⟨fun h => h.elim (fun h => ?_) id, Or.inr⟩
    rw [h, ← hf.geo.start]; exact N15_8Fin.start_mem _
  · rw [N42_1Fin.translate_zero]
    show _ = a.state.chart (pt 0)
    rw [hf.geo.tip, ← hB]; exact (N47_3Fin.run_part_one ..).symm

theorem field_of {f : ℂ → ℂ} {θ : ℂ → ℝ} (hv : View k id a ω f θ) (c : ℝ) : coordField hWin f θ (chi k) (shift ω c) = shift a.state.h c := by
  rw [hv.fld]
  exact Conf.pull_shift ⟨hv.plate.hol, hv.plate.inj, hv.plate.up⟩ (continuousOn_const.mul hv.plate.lift.1) _ _

namespace Sta

variable (h : Sta k C b u ω a i)
include h

theorem off (σ : Side) (x : ℝ) (hx : x ∈ σ.ray) (hm : realPt x ∈ (a.state.strand k i.θ).path.trace) : a.state.chart (realPt x) ∉ a.state.past.trace := by
  obtain ⟨u, hu, hx'⟩ := N62_8Fin.trace_time h.ok.reg.gen hm
  exact h.fit.exp_strand h.hk.1 h.mem h.ok hu hx hx'

theorem inj : InjOn a.state.chart (a.state.strand k i.θ).path.trace :=
  h.fit.geo.inj_seen.mono (Geo.seen_of (N4_1.trace_path_subset h.ok.reg.gen) h.off)

/-- The walk which follows the strand to its end is simple. -/
theorem simple : (a.state.past.join ((a.state.strand k i.θ).path.map a.state.chart)).Simple := by
  have hs := reg_simple h.ok.reg h.ok.pos
  obtain ⟨d1, d2, d3⟩ := N7_3Fin.map_facts (N4_1.trace_path_subset h.ok.reg.gen) h.fit.geo.cont
  have hne : (a.state.past.join ((a.state.strand k i.θ).path.map a.state.chart)).Nontrivial := by
    have h1 : ((a.state.strand k i.θ).path.map a.state.chart).trace.Nontrivial := by
      rw [d3]
      refine ⟨_, mem_image_of_mem _ (N15_8Fin.start_mem _), _, mem_image_of_mem _ (N15_8Fin.finish_mem _), fun e => ?_⟩
      exact zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (h.inj (N15_8Fin.start_mem _) (N15_8Fin.finish_mem _) e))
    refine h1.mono ?_
    rw [N7_3Fin.trace_join (by rw [d1, N4_3Start.path_start h.ok.reg.gen]; exact h.fit.geo.tip.symm)]
    exact subset_union_right
  rcases lt_or_eq_of_le (le_top : (a.state.strand k i.θ).life ≤ ⊤) with ht | ht
  · have h1 := (flow_fit h.hk (u := [i]) (self_turn i) (N47_2Fin.fit_mono h.fit fun j hj => by rw [List.mem_singleton.1 hj]; exact h.mem)
      (List.mem_singleton_self i) h.ok (ENNReal.coe_toNNReal ht.ne).le).1.geo.simple
    change (a.state.past.join (((a.state.strand k i.θ).segment (a.state.strand k i.θ).life.toNNReal).map a.state.chart)).Nontrivial → _ at h1
    rw [← path_seg h.ok.reg h.ok.pos ht] at h1
    exact h1 hne
  · exact (flow_path h.hk h.fit h.mem h.ok ht).1.simple hne

/-- **A flow stage without its stop.** -/
theorem full : ∃ B t₀ f θ κ, B.Simple ∧ t₀ ∈ Ico (0 : ℝ) 1 ∧ B.part 0 t₀ = a.state.past ∧ (a.state.strand k i.θ).path.map a.state.chart = B.part t₀ 1 ∧
    View k id a ω f θ ∧ Flow k C b i 0 (shift ω (i.θ * chi k)) stem0 B t₀ 1 a.state.chart a.state.past a.state.w a.state.last f θ (a.state.strand k i.θ) κ := by
  obtain ⟨f, θ, hv⟩ := h.view
  have hs := reg_simple h.ok.reg h.ok.pos
  have hsub := N4_1.trace_path_subset h.ok.reg.gen
  obtain ⟨d1, d2, d3⟩ := N7_3Fin.map_facts hsub h.fit.geo.cont
  set B := a.state.past.join ((a.state.strand k i.θ).path.map a.state.chart) with hB
  obtain ⟨t₀, ht₀, h1, h2⟩ := split (T' := 1) h.simple zero_le_one le_rfl (N1_1.part_zero_one B)
    (by rw [d1, N4_3Start.path_start h.ok.reg.gen]; exact h.fit.geo.tip.symm) h.fit.geo.simple fun e => by
      rw [d1, d2] at e
      exact zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (h.inj (N15_8Fin.start_mem _) (N15_8Fin.finish_mem _) e))
  have e : translate ((0 : ℝ) : ℂ) ∘ a.state.chart = a.state.chart := by rw [N42_1Fin.translate_zero]; rfl
  obtain ⟨κ, hκ⟩ := clk_one h.simple ht₀.1 ht₀.2 h.ok.reg h.ok.pos h.fit.geo.cont h.inj h2
  refine ⟨B, t₀, f, θ, κ, h.simple, ht₀, h1.symm, h2, hv, h.hk, pos_of h.fit h.mem hv h1.symm, h.ok, ?_, by rw [e]; exact hκ, h.simple⟩
  rw [field_of hv]; exact h.test

/-- **The stop of a flow stage.** The walk after the stage is the curve `B` until the time `v`, at which the clock has the time of the stop. -/
theorem stop {t₀ : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {κ : ℝ → ℝ≥0} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (h1 : B.part 0 t₀ = a.state.past)
    (h2 : (a.state.strand k i.θ).path.map a.state.chart = B.part t₀ 1)
    (hF : Flow k C b i 0 (shift ω (i.θ * chi k)) stem0 B t₀ 1 a.state.chart a.state.past a.state.w a.state.last f θ (a.state.strand k i.θ) κ) :
    ∃ v ∈ Icc t₀ 1, (a.flow k i).state.past = B.part 0 v ∧ (ftime a k i = 0 → v = t₀) ∧ (0 < ftime a k i → t₀ < v) ∧
      (v < 1 → 0 < ftime a k i → ftime a k i < ⊤ ∧ κ v = (ftime a k i).toNNReal) ∧ (v = 1 → 0 < ftime a k i → ftime a k i = (a.state.strand k i.θ).life) := by
  have hle : ftime a k i ≤ (a.state.strand k i.θ).life := min_le_right _ _
  have e1 : ∀ p, translate ((0 : ℝ) : ℂ) p = p := fun p => by rw [N42_1Fin.translate_zero]; rfl
  rcases lt_or_eq_of_le (le_top : ftime a k i ≤ ⊤) with ht | ht
  swap
  · refine ⟨1, ⟨ht₀.2.le, le_rfl⟩, ?_, fun e => absurd (e.symm.trans ht) (by simp), fun _ => ht₀.2, fun h => absurd h (lt_irrefl _), fun _ _ => ?_⟩
    · rw [flow_top ht]
      show a.state.past.join ((a.state.strand k i.θ).path.map a.state.chart) = _
      rw [h2, ← h1, N60_4Fin.join_adj _ ht₀.1 ht₀.2.le]
    · rw [ht]; exact (top_le_iff.1 (ht ▸ hle)).symm
  have hP : (a.flow k i).state.past = a.state.past.join (((a.state.strand k i.θ).segment (ftime a k i).toNNReal).map a.state.chart) := by rw [flow_fin ht]
  have hreg := h.ok.reg
  rcases (bot_le : (0 : ℝ≥0∞) ≤ ftime a k i).eq_or_lt with e | e
  · have e' : ftime a k i = 0 := e.symm
    refine ⟨t₀, ⟨le_rfl, ht₀.2.le⟩, ?_, fun _ => rfl, fun h => absurd e' h.ne', fun _ h => absurd e' h.ne', fun h => absurd h ht₀.2.ne⟩
    rw [hP, e', ENNReal.toNNReal_zero, h1]
    have h3 : (a.state.strand k i.θ).segment 0 = Curve.const (pt 0) := by
      show Curve.ofFun _ = Curve.ofFun _
      refine N17_2Chart.ofFun_congr fun u => ?_
      rw [show (((0 : ℝ≥0) : ℝ) * (u : ℝ)) = 0 by simp, Real.toNNReal_zero, hreg.gen.1.1]
    rw [h3, N72_6Fin.const_map, h.fit.geo.tip, N72_6Fin.join_const]
  set τ := (ftime a k i).toNNReal with hτ
  have hτe : (τ : ℝ≥0∞) = ftime a k i := ENNReal.coe_toNNReal ht.ne
  have hτ0 : 0 < τ := by rw [← ENNReal.coe_lt_coe, hτe]; exact e
  have hτl : (τ : ℝ≥0∞) ≤ (a.state.strand k i.θ).life := hτe ▸ hle
  obtain ⟨r₁, hr₁, h3⟩ := N72_6Fin.seg_part hreg h.ok.pos hτ0 hτl
  have hs := reg_simple hreg h.ok.pos
  have hsub := N4_1.trace_path_subset hreg.gen
  have hB := hF.simple
  obtain ⟨φ, hφ⟩ := map_param hB ht₀.1 ht₀.2 le_rfl (h.fit.geo.cont.mono hsub) h.inj hs h2
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrI : r₁ ∈ Icc (0 : ℝ) 1 := ⟨hr₁.1.le, hr₁.2⟩
  have hv0 : t₀ < φ r₁ := by rw [← hφ.zero]; exact hφ.mono h0I hrI hr₁.1
  have hv1 : φ r₁ ≤ 1 := by
    have := hφ.mono.monotoneOn hrI h1I hr₁.2
    rwa [hφ.one] at this
  have hrt : ∀ s ∈ Icc (0 : ℝ) 1, (a.state.strand k i.θ).path.run s ∈ (a.state.strand k i.θ).path.trace := fun s hs => ⟨s, hs, rfl⟩
  -- the piece of the strand
  have h4 : ((a.state.strand k i.θ).segment τ).map a.state.chart = B.part t₀ (φ r₁) := by
    have h5 : ((a.state.strand k i.θ).path.part 0 r₁).trace ⊆ closure half := by
      rw [N47_3Fin.trace_part _ le_rfl hr₁.1.le hr₁.2]
      exact (image_mono (Icc_subset_Icc le_rfl hr₁.2)).trans hsub
    rw [h3]
    refine part_of_map hB ht₀.1 hv0 hv1 (arc_simple hs le_rfl hr₁.1 hr₁.2) h5 h.fit.geo.cont (h.inj.mono ?_) ?_ ?_
    · rw [N47_3Fin.trace_part _ le_rfl hr₁.1.le hr₁.2]; exact image_mono (Icc_subset_Icc le_rfl hr₁.2)
    · rw [N47_3Fin.run_part_zero]
      have := hφ.run 0 h0I
      rw [hφ.zero] at this; exact this.symm
    · rw [N47_3Fin.trace_part _ le_rfl hr₁.1.le hr₁.2, ← hφ.zero, ← hφ.image le_rfl hr₁.1.le hr₁.2, image_image]
  have h5 : B.run (φ r₁) = a.state.chart (pt ((a.state.strand k i.θ).η τ)) := by
    have h6 := congrArg Curve.finish h4
    rw [N47_3Fin.run_part_one, (N7_3Fin.map_facts (hreg.geo hτ0 hτl).sub h.fit.geo.cont).2.1, N40_1Fin.seg_finish hreg] at h6
    exact h6.symm
  have hηm : ∀ s : ℝ≥0, pt ((a.state.strand k i.θ).η s) ∈ (a.state.strand k i.θ).path.trace := fun s => mem_path hreg.gen s
  refine ⟨φ r₁, ⟨hv0.le, hv1⟩, ?_, fun h => absurd h e.ne', fun _ => hv0, fun hv _ => ⟨ht, ?_⟩, fun hv _ => ?_⟩
  · rw [hP, h4, ← h1, N60_4Fin.join_adj _ ht₀.1 hv0.le]
  · have h6 := hF.clk.run (φ r₁) ⟨hv0.le, hv1⟩ hv
    rw [h5, Function.comp_apply, e1] at h6
    exact (hreg.inj hτl (hF.clk.le _ ⟨hv0.le, hv1⟩ hv) (OnePoint.coe_injective (h.inj (hηm _) (hηm _) h6))).symm
  · have h6 := hF.clk.fin
    rw [← hv, h5, Function.comp_apply, e1] at h6
    have h7 := h.inj (hηm _) (by rw [← path_one hreg.gen]; exact hrt 1 h1I) h6
    unfold Stage.endPoint at h7
    split_ifs at h7 with hl
    · exact absurd h7 (OnePoint.coe_ne_infty _)
    · have h8 := hreg.inj hτl (ENNReal.coe_toNNReal hl).le (OnePoint.coe_injective h7)
      rw [← hτe, h8, ENNReal.coe_toNNReal hl]

end Sta

end IGBlueprint.Lib.N72_8Fin
