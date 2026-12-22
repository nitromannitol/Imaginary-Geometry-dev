import IGBlueprint.Lib.N8_3S58Prefix
import IGBlueprint.Lib.N15_1RetF
import IGBlueprint.Lib.N6_3Germ
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.StageMarkovM2
import InteractingSLE.Spec.Restart.RetEndLimit

/-!
# Node 8.3, S58 part C: the restarted path of a stage with finite or infinite lifetime

The path restarted at a live time `q` contains every point of the shifted tip before the remaining
lifetime. No forced process is run, so this holds for every generating stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint InteractingSLE IGBlueprint.Lib.StageMarkov
open QuantumZipper (Hbar fwdMapInv)
open QuantumZipper.RS (shiftDrive)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem finite_shift_limit {c : Stage} (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen) {q T : ℝ≥0}
    (hl : c.life = (T : ℝ≥0∞)) (hq : q < T) :
    ∃ z : ℂ, Tendsto (Zhan.shiftTip c.W q) (𝓝[<] (T - q)) (𝓝 z) := by
  have hg : IsGeneratingTrace c.W (T : ℝ≥0∞) c.η := by
    rw [← hl]; exact (N4_6Gen.generated_of_mem hc).1
  have hW : Continuous c.W := hc.1.1.1
  have hW0 : c.W 0 = 0 := hc.1.2.1
  obtain ⟨ξ, -, -, hlim⟩ := Restart.RetEnd.exists_tendsto_futLift hg hW.continuousOn hW0
    (s := (q : ℝ)) q.coe_nonneg (NNReal.coe_lt_coe.2 hq)
  have hmap : Tendsto (fun v : ℝ≥0 => (q : ℝ) + v) (𝓝[<] (T - q)) (𝓝[<] (T : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : (T : ℝ) = q + ((T - q : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hq.le]; ring
      rw [h]
      exact ((continuous_const.add NNReal.continuous_coe).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv' : (v : ℝ) < ((T - q : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 hv
      rw [NNReal.coe_sub hq.le] at hv'
      show (q : ℝ) + v < T
      linarith only [hv']
  refine ⟨ξ - c.W q, ((hlim.comp hmap).sub_const (c.W q : ℂ)).congr fun v => ?_⟩
  have h1 : Restart.RetEnd.futLift c.W q ((q : ℝ) + v) =
      loewnerTip (shiftDrive (Restart.RetEnd.realDrv c.W) q) v + (c.W q : ℂ) := by
    unfold Restart.RetEnd.futLift
    rw [add_sub_cancel_left]
    unfold Restart.RetEnd.realDrv
    rw [Real.toNNReal_coe]
  have h2 : loewnerTip (shiftDrive (Restart.RetEnd.realDrv c.W) q) v =
      Zhan.shiftTip c.W q v := by
    show extendFrom QuantumZipper.H (fwdMapInv (shiftDrive (Restart.RetEnd.realDrv c.W) q) v) 0 =
      extendFrom QuantumZipper.H (fwdMapInv (fun s : ℝ => Sec7.shiftNN c.W q s.toNNReal) v) 0
    rw [InteractingSLE.fwdMapInv_eq_of_eqOn (t₂ := (v : ℝ) + 1) v.coe_nonneg (by linarith)
      fun r hr => ?_]
    show c.W ((q : ℝ) + r).toNNReal - c.W (q : ℝ).toNNReal = c.W (q + r.toNNReal) - c.W q
    rw [Real.toNNReal_add q.coe_nonneg hr.1, Real.toNNReal_coe]
  show Restart.RetEnd.futLift c.W q ((q : ℝ) + v) - (c.W q : ℂ) = Zhan.shiftTip c.W q v
  rw [h1, h2, add_sub_cancel_right]

theorem completed_shift {c : Stage} (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen) {q : ℝ≥0}
    (hq : (q : ℝ≥0∞) < c.life) :
    ∃ γ : ℝ≥0 → ℂ, Continuous γ ∧
      (∀ v : ℝ≥0, (v : ℝ≥0∞) < c.life - q → γ v = Zhan.shiftTip c.W q v) ∧
      (∀ v : ℝ≥0, c.life - q ≤ (v : ℝ≥0∞) → γ v = γ (c.life - q).toNNReal) := by
  have hg := (N4_6Gen.generated_of_mem hc).1
  have hW : Continuous c.W := hc.1.1.1
  have hW0 : c.W 0 = 0 := hc.1.2.1
  have hlive : ∀ v : ℝ≥0, (v : ℝ≥0∞) < c.life - q → ContinuousAt (Zhan.shiftTip c.W q) v := by
    intro v hv
    obtain ⟨r, hvr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hv
    have hqr : ((q + r : ℝ≥0) : ℝ≥0∞) < c.life := by
      rw [ENNReal.coe_add]; exact lt_tsub_iff_left.1 hr
    have h := (Zhan.isGeneratingTrace_shiftTip hg hW.continuousOn hW0 hqr).2.1
    refine h.continuousAt (mem_of_superset (Iio_mem_nhds (ENNReal.coe_lt_coe.1 hvr))
      fun x (hx : x < r) => ?_)
    exact ENNReal.coe_le_coe.2 hx.le
  rcases eq_or_ne c.life ⊤ with hl | hl
  · refine ⟨Zhan.shiftTip c.W q, continuous_iff_continuousAt.2 fun v => hlive v ?_,
      fun _ _ => rfl, fun v hv => ?_⟩
    · rw [hl, ENNReal.top_sub_coe]; exact ENNReal.coe_lt_top
    · rw [hl, ENNReal.top_sub_coe, top_le_iff] at hv
      exact absurd hv ENNReal.coe_ne_top
  · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hl
    have hl' : c.life = (T : ℝ≥0∞) := hT.symm
    have hqT : q < T := by rwa [hl', ENNReal.coe_lt_coe] at hq
    have hsub : c.life - q = ((T - q : ℝ≥0) : ℝ≥0∞) := by rw [hl', ENNReal.coe_sub]
    obtain ⟨z, hz⟩ := finite_shift_limit hc hl' hqT
    set γ : ℝ≥0 → ℂ := fun v => if v < T - q then Zhan.shiftTip c.W q v else z with hγ
    have hlt : ∀ v, v < T - q → γ v = Zhan.shiftTip c.W q v := fun v hv => by
      rw [hγ]; exact ite_eq_left hv
    have hge : ∀ v, T - q ≤ v → γ v = z := fun v hv => by
      rw [hγ]; exact ite_eq_right (not_lt.2 hv)
    refine ⟨γ, continuous_iff_continuousAt.2 fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rcases lt_trichotomy v (T - q) with h | h | h
      · refine (hlive v (by rw [hsub]; exact ENNReal.coe_lt_coe.2 h)).congr ?_
        filter_upwards [Iio_mem_nhds h] with x hx using (hlt x hx).symm
      · rw [h, ContinuousAt, hge _ le_rfl, ← nhdsLT_sup_nhdsGE, tendsto_sup]
        refine ⟨hz.congr' ?_, tendsto_const_nhds.congr' ?_⟩
        · filter_upwards [self_mem_nhdsWithin] with x hx using (hlt x hx).symm
        · filter_upwards [self_mem_nhdsWithin] with x hx using (hge x hx).symm
      · refine (continuousAt_const (y := z)).congr ?_
        filter_upwards [Ioi_mem_nhds h] with x (hx : T - q < x) using (hge x hx.le).symm
    · rw [hsub, ENNReal.coe_lt_coe] at hv
      exact hlt v hv
    · rw [hsub, ENNReal.coe_le_coe] at hv
      rw [hsub, ENNReal.toNNReal_coe, hge v hv, hge _ le_rfl]

theorem read_shift (y : Word) {c : Stage} (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen) {q : ℝ≥0}
    (hq : (q : ℝ≥0∞) < c.life) {γ : ℝ≥0 → ℂ} (hγ : Continuous γ)
    (he : ∀ v : ℝ≥0, (v : ℝ≥0∞) < c.life - q → γ v = Zhan.shiftTip c.W q v)
    (hf : ∀ v : ℝ≥0, c.life - q ≤ (v : ℝ≥0∞) → γ v = γ (c.life - q).toNNReal) :
    (IGBlueprint.Lib.N15_1.rStage y q c).η = γ := by
  have hg := (N4_6Gen.generated_of_mem hc).1
  have hW : Continuous c.W := hc.1.1.1
  have hW0 : c.W 0 = 0 := hc.1.2.1
  have hV : ∀ s i, Continuous (c.V s i) := hc.1.1.2.1
  have hsw : Continuous (Sec7.shiftNN c.W q) :=
    (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hpos : (0 : ℝ≥0∞) < c.life - q := tsub_pos_of_lt hq
  have hgen : IsGeneratingTrace (Sec7.shiftNN c.W q) (c.life - q) γ := by
    refine ⟨?_, hγ.continuousOn, fun t ht => ?_⟩
    · have hq0 : ((q + 0 : ℝ≥0) : ℝ≥0∞) < c.life := by rwa [add_zero]
      rw [he 0 hpos]
      exact (Zhan.isGeneratingTrace_shiftTip hg hW.continuousOn hW0 hq0).1
    · obtain ⟨r, htr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
      have hqr : ((q + r : ℝ≥0) : ℝ≥0∞) < c.life := by
        rw [ENNReal.coe_add]; exact lt_tsub_iff_left.1 hr
      have h := (Zhan.isGeneratingTrace_shiftTip hg hW.continuousOn hW0 hqr).2.2 t htr
      have hi : γ '' Set.Icc 0 t = Zhan.shiftTip c.W q '' Set.Icc 0 t :=
        Set.image_congr fun x hx => he x (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hx.2) ht)
      rw [hi]
      exact h
  have hdt := InteractingSLE.LP.drivingTrace_eq hgen hsw.continuousOn (Sec7.shiftNN_zero _ _)
    (w' := (N2_1.Ψ y (stSh y q c)).W) fun s hs => by
      rw [N15_1.psiW_lt hW hV hs]
      rfl
  have e : (fun t : ℝ≥0 => γ (min (t : ℝ≥0∞) (c.life - q)).toNNReal) = γ := funext fun t => by
    rcases le_total (t : ℝ≥0∞) (c.life - q) with h | h
    · rw [min_eq_left h, ENNReal.toNNReal_coe]
    · rw [min_eq_right h, ← hf t h]
  show StageLaw.creg (InteractingSLE.LP.drivingTrace (c.life - q,
    (N2_1.Ψ y (stSh y q c)).W)).2 = γ
  rw [hdt]
  show StageLaw.creg (fun t : ℝ≥0 => γ (min (t : ℝ≥0∞) (c.life - q)).toNNReal) = γ
  rw [e]
  exact StageLaw.creg_eq hγ

theorem tip_in_restart (y : Word) {c : Stage} (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen)
    {q v : ℝ≥0} (hv : ((q + v : ℝ≥0) : ℝ≥0∞) < c.life) :
    Zhan.shiftTip c.W q v ∈
      (IGBlueprint.Lib.StrongMarkov.rpathAt y (fun _ => q) c).finiteTrace := by
  have hW : Continuous c.W := hc.1.1.1
  have hW0 : c.W 0 = 0 := hc.1.2.1
  have hV : ∀ s i, Continuous (c.V s i) := hc.1.1.2.1
  have hq : (q : ℝ≥0∞) < c.life :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (le_self_add : q ≤ q + v)) hv
  have hlt : (v : ℝ≥0∞) < c.life - q := by
    rw [lt_tsub_iff_left, ← ENNReal.coe_add]; exact hv
  obtain ⟨γ, hγ, he, hf⟩ := completed_shift hc hq
  have hr := read_shift y hc hq hγ he hf
  set d := IGBlueprint.Lib.N15_1.rStage y q c with hd
  have hdl : d.life = c.life - q := rfl
  have hgood : d ∈ PathMeasurable.good := by
    rcases eq_or_ne c.life ⊤ with hl | hl
    · have h := (N6_3.rstage (w := y) (t := q) hW hV hW0 (N4_6Gen.generated_of_mem hc) hl).1
      exact PathMeasurable.good_of_generated h
    · have hne : d.life ≠ ⊤ := by
        rw [hdl]; exact ne_top_of_le_ne_top hl tsub_le_self
      have hη : Continuous d.η := by rw [hr]; exact hγ
      refine ⟨hη, fun m => ⟨⌈(d.life.toNNReal : ℝ)⌉₊, fun x hx => ?_⟩⟩
      have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg _) hx
      have hxl : d.life.toNNReal ≤ (x : ℝ).toNNReal := by
        rw [Real.le_toNNReal_iff_coe_le hx0]
        exact (Nat.le_ceil _).trans hx
      have hx' : c.life - q ≤ (((x : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
        rw [← hdl, ← ENNReal.coe_toNNReal hne]
        exact ENNReal.coe_le_coe.2 hxl
      have h : d.η (x : ℝ).toNNReal = d.η d.life.toNNReal := by
        rw [hr, hf _ hx', hdl]
      rw [PathMeasurable.endPt_eq hη]
      unfold Stage.endPoint
      rw [ite_eq_right hne, h, dist_self]
      positivity
  have hpath : IGBlueprint.Lib.StrongMarkov.rpathAt y (fun _ => q) c =
      Curve.ofRaw (PathMeasurable.raw d) := by
    rw [IGBlueprint.Lib.StrongMarkov.rpathAt_eq_rpath y q
      (show c ∈ IGBlueprint.Lib.StrongMarkov.ContStage from ⟨hW, hV⟩)]
    rfl
  rw [hpath]
  show pt (Zhan.shiftTip c.W q v) ∈ (Curve.ofRaw (PathMeasurable.raw d)).trace
  rw [N4_7Dim.trace_ofRaw]
  have h1 : (v : ℝ) / (1 + v) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  refine ⟨⟨(v : ℝ) / (1 + v), ⟨by positivity, h1.le⟩⟩, ?_⟩
  rw [PathMeasurable.raw_apply, ite_eq_left hgood]
  show d.fromTime ((v : ℝ) / (1 + v)) = pt (Zhan.shiftTip c.W q v)
  rw [N15_1.fromTime_phi, hr, he v hlt]

theorem live_return {c : Stage} (hc : c ∈ IGBlueprint.Lib.N4_6Gen.Gen) {q u : ℝ≥0}
    (hq : (q : ℝ≥0∞) < c.life) (hqu : q ≤ u) {B : ℝ} (hB : 0 < B) (hu : ‖c.η u‖ ≤ B) :
    ∃ v : ℝ≥0, ((q + v : ℝ≥0) : ℝ≥0∞) < c.life ∧ ‖c.η (q + v)‖ ≤ 2 * B := by
  by_cases h : (u : ℝ≥0∞) < c.life
  · refine ⟨u - q, ?_, ?_⟩
    · rwa [add_tsub_cancel_of_le hqu]
    · rw [add_tsub_cancel_of_le hqu]; linarith
  have hg := N4_6Gen.generated_of_mem hc
  have hle : c.life ≤ (u : ℝ≥0∞) := not_lt.1 h
  have hne : c.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hne
  have hl : c.life = (T : ℝ≥0∞) := hT.symm
  have hqT : q < T := by rwa [hl, ENNReal.coe_lt_coe] at hq
  have hηT : ‖c.η T‖ ≤ B := by
    have h1 := hg.2.2.1 u hle
    rw [hl, ENNReal.toNNReal_coe] at h1
    rwa [← h1]
  have hη := N4_3Start.eta_continuous hg
  have hT0 : (⊥ : ℝ≥0) < T := lt_of_le_of_lt bot_le hqT
  have hne' : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨⊥, hT0⟩
  have h1 : ∀ᶠ t in 𝓝[<] T, ‖c.η t‖ < 2 * B :=
    (hη.norm.tendsto T).mono_left nhdsWithin_le_nhds |>.eventually
      (gt_mem_nhds (by linarith : ‖c.η T‖ < 2 * B))
  have h2 : ∀ᶠ t in 𝓝[<] T, q < t := nhdsWithin_le_nhds (Ioi_mem_nhds hqT)
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  refine ⟨t - q, ?_, ?_⟩
  · rw [add_tsub_cancel_of_le ht2.le, hl]
    exact ENNReal.coe_lt_coe.2 ht3
  · rw [add_tsub_cancel_of_le ht2.le]; exact ht1.le

end IGBlueprint.Lib.N8_3
