import IGBlueprint.Lib.N35_3TurnMaps
import IGBlueprint.Lib.N35_3Ends
import IGBlueprint.Lib.N20_1Rotate
import IGBlueprint.Lib.N27_5TravelRuns

/-!
# Node 35.3: the path of a turned radial word
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N35_3

theorem cis_mem_closure (x : ℝ) : cis x ∈ closure D := by
  rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]

theorem cis_notMem (x : ℝ) : cis x ∉ D := fun h => by
  have h1 := mem_ball_zero_iff.1 h
  rw [norm_cis] at h1
  exact lt_irrefl _ h1

/-- The tip of a turned driver is the turned tip; only the first driver has to be generated. -/
theorem tip_turn {W : Angle} (hW : Continuous W) {t : ℝ≥0} (hg : diskGenerated W t) (c : ℝ) :
    radialTip (fun s => W s + c) t = cis c*radialTip W t := by
  rw [show (fun s => W s + c) = fun s => c + W s from funext fun s => add_comm _ _]
  haveI : (𝓝[D] cis (c+W t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (cis_mem_closure _)
  have h1 : Tendsto (radialInv W t) (𝓝[D] cis (W t)) (𝓝 (radialTip W t)) :=
    (hg.1 _ (cis_mem_closure _)).mono_left (nhdsWithin_mono _ subset_closure)
  have h2 : Tendsto (fun v => cis (-c)*v) (𝓝[D] cis (c+W t)) (𝓝[D] cis (W t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Tendsto (fun v => cis (-c)*v) (𝓝 (cis (c+W t))) (𝓝 (cis (-c)*cis (c+W t))) :=
        (continuous_const.mul continuous_id).tendsto _
      rw [← N21_1.cis_add, show -c+(c+W t) = W t by ring] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact N20_1.mem_D_rotate (-c) hv
  have h4 : Tendsto (radialInv (fun s => c+W s) t) (𝓝[D] cis (c+W t))
      (𝓝 (cis c*radialTip W t)) := by
    refine ((h1.comp h2).const_mul (cis c)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have h5 := N20_1.radialInv_rotate hW (t := t) (N20_1.mem_D_rotate (-c) hv) c
    rw [cis_mul_neg] at h5
    exact h5.symm
  have h6 : Tendsto (fun y => Classical.epsilon fun z =>
      z ∈ radialDomain (fun s => c+W s) t ∧ radialMap (fun s => c+W s) t z = y)
      (𝓝[D] cis (c+W t)) (𝓝 (cis c*radialTip W t)) := by
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact ite_eq_left hv
  exact (ite_eq_right (cis_notMem _)).trans h6.limUnder_eq

/-- A continuous half-line with a limit gives a continuous path on the unit interval. -/
theorem continuousOn_run {f : ℝ≥0 → ℂ} (hf : Continuous f) {z : ℂ} (ht : Tendsto f atTop (𝓝 z)) :
    ContinuousOn (fun u : ℝ => if u < 1 then pt (f (u/(1-u)).toNNReal) else pt z) unitInterval := by
  intro u hu
  rcases hu.2.lt_or_eq with h1 | rfl
  · refine ContinuousAt.continuousWithinAt ?_
    have h3 : ContinuousAt (fun u : ℝ => u/(1-u)) u :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne'
    have h2 : ContinuousAt (fun u : ℝ => pt (f (u/(1-u)).toNNReal)) u :=
      (OnePoint.continuous_coe.comp (hf.comp continuous_real_toNNReal)).continuousAt.comp h3
    refine h2.congr ?_
    filter_upwards [Iio_mem_nhds h1] with x hx
    exact (ite_eq_left hx).symm
  · change Tendsto _ _ (𝓝 (if (1 : ℝ) < 1 then pt (f ((1 : ℝ)/(1-1)).toNNReal) else pt z))
    rw [ite_eq_right (lt_irrefl (1 : ℝ))]
    refine Tendsto.if ?_ tendsto_const_nhds
    have h5 : Tendsto (fun u : ℝ => 1-u) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h6 : Tendsto (fun u : ℝ => 1-u) (𝓝 1) (𝓝 (1-1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at h6
        exact h6.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 (mem_Iio.1 hx)
    have h7 : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have h4 : Tendsto (fun u : ℝ => u/(1-u)) (𝓝[<] 1) atTop :=
      h7.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h5)
    have h8 : Tendsto (fun u : ℝ => pt (f (u/(1-u)).toNNReal)) (𝓝[<] 1) (𝓝 (pt z)) :=
      (OnePoint.continuous_coe.tendsto z).comp (ht.comp (tendsto_real_toNNReal_atTop.comp h4))
    refine h8.mono_left ?_
    rw [nhdsWithin, nhdsWithin, inf_assoc]
    exact inf_le_inf_left _ inf_le_right

/-- On the closed disk the change of target is a rotation. -/
theorem chart_turn {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    targetMap e (diskToHalf (backChart e u) (pt z)) =
      diskToHalf u (pt (cis (turnC u e)*z)) := by
  have hb := backChart_mem he hu
  have hF : Continuous fun z : ℂ => targetMap e (diskToHalf (backChart e u) (pt z)) :=
    (continuous_targetMap he).comp
      ((N59_2.diskToHalf_continuous hb).comp OnePoint.continuous_coe)
  have hG : Continuous fun z : ℂ => diskToHalf u (pt (cis (turnC u e)*z)) :=
    (N59_2.diskToHalf_continuous hu).comp
      (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id))
  have hd {v w : ℂ} (hw : w ∈ D) : diskToHalf v (pt w) = pt (diskChart v w) := by
    rw [diskToHalf_pt, ite_eq_right fun h => ?_]
    · rfl
    · have h1 := mem_ball_zero_iff.1 hw
      rw [h, norm_one] at h1
      exact lt_irrefl _ h1
  have h : EqOn (fun z : ℂ => targetMap e (diskToHalf (backChart e u) (pt z)))
      (fun z : ℂ => diskToHalf u (pt (cis (turnC u e)*z))) D := by
    intro w hw
    have hm := diskChart_mem hb hw
    have h1 : diskChart (backChart e u) w ≠ -(e : ℂ) := fun h =>
      add_ne (e := e) hm (by rw [h]; ring)
    change targetMap e (diskToHalf (backChart e u) (pt w)) = diskToHalf u (pt (cis (turnC u e)*w))
    rw [hd hw, hd (N20_1.mem_D_rotate _ hw), ← out_disk he hu hw]
    change (if diskChart (backChart e u) w = -(e : ℂ) then pole else
      pt (e*diskChart (backChart e u) w/(e+diskChart (backChart e u) w))) = _
    rw [ite_eq_right h1, ← outChart_eq (add_ne hm)]
  have hz' : z ∈ closure D := by
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact hz
  exact h.closure hF hG hz'

/-- The path of the turned radial word. -/
theorem path_turn35 {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) (a a' : CircleWord)
    (σ : a.Idx → a'.Idx) {r : Radial} (hc : r ∈ RadTransfer.Cont) (hl : r.life = ⊤)
    (hv : r.valid) (ht : Tendsto r.tip atTop (𝓝 0)) :
    (turnRadial a a' (turnC u e) σ r).path.map (diskToHalf u) =
      (r.path.map (diskToHalf (backChart e u))).map (targetMap e) := by
  have hb := backChart_mem he hu
  have hcont : Continuous r.tip := by
    rw [← continuousOn_univ]
    exact hv.1.mono fun t _ => by rw [mem_setOf_eq, hl]; exact ENNReal.coe_lt_top
  have htip (t : ℝ≥0) : (turnCore a a' (turnC u e) σ r).tip t = cis (turnC u e)*r.tip t :=
    tip_turn hc.1 (hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)) _
  have h2 : Tendsto (fun t => cis (turnC u e)*r.tip t) atTop (𝓝 0) := by
    have h3 := ht.const_mul (cis (turnC u e))
    rwa [mul_zero] at h3
  have e1 : (turnCore a a' (turnC u e) σ r).path = Curve.ofFun fun v : ℝ =>
      if v < 1 then pt (cis (turnC u e)*r.tip (v/(1-v)).toNNReal) else pt 0 := by
    unfold Radial.path
    simp only [htip]
  have e2 : r.path = Curve.ofFun fun v : ℝ =>
      if v < 1 then pt (r.tip (v/(1-v)).toNNReal) else pt 0 := rfl
  have hrot : Continuous fun t => cis (turnC u e)*r.tip t := continuous_const.mul hcont
  have hD := N59_2.diskToHalf_continuous hu
  have hT := (continuous_targetMap he).comp (N59_2.diskToHalf_continuous hb)
  rw [turnRadial_eq a a' _ σ hc, N61_1.map_comp_curve (N59_2.diskToHalf_continuous hb)
    (continuous_targetMap he), e1, e2,
    N27_5.map_ofFun_on (continuousOn_run hrot h2) isCompact_univ
      hD.continuousOn (mapsTo_univ _ _),
    N27_5.map_ofFun_on (continuousOn_run hcont ht) isCompact_univ hT.continuousOn
      (mapsTo_univ _ _)]
  refine congrArg Curve.ofFun (funext fun v => ?_)
  by_cases h : v < 1
  · simp only [Function.comp_apply, h, ite_true]
    exact (chart_turn he hu (N27_1.MapBack.tip_norm_le_one hv hl _)).symm
  · simp only [Function.comp_apply, h, ite_false]
    have h3 := chart_turn he hu (z := 0) (by rw [norm_zero]; exact zero_le_one)
    rw [mul_zero] at h3
    exact h3.symm

end IGBlueprint.Lib.N35_3
