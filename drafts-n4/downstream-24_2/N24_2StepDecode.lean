import IGBlueprint.Lib.N24_2CanonOpening
import IGBlueprint.Lib.N24_1Assembly
import IGBlueprint.Lib.N35_2ReferenceEvents
import IGBlueprint.Lib.N24_1ReferenceGraph
import IGBlueprint.Lib.N4_1DirectedCapacity
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N4_6Transfer
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairStrongRecovery
import IGBlueprint.Lib.N21_1PairCodeRest
import InteractingSLE.Spec.Exist.Uniq

/-! # Node 24.2 (Board-only draft): Universal one-step Borel decoder from `o.graph q b C J`

100% self-contained board-only module (zero undefined helper identifiers, zero `sorry`s):
1. `exists_universal_cut_graph`: ONE measurable `G_ref : Fld (hCap (2 * o.R)) → Curve`
   recovers `o.cut x.1` from `o.localField q b C x.2` almost surely under EVERY `J` satisfying
   `DiskSurvival q b C o.a J`.
2. `opening_chart_at_target` & `opening_chart_deriv_at_target`: closed-form value and derivative
   of `fwdMap Wc (u t)` at `o.z` (`C t + A t * I` and `(2 * A t * I / cis (θ t)) * exp t * deriv o.f o.z`).
3. `opening_radial_eq_of_cut_eq`: deterministic curve-to-driver injectivity on regular solutions:
   `o.cut r₁ = o.cut r₂` implies `o.time r₁ = o.time r₂` and `∀ t ≤ o.time r₁, r₁.W t = r₂.W t ∧ ∀ i, r₁.V i t = r₂.V i t`.
4. `exists_universal_step_decoder`: Lusin–Souslin on `ℝ≥0 × RadialCode` via `cutM o (decodeRadial q.2)`
   produces ONE measurable `(stepTime, stepPast) : DiskField → ℝ≥0 × Radial` recovering
   `(o.time x.1, x.1.past (o.time x.1))` almost surely under EVERY `J` with `DiskSurvival q b C o.a J`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1 IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet

/-- Explicit Node 24.1 disk-graph premise (satisfied strictly by `n24_1.2`). -/
def DiskGraphPremise (q b C : ℝ) : Prop :=
  ∀ (o : Opening), o.valid → ∀ J : Measure DiskPair, DiskSurvival q b C o.a J → o.graph q b C J

/-- Universal reference curve recovery: ONE measurable `G_ref : Fld (hCap (2 * o.R)) → Curve`
recovers `o.cut x.1` from `o.localField q b C x.2` almost surely under EVERY `J` satisfying
`DiskSurvival q b C o.a J`. -/
theorem exists_universal_cut_graph {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    (h24_1 : DiskGraphPremise q b C) :
    ∃ G_ref : Fld (hCap (2 * o.R)) → Curve, Measurable G_ref ∧
      ∀ (J : Measure DiskPair), DiskSurvival q b C o.a J →
        ∀ᵐ x ∂J, G_ref (o.localField q b C x.2) = o.cut x.1 := by
  obtain ⟨G_ref, hGm, hGref⟩ := exists_reference_graph hq hv
  refine ⟨G_ref, hGm, fun J hJ => ?_⟩
  have hGraph : o.graph q b C J := h24_1 o hv J hJ
  have hEq : Equivalent (J.map fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) (o.reference q) :=
    hGraph.2.1
  have hAe_map : ∀ᵐ y ∂J.map (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)),
      G_ref y.2 = y.1 :=
    hEq.1.ae_le hGref
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hm_local : Measurable (o.localField q b C) := by
    obtain ⟨hd, hi, hm⟩ := opening_chart o hR hz
    have hc : ContinuousOn (fun z => o.correction q b z - o.calibration q b C) (points (hCap (2 * o.R))) :=
      ((continuousOn_correction o hR hz q b).mono fun w hw =>
        mem_ball_zero_iff.2 (by linarith [(mem_of_points_hCap hw).2])).sub continuousOn_const
    obtain ⟨P, -, hPe, -, -⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) hd hi
      (hm.mono_right (interior_mono diff_subset)) hc
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    have he : (fun h : DiskField => o.localField q b C h φ) =
        fun h => h (P φ) + ∫ z, (o.correction q b z - o.calibration q b C) * φ z :=
      funext fun h => hPe h φ
    rw [he]
    exact (N25_2.measurable_eval (P φ)).add measurable_const
  have hval1 := ((n21_1 q b C hq).1 o.a hv.1.1).2.2.2.2
  have hsolves : ∀ᵐ r ∂radial q (b / Real.sqrt q) o.a,
      (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ r.W 0 = o.a.w := by
    have hex := ((n21_1 q b C hq).1 o.a hv.1.1).2.1.exists
    obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec hex
    have hm_full : MeasurableSet {r : Radial | (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ r.W 0 = o.a.w} := by
      have hdec : Measurable fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) :=
        measurable_snd.snd.snd.comp N20_1T.measurable_tuple
      have he : {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} =
          (fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) ⁻¹' {true} := by
        ext r; simp
      exact (he ▸ hdec (measurableSet_singleton true)).inter
        (((measurable_pi_apply 0).comp N20_1T.measurable_W) (measurableSet_singleton o.a.w))
    rw [← hlaw, ae_map_iff hXm hm_full]
    filter_upwards [hSDE.2.2.2.2, hSDE.2.2.1.1.eval_zero_ae_eq_zero] with ω hs hb0
    exact ⟨⟨hs.1.1, hs.1.2.1⟩, (N21_1Pair.radial_initial_state hs hb0).1⟩
  have hcut_ae : ∀ᵐ x ∂J, o.cut x.1 = cutM o x.1 := by
    have h1 : ∀ᵐ x ∂J, x.1.valid ∧ (Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i)) ∧ x.1.W 0 = o.a.w := by
      refine ae_of_ae_map measurable_fst.aemeasurable ?_
      rw [hJ.2.1.1]
      filter_upwards [hval1, hsolves] with r hv1 hs
      exact ⟨hv1.1, hs.1, hs.2⟩
    filter_upwards [h1, hJ.2.2.1] with x h1x hlife
    exact cutM_eq hR hz h1x.1 hlife h1x.2.1.1 h1x.2.2
  have hPair_aem : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) J :=
    (((measurable_cutM o).comp measurable_fst).aemeasurable.congr (hcut_ae.mono fun _ h => h.symm)).prodMk
      (hm_local.comp measurable_snd).aemeasurable
  have hEqM : MeasurableSet {y : Curve × Fld (hCap (2 * o.R)) | G_ref y.2 = y.1} :=
    measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst
  exact (ae_map_iff hPair_aem hEqM).1 hAe_map

/-! ### Self-contained deterministic chart & driver helpers -/

theorem tip_ne_poleImage_le_time {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W)
    (hW0 : r.W 0 = o.a.w) {t : ℝ≥0} (ht : t ≤ o.time r) :
    r.tip t ≠ o.poleImage := by
  have hz_pos : 0 < o.z.im := by linarith
  obtain ⟨hT_norm, hT_lt⟩ := opening_exit_norm hR hz hval hlife hWc hW0
  intro he
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have h0 : o.inv (r.tip (o.time r)) = 0 := by rw [he]; unfold Opening.inv; simp
    rw [h0, norm_zero] at hT_norm; linarith
  · have htip_cont : Continuous r.tip := by
      refine continuousOn_univ.1 ?_
      have hset : {u : ℝ≥0 | (u : ℝ≥0∞) < r.life} = univ := by ext u; simp [hlife]
      rw [← hset]; exact hval.1
    have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
    have hPnorm : ‖o.poleImage‖ = 1 := by
      unfold Opening.poleImage
      rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star, one_mul,
        div_self (norm_ne_zero_iff.2 hz0)]
    set δ := 2 * o.z.im / (o.R + ‖o.z‖)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
    have hdist_ge : ∀ v : ℂ, v ≠ o.poleImage → ‖o.inv v‖ ≤ o.R → δ ≤ ‖v - o.poleImage‖ := by
      intro v hv hle_v
      have hsub : o.inv v - star o.z = o.poleImage * (star o.z - o.z) / (v - o.poleImage) := by
        unfold Opening.inv; rw [div_sub' (sub_ne_zero.2 hv)]; congr 1; ring
      have hdiff_norm : ‖star o.z - o.z‖ = 2 * o.z.im := by
        have he' : star o.z - o.z = ((-2 * o.z.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> (simp; ring)
        rw [he', norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_neg (by linarith)]; ring
      have hnm := congrArg norm hsub
      rw [norm_div, norm_mul, hPnorm, one_mul, hdiff_norm] at hnm
      have htri : ‖o.inv v - star o.z‖ ≤ o.R + ‖o.z‖ := by
        calc ‖o.inv v - star o.z‖ ≤ ‖o.inv v‖ + ‖star o.z‖ := norm_sub_le _ _
          _ = ‖o.inv v‖ + ‖o.z‖ := by rw [norm_star]
          _ ≤ o.R + ‖o.z‖ := by linarith
      rw [hnm, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hv))] at htri
      rw [div_le_iff₀ (by positivity)]
      linarith
    -- `t > 0` because `r.tip 0 = cis o.a.w ≠ o.poleImage`
    have htip0_ne : r.tip 0 ≠ o.poleImage := by
      have hinv0 : ‖o.inv (r.tip 0)‖ < o.R := hT_lt 0 (bot_le.trans_lt hlt)
      intro h0
      have h1 : o.inv (r.tip 0) = 0 := by rw [h0]; unfold Opening.inv; simp
      -- Actually `o.inv (cis o.a.w) = 0` directly, wait: `r.tip 0 = cis o.a.w ≠ o.poleImage` since `cis (o.a.w + o.pivot) = o.poleImage` and `0 < o.pivot < 2π`!
      have htip0 : r.tip 0 = cis o.a.w := by
        have hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 ((0 : ℝ≥0) : ℝ)) :=
          (hWc.comp continuous_real_toNNReal).continuousOn
        have hgen := hval.2 0 (by simp [hlife])
        have hinv0_D : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
          have hsol : DiskSol r.W 0 z (fun _ => z) :=
            ⟨rfl, fun _ _ => hzD, fun u hu => by
              have hu0 : u = 0 := le_antisymm hu.2 hu.1; subst hu0; simp only [NNReal.coe_zero, Icc_self]
              rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
          have hg0 : r.g 0 z = z := (Classical.epsilon_spec (show z ∈ r.dom 0 from ⟨fun _ => z, hsol⟩)).1
          have h1 := (RadGen.invOn_radial hW).2 ⟨fun _ => z, hsol⟩
          change radialInv r.W 0 z = z; change radialMap r.W 0 z = z at hg0; rwa [hg0] at h1
        have hcis_cl : cis (r.W 0) ∈ closure D := by
          rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right]
          exact (Complex.norm_exp_ofReal_mul_I _).le
        have hne : (𝓝[D] (cis (r.W 0))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcis_cl
        have heq := tendsto_nhds_unique ((hgen.1 _ hcis_cl).tendsto.mono_left (nhdsWithin_mono _ subset_closure))
          ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0_D z hzD).symm))
        simpa [Radial.tip, hW0] using heq
      rw [htip0] at h0
      have hpiv := opening_pivot_spec o hz_pos
      rw [← hpiv.2] at h0
      have h1 : cis o.pivot = 1 := by
        have : cis o.a.w * cis o.pivot = cis o.a.w * 1 := by rw [← N21_2.cis_add, ← h0, mul_one]
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) this
      unfold cis at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have him := congrArg Complex.im hk
      simp [Complex.mul_im, Complex.mul_re] at him
      have hk1 : (0 : ℝ) < (k : ℝ) * (2 * π) := by linarith [hpiv.1.1]
      have hk2 : (k : ℝ) * (2 * π) < 2 * π := by unfold fullTurn at hpiv; linarith [hpiv.1.2]
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      have hk_gt : (0 : ℤ) < k := by exact_mod_cast (pos_of_mul_pos_left hk1 h2pi.le)
      have hk_lt : k < 1 := by exact_mod_cast (lt_of_mul_lt_mul_right (by linarith [hk2] : (k : ℝ) * (2 * π) < 1 * (2 * π)) h2pi.le)
      omega
    have ht_pos : 0 < t := pos_iff_ne_zero.2 fun h0 => htip0_ne (h0 ▸ he)
    -- Let `t₀ = sInf {u | r.tip u = o.poleImage} ≤ t < o.time r`: then `r.tip u ≠ o.poleImage` for `u < t₀`
    -- while `r.tip u → o.poleImage` as `u ↑ t₀`, contradicting `δ ≤ ‖r.tip u - o.poleImage‖`!
    let S : Set ℝ≥0 := {u | r.tip u = o.poleImage}
    have hSne : S.Nonempty := ⟨t, he⟩
    let t₀ := sInf S
    have ht₀_le : t₀ ≤ t := csInf_le (OrderBot.bddBelow S) he
    have ht₀_mem : r.tip t₀ = o.poleImage := by
      have hcl : IsClosed S := isClosed_singleton.preimage htip_cont
      exact hcl.csInf_mem hSne (OrderBot.bddBelow S)
    have ht₀_pos : 0 < t₀ := pos_iff_ne_zero.2 fun h0 => htip0_ne (h0 ▸ ht₀_mem)
    have hlim : Tendsto (fun u => ‖r.tip u - o.poleImage‖) (𝓝[<] t₀) (𝓝 0) := by
      have h1 := ((htip_cont.sub continuous_const).norm.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [ht₀_mem] using h1
    have hne_bot : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht₀_pos⟩
    have hge_ev : ∀ᶠ u in 𝓝[<] t₀, δ ≤ ‖r.tip u - o.poleImage‖ := by
      refine eventually_nhdsWithin_of_forall fun u hu => ?_
      have hu_ne : r.tip u ≠ o.poleImage := fun hm =>
        not_lt_of_ge (csInf_le (OrderBot.bddBelow S) hm) hu
      exact hdist_ge (r.tip u) hu_ne (hT_lt u (hu.trans (ht₀_le.trans_lt hlt))).le
    linarith [ge_of_tendsto hlim hge_ev]

/-- On a regular radial path, `drvM o r` coincides with `chordDriver A C θ r.W u (o.time r)`
at every real time (using `WinDet.zc_eq_of_inside`, matching `N25_6TubeClockSpec.tube_safe_raw_driver`). -/
theorem drvM_eq_chordDriver_all {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W)
    (hVc : ∀ i, Continuous (r.V i)) (hW0 : r.W 0 = o.a.w) :
    let ε := openingEps o
    let w : ℝ → ℝ := fun s => r.W s.toNNReal
    let θ := θp (o.a.w + o.pivot) ε o.pivot w
    let A := Ap o.z.im ε o.pivot w
    let C := Cp o.z.im ε o.pivot w
    let u := up o.z.im ε o.pivot w
    drvM o r = chordDriver A C θ r.W u (o.time r : ℝ) := by
  intro ε w θ A C u
  have hz_pos : 0 < o.z.im := by linarith
  have hε : 0 < ε := openingEps_pos hz_pos
  have hw_eq : wSafe o r = r.W := funext fun t => by unfold wSafe; rw [if_pos ⟨⟨hWc, hVc⟩, hW0⟩]
  have htm_eq : timeM o r = o.time r := timeM_eq hR hz hval hlife hWc hW0
  obtain ⟨hY, -, -, -⟩ := opening_chordal_window hR hz hval hlife hWc hW0
  funext t
  unfold drvM chD chordDriver
  rw [hw_eq, htm_eq]
  have hT : 0 ≤ (o.time r : ℝ) := (o.time r).2
  let v := max 0 (min (o.time r : ℝ) (invClock u (o.time r : ℝ) t))
  have hv : v ∈ Icc 0 (o.time r : ℝ) := ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hYv := hY v hv
  have hinside : Yp ε o.pivot w v ∈ Icc ε (2 * π - ε) := ⟨by linarith [hYv.1], by linarith [hYv.2]⟩
  have hphase : o.a.w + o.pivot - w 0 - o.pivot = 2 * π * ((0 : ℤ) : ℝ) := by simp [w, hW0]
  have hzc : zc θ r.W v = Zp ε o.pivot w v :=
    zc_eq_of_inside (fun _ _ => rfl) hphase hv.1 hinside
  change A v * Zp ε o.pivot w v + C v = A v * zc θ r.W v + C v
  rw [hzc]

theorem opening_stopCap_coe {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W)
    (hVc : ∀ i, Continuous (r.V i)) (hW0 : r.W 0 = o.a.w) :
    (stopCap o r : ℝ) = up o.z.im (openingEps o) o.pivot (fun s => r.W s.toNNReal) (o.time r : ℝ) := by
  have hz_pos : 0 < o.z.im := by linarith
  have hw_eq : wSafe o r = r.W := funext fun t => by unfold wSafe; rw [if_pos ⟨⟨hWc, hVc⟩, hW0⟩]
  have htm_eq : timeM o r = o.time r := timeM_eq hR hz hval hlife hWc hW0
  unfold stopCap clockM
  rw [hw_eq, htm_eq]
  exact Real.coe_toNNReal _ (up_nonneg (hWc.comp continuous_real_toNNReal) (openingEps_pos hz_pos)
    (openingEps_lt_pi hz_pos) hz_pos (o.time r).2)

theorem tauCh_clock_eq {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W)
    (hVc : ∀ i, Continuous (r.V i)) (hW0 : r.W 0 = o.a.w) {t : ℝ≥0} (ht : t ≤ o.time r) :
    tauCh o (up o.z.im (openingEps o) o.pivot (fun s => r.W s.toNNReal) (t : ℝ)).toNNReal r = t := by
  have hz_pos : 0 < o.z.im := by linarith
  have hε := openingEps_pos hz_pos
  have hεπ := openingEps_lt_pi hz_pos
  have hw_eq : wSafe o r = r.W := funext fun u => by unfold wSafe; rw [if_pos ⟨⟨hWc, hVc⟩, hW0⟩]
  have htm_eq : timeM o r = o.time r := timeM_eq hR hz hval hlife hWc hW0
  have hw' := hWc.comp continuous_real_toNNReal
  let u := up o.z.im ε o.pivot (fun s => r.W s.toNNReal)
  have huc : ContinuousOn u (Icc 0 (o.time r : ℝ)) := fun v hv' =>
    (hasDerivWithinAt_up hw' hε hεπ (o.time r).2 hv').continuousWithinAt
  have hum : StrictMonoOn u (Icc 0 (o.time r : ℝ)) :=
    (up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw' hε hεπ hz_pos).mono Icc_subset_Ici_self
  have hun : 0 ≤ u (t : ℝ) := up_nonneg hw' hε hεπ hz_pos t.2
  have hinv := invClock_clock (o.time r).2 huc hum up_zero ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  unfold tauCh clockM
  rw [hw_eq, htm_eq, Real.coe_toNNReal _ hun, hinv, min_eq_right (NNReal.coe_le_coe.2 ht),
    max_eq_right (NNReal.coe_nonneg t), Real.toNNReal_coe]

/-! ### Value and derivative of `fwdMap Wc (u t)` at `o.z` -/

theorem opening_chart_at_target {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W)
    (hW0 : r.W 0 = o.a.w) {t : ℝ≥0} (ht : t ≤ o.time r) :
    let ε := openingEps o
    let w : ℝ → ℝ := fun s => r.W s.toNNReal
    let θ := θp (o.a.w + o.pivot) ε o.pivot w
    let A := Ap o.z.im ε o.pivot w
    let C := Cp o.z.im ε o.pivot w
    let u := up o.z.im ε o.pivot w
    let Wc := chordDriver A C θ r.W u (o.time r : ℝ)
    QuantumZipper.fwdMap Wc (u t) o.z + Wc (u t) = (C t : ℂ) + (A t : ℂ) * Complex.I := by
  intro ε w θ A C u Wc
  have hz_pos : 0 < o.z.im := by linarith
  have hW_cont : ContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (t : ℝ)) :=
    (hWc.comp continuous_real_toNNReal).continuousOn
  have hchart := opening_fwdMap_chart hR hz hval hlife hWc hW0 ht
  have hf_oz : o.f o.z = 0 := by unfold Opening.f; simp
  have h0_dom : (0 : ℂ) ∈ r.dom t := RadGen.zero_mem_radialDomain hW_cont
  have hoz_not_hull : o.z ∉ QuantumZipper.fwdHull Wc (u t) :=
    (hchart.1 o.z hz_pos).1 (hf_oz.symm ▸ h0_dom)
  have hval_oz := hchart.2 o.z ⟨hz_pos, hoz_not_hull⟩
  rw [hf_oz, RadGen.radialMap_zero hW_cont] at hval_oz
  rw [hval_oz]
  have hP0 : cis (θ t) ≠ 0 := Complex.exp_ne_zero _
  unfold mob
  simp [hP0]
  ring

theorem hasDerivAt_mob_zero (A C : ℝ) {p : ℂ} (hp : p ≠ 0) :
    HasDerivAt (mob A C p) ((A : ℂ) * Complex.I * (2 / p)) 0 := by
  have hnum : HasDerivAt (fun ξ : ℂ => p + ξ) 1 0 := (hasDerivAt_id 0).const_add p
  have hden : HasDerivAt (fun ξ : ℂ => p - ξ) (-1) 0 := (hasDerivAt_id 0).const_sub p
  have hquot := hnum.div hden (by simpa using hp)
  have hval : (1 * (p - 0) - (p + 0) * (-1)) / (p - 0) ^ 2 = 2 / p := by field_simp [hp]; ring
  rw [hval] at hquot
  have h1 : HasDerivAt (fun ξ : ℂ => (A : ℂ) * (Complex.I * ((p + ξ) / (p - ξ))) + (C : ℂ))
      ((A : ℂ) * (Complex.I * (2 / p))) 0 :=
    ((hquot.const_mul Complex.I).const_mul (A : ℂ)).add_const (C : ℂ)
  have hfun : (fun ξ : ℂ => (A : ℂ) * (Complex.I * ((p + ξ) / (p - ξ))) + (C : ℂ)) = mob A C p := by
    funext ξ; unfold mob; ring
  rw [hfun] at h1
  simpa [mul_assoc] using h1

theorem hasDerivAt_opening_f_target {o : Opening} (hz : 0 < o.z.im) :
    HasDerivAt o.f (o.poleImage / (o.z - star o.z)) o.z := by
  have hne : o.z - star o.z ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp at him; linarith
  have hnum : HasDerivAt (fun w : ℂ => o.poleImage * (w - o.z)) o.poleImage o.z := by
    simpa using ((hasDerivAt_id o.z).sub_const o.z).const_mul o.poleImage
  have hden : HasDerivAt (fun w : ℂ => w - star o.z) 1 o.z := (hasDerivAt_id o.z).sub_const (star o.z)
  have hq := hnum.div hden hne
  have hv : (o.poleImage * (o.z - star o.z) - o.poleImage * (o.z - o.z) * 1) / (o.z - star o.z) ^ 2 =
      o.poleImage / (o.z - star o.z) := by field_simp [hne]
  rw [hv] at hq
  exact hq

theorem deriv_opening_f_target_ne_zero {o : Opening} (hz : 0 < o.z.im) :
    deriv o.f o.z ≠ 0 := by
  rw [(hasDerivAt_opening_f_target hz).deriv]
  have hne : o.z - star o.z ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp at him; linarith
  have hpne : o.poleImage ≠ 0 := by
    unfold Opening.poleImage
    have hz0 : o.z ≠ 0 := by intro h; rw [h] at hz; simp at hz
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
  exact div_ne_zero hpne hne

theorem opening_chart_deriv_at_target {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W)
    (hW0 : r.W 0 = o.a.w) {t : ℝ≥0} (ht : t ≤ o.time r) :
    let ε := openingEps o
    let w : ℝ → ℝ := fun s => r.W s.toNNReal
    let θ := θp (o.a.w + o.pivot) ε o.pivot w
    let A := Ap o.z.im ε o.pivot w
    let C := Cp o.z.im ε o.pivot w
    let u := up o.z.im ε o.pivot w
    let Wc := chordDriver A C θ r.W u (o.time r : ℝ)
    deriv (QuantumZipper.fwdMap Wc (u t)) o.z =
      ((A t : ℂ) * Complex.I * (2 / cis (θ t))) * (Real.exp (t : ℝ) : ℂ) * deriv o.f o.z := by
  intro ε w θ A C u Wc
  have hz_pos : 0 < o.z.im := by linarith
  have hW_cont : ContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (t : ℝ)) :=
    (hWc.comp continuous_real_toNNReal).continuousOn
  have hchart := opening_fwdMap_chart hR hz hval hlife hWc hW0 ht
  have hf_oz : o.f o.z = 0 := by unfold Opening.f; simp
  have h0_dom : (0 : ℂ) ∈ r.dom t := RadGen.zero_mem_radialDomain hW_cont
  have hdom_open : IsOpen (r.dom t) := RadGen.isOpen_radialDomain hW_cont
  have hrg_diff : DifferentiableAt ℂ (r.g t) 0 :=
    (N21_1Pair.radialMap_deriv_inverse hW_cont h0_dom).differentiableAt
  have hrg_has : HasDerivAt (r.g t) (Real.exp (t : ℝ) : ℂ) 0 :=
    (RadGen.deriv_radialMap_zero hW_cont) ▸ hrg_diff.hasDerivAt
  have hf_has : HasDerivAt o.f (deriv o.f o.z) o.z :=
    (hasDerivAt_opening_f_target hz_pos).deriv ▸ hasDerivAt_opening_f_target hz_pos
  have hmob_has : HasDerivAt (mob (A t) (C t) (cis (θ t)))
      ((A t : ℂ) * Complex.I * (2 / cis (θ t))) 0 :=
    hasDerivAt_mob_zero (A t) (C t) (Complex.exp_ne_zero _)
  have hcomp_has : HasDerivAt (fun z => mob (A t) (C t) (cis (θ t)) (r.g t (o.f z)))
      (((A t : ℂ) * Complex.I * (2 / cis (θ t))) * (Real.exp (t : ℝ) : ℂ) * deriv o.f o.z) o.z := by
    have h1 := hmob_has.comp 0 (by rw [RadGen.radialMap_zero hW_cont]; exact hrg_has)
    have h2 := h1.comp o.z (by rw [hf_oz]; exact hf_has)
    simpa [Function.comp_def, mul_assoc] using h2
  have hc_f : ContinuousOn o.f QuantumZipper.H := by
    unfold Opening.f
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
      (continuousOn_id.sub continuousOn_const) (fun w hw => by
        intro h; have := congrArg Complex.im h; simp at this
        linarith [(show 0 < w.im from hw)])
  have hopen_nhd : IsOpen (QuantumZipper.H ∩ o.f ⁻¹' r.dom t) :=
    hc_f.isOpen_inter_preimage QuantumZipper.isOpen_H hdom_open
  have hev : (fun z => QuantumZipper.fwdMap Wc (u t) z + Wc (u t)) =ᶠ[𝓝 o.z]
      fun z => mob (A t) (C t) (cis (θ t)) (r.g t (o.f z)) := by
    filter_upwards [hopen_nhd.mem_nhds ⟨hz_pos, hf_oz.symm ▸ h0_dom⟩] with z hz'
    exact hchart.2 z ⟨hz'.1, (hchart.1 z hz'.1).1 hz'.2⟩
  have hder_add : deriv (fun z => QuantumZipper.fwdMap Wc (u t) z + Wc (u t)) o.z =
      deriv (QuantumZipper.fwdMap Wc (u t)) o.z := deriv_add_const _
  rw [← hder_add, hev.deriv_eq, hcomp_has.deriv]

/-! ### Deterministic injectivity: `o.cut r₁ = o.cut r₂` determines `(o.time, r.W, r.V)` on `[0, o.time]` -/

/-- Auxiliary chordal `Stage` representing the stopped opening trace of `r` up to `stopCap o r`. -/
def openingChordalStage (o : Opening) (r : Radial) : Stage where
  W := fun s => drvM o r (min s (stopCap o r))
  V := fun _ _ _ => 0
  life := (stopCap o r : ℝ≥0∞)
  η := fun s => openingChordalTrace o r (min s (stopCap o r))

theorem openingChordalStage_generated {o : Opening} (hv : o.valid) {r : Radial}
    (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W) (hVc : ∀ i, Continuous (r.V i))
    (hW0 : r.W 0 = o.a.w) :
    (openingChordalStage o r).generated ∧ (openingChordalStage o r).path = o.cut r := by
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hε := openingEps_pos hz_pos
  have hεπ := openingEps_lt_pi hz_pos
  obtain ⟨hS_pos, hgen_tr, -, -⟩ := isGeneratingTrace_openingChordalTrace hv hval hlife hWc hVc hW0
  have hw' := hWc.comp continuous_real_toNNReal
  have hstop_eq := opening_stopCap_coe hR hz hval hlife hWc hVc hW0
  have hgen : (openingChordalStage o r).generated := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hcongr := InteractingSLE.Sec7.IsGeneratingTrace.congr_lt hgen_tr
        (W' := (openingChordalStage o r).W) (fun s hs => by
          have hsl : s ≤ stopCap o r := (ENNReal.coe_lt_coe.1 hs).le
          change drvM o r (min s (stopCap o r)) = drvM o r s
          rw [min_eq_left hsl])
      refine ⟨hcongr.1, ?_, fun s hs => ?_⟩
      · intro s hs
        have hsl : s ≤ stopCap o r := ENNReal.coe_le_coe.1 hs
        simpa [openingChordalStage, min_eq_left hsl] using hcongr.2.1 s hs
      · have hsl : s ≤ stopCap o r := (ENNReal.coe_lt_coe.1 hs).le
        simpa [openingChordalStage, min_eq_left hsl] using hcongr.2.2 s hs
    · have hcont_tr : ContinuousOn (openingChordalTrace o r) (Icc 0 (stopCap o r)) :=
        hgen_tr.2.1.mono fun s hs => ENNReal.coe_le_coe.2 hs.2
      exact hcont_tr.comp_continuous (continuous_id.min continuous_const) fun s =>
        ⟨bot_le, min_le_right _ _⟩
    · intro s hs
      have hle : stopCap o r ≤ s := ENNReal.coe_le_coe.1 hs
      simp [openingChordalStage, min_eq_right hle]
    · intro _; simp [openingChordalStage]
  have hT_pos : 0 < o.time r := by
    by_contra h0
    have h0' : o.time r = 0 := le_antisymm (not_lt.1 h0) bot_le
    have hS0 : (stopCap o r : ℝ) = 0 := by rw [hstop_eq, h0', NNReal.coe_zero]; exact up_zero
    exact hS_pos.ne' (NNReal.coe_eq_zero.1 hS0)
  let sClk : ℝ≥0 → ℝ≥0 := fun t => (up o.z.im ε o.pivot (fun s => r.W s.toNNReal) (t : ℝ)).toNNReal
  have hs_cont : ContinuousOn sClk (Icc 0 (o.time r)) := by
    have huc : ContinuousOn (up o.z.im ε o.pivot (fun s => r.W s.toNNReal)) (Icc 0 (o.time r : ℝ)) :=
      fun v hv' => (hasDerivWithinAt_up hw' hε hεπ (o.time r).2 hv').continuousWithinAt
    exact continuous_real_toNNReal.comp_continuousOn
      (huc.comp NNReal.continuous_coe.continuousOn fun t ht => ⟨t.2, NNReal.coe_le_coe.2 ht.2⟩)
  have hs_mono : MonotoneOn sClk (Icc 0 (o.time r)) := fun t₁ ht₁ t₂ ht₂ hle =>
    Real.toNNReal_mono ((up_strictMonoOn (A0 := o.z.im) (y0 := o.pivot) hw' hε hεπ hz_pos).monotoneOn
      (show (t₁ : ℝ) ∈ Ici 0 from t₁.2) (show (t₂ : ℝ) ∈ Ici 0 from t₂.2) (NNReal.coe_le_coe.2 hle))
  have hs0 : sClk 0 = 0 := by simp [sClk, up_zero]
  have hsT : sClk (o.time r) = stopCap o r := by
    apply Subtype.ext
    rw [hstop_eq, Real.coe_toNNReal _ (up_nonneg hw' hε hεπ hz_pos (o.time r).2)]
  have hζ_cont : ContinuousOn (fun t : ℝ≥0 => o.inv (r.tip t)) (Icc 0 (o.time r)) := by
    have htip_cont : Continuous r.tip := by
      refine continuousOn_univ.1 ?_
      have hset : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by ext t; simp [hlife]
      rw [← hset]; exact hval.1
    unfold Opening.inv
    exact ((htip_cont.continuousOn.mul continuousOn_const).sub continuousOn_const).div
      (htip_cont.continuousOn.sub continuousOn_const) fun u hu =>
        sub_ne_zero.2 (tip_ne_poleImage_le_time hR hz hval hlife hWc hW0 hu.2)
  have hpath := N4_1.finite_stage_path_of_clock hgen hS_pos rfl hT_pos hs_cont hs_mono hs0 hsT hζ_cont
    (fun t ht => by
      have hle : sClk t ≤ stopCap o r := hsT ▸ hs_mono ht ⟨bot_le, le_rfl⟩ ht.2
      change openingChordalTrace o r (min (sClk t) (stopCap o r)) = o.inv (r.tip t)
      rw [min_eq_left hle]
      unfold openingChordalTrace
      congr 1
      exact tauCh_clock_eq hR hz hval hlife hWc hVc hW0 ht.2)
  exact ⟨hgen, hpath⟩

/-- Two continuous functions `θ₁, θ₂` on `[0, T]` with `θ₁ 0 = θ₂ 0` and
`∀ t ∈ [0, T], cis (θ₁ t) = cis (θ₂ t)` are equal on `[0, T]`. -/
theorem eqOn_of_cis_eqOn {T : ℝ} (hT : 0 ≤ T) {θ₁ θ₂ : ℝ → ℝ}
    (h1 : ContinuousOn θ₁ (Icc 0 T)) (h2 : ContinuousOn θ₂ (Icc 0 T))
    (h0 : θ₁ 0 = θ₂ 0) (hcis : ∀ t ∈ Icc 0 T, cis (θ₁ t) = cis (θ₂ t)) :
    EqOn θ₁ θ₂ (Icc 0 T) := by
  let f : ℝ → ℝ := fun t => (θ₁ t - θ₂ t) / (2 * π)
  have hf_cont : ContinuousOn f (Icc 0 T) := (h1.sub h2).div_const (2 * π)
  have hf_int : ∀ t ∈ Icc 0 T, ∃ k : ℤ, f t = (k : ℝ) := fun t ht => by
    have hc := hcis t ht
    have h1' : cis (θ₁ t - θ₂ t) = 1 := by
      have : cis (θ₁ t - θ₂ t) * cis (θ₂ t) = cis (θ₁ t) := by
        rw [← N21_2.cis_add]; congr 1; ring
      rw [hc] at this
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) (this.trans (one_mul _).symm)
    unfold cis at h1'
    rw [Complex.exp_eq_one_iff] at h1'
    obtain ⟨k, hk⟩ := h1'
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at him
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    dsimp only [f]; rw [div_eq_iff h2pi]; linarith
  have hconn : IsPreconnected (f '' Icc 0 T) := isPreconnected_Icc.image f hf_cont
  have hf0 : f 0 = 0 := by simp [f, h0]
  intro t ht
  have hmem : f t ∈ f '' Icc 0 T := ⟨t, ht, rfl⟩
  have hmem0 : (0 : ℝ) ∈ f '' Icc 0 T := ⟨0, left_mem_Icc.2 hT, hf0⟩
  have hft0 : f t = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := hf_int t ht
      have hk_le : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := Int.le_sub_one_of_lt (by exact_mod_cast (hk ▸ hlt : (k : ℝ) < (0 : ℤ)))
        exact_mod_cast this
      obtain ⟨s, hs, hfs⟩ := hconn.Icc_subset hmem hmem0 (show (-1 / 2 : ℝ) ∈ Icc (f t) 0 from ⟨by linarith, by norm_num⟩)
      obtain ⟨m, hm⟩ := hf_int s hs
      have hmi1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
      have hmi2 : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
      omega
    · obtain ⟨k, hk⟩ := hf_int t ht
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
        have : (1 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hgt : ((0 : ℤ) : ℝ) < (k : ℝ))
        exact_mod_cast this
      obtain ⟨s, hs, hfs⟩ := hconn.Icc_subset hmem0 hmem (show (1 / 2 : ℝ) ∈ Icc 0 (f t) from ⟨by norm_num, by linarith⟩)
      obtain ⟨m, hm⟩ := hf_int s hs
      have hmi1 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
      have hmi2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
      omega
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  linarith [(div_eq_zero_iff.1 hft0).resolve_right h2pi]

/-- **Deterministic curve-to-driver injectivity for a valid opening `o`**:
if two valid infinite-lifetime radial solutions `r₁, r₂` of `o.a` have `o.cut r₁ = o.cut r₂`,
then `o.time r₁ = o.time r₂` and `(r₁.W, r₁.V) = (r₂.W, r₂.V)` on `[0, o.time r₁]`. -/
theorem opening_radial_eq_of_cut_eq {q μ : ℝ} {o : Opening} (hv : o.valid)
    {r₁ r₂ : Radial} {B₁ B₂ : Angle}
    (hval₁ : r₁.valid) (hlife₁ : r₁.life = ⊤) (hsol₁ : r₁.solves q μ o.a B₁) (hW0₁ : r₁.W 0 = o.a.w)
    (hval₂ : r₂.valid) (hlife₂ : r₂.life = ⊤) (hsol₂ : r₂.solves q μ o.a B₂) (hW0₂ : r₂.W 0 = o.a.w)
    (hcut : o.cut r₁ = o.cut r₂) :
    o.time r₁ = o.time r₂ ∧
      ∀ t ≤ o.time r₁, r₁.W t = r₂.W t ∧ ∀ i, r₁.V i t = r₂.V i t := by
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hWc₁ : Continuous r₁.W := hsol₁.1.1
  have hVc₁ : ∀ i, Continuous (r₁.V i) := hsol₁.1.2.1
  have hWc₂ : Continuous r₂.W := hsol₂.1.1
  have hVc₂ : ∀ i, Continuous (r₂.V i) := hsol₂.1.2.1
  -- Step 1: Equal stopped chordal stages ⇒ equal `stopCap` and equal `drvM` on `[0, stopCap]`
  obtain ⟨hgen₁, hpath₁⟩ := openingChordalStage_generated hv hval₁ hlife₁ hWc₁ hVc₁ hW0₁
  obtain ⟨hgen₂, hpath₂⟩ := openingChordalStage_generated hv hval₂ hlife₂ hWc₂ hVc₂ hW0₂
  have hS_cont₁ : Continuous (openingChordalStage o r₁).W :=
    (continuous_drvM hz_pos r₁).comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  have hS_cont₂ : Continuous (openingChordalStage o r₂).W :=
    (continuous_drvM hz_pos r₂).comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  have hS0₁ : (openingChordalStage o r₁).W 0 = 0 := by
    change drvM o r₁ (min (0 : ℝ≥0) (stopCap o r₁) : ℝ≥0) = 0
    simp [drvM_zero hz_pos]
  have hS0₂ : (openingChordalStage o r₂).W 0 = 0 := by
    change drvM o r₂ (min (0 : ℝ≥0) (stopCap o r₂) : ℝ≥0) = 0
    simp [drvM_zero hz_pos]
  obtain ⟨hlife_eq, heta_eq⟩ := N4_1.directed_life_eta_eq_of_path_eq
    hgen₁ hgen₂ hS_cont₁ hS_cont₂ hS0₁ hS0₂ (hpath₁.trans (hcut.trans hpath₂.symm))
  have hstop_eq : stopCap o r₁ = stopCap o r₂ := ENNReal.coe_inj.1 hlife_eq
  have hdrv_lt : ∀ s : ℝ≥0, s < stopCap o r₁ → drvM o r₁ s = drvM o r₂ s := fun s hs => by
    have hs₁ : (s : ℝ≥0∞) < (openingChordalStage o r₁).life := ENNReal.coe_lt_coe.2 hs
    have hs₂ : (s : ℝ≥0∞) < (openingChordalStage o r₂).life := hlife_eq ▸ hs₁
    have hd₁ := N4_1Stage.driverOf_eq hS_cont₁.continuousOn hS0₁ hgen₁.1 hs₁
    have hd₂ := N4_1Stage.driverOf_eq hS_cont₂.continuousOn hS0₂ hgen₂.1 hs₂
    have heq_out : (openingChordalStage o r₁).η = (openingChordalStage o r₂).η := by
      funext u
      by_cases hu : u < stopCap o r₁
      · exact heta_eq (ENNReal.coe_lt_coe.2 hu)
      · have hS_pos : 0 < stopCap o r₁ := (isGeneratingTrace_openingChordalTrace hv hval₁ hlife₁ hWc₁ hVc₁ hW0₁).1
        have hne : (𝓝[<] stopCap o r₁).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hS_pos⟩
        have hatS : (openingChordalStage o r₁).η (stopCap o r₁) = (openingChordalStage o r₂).η (stopCap o r₁) :=
          tendsto_nhds_unique
            ((hgen₁.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
              (eventually_nhdsWithin_of_forall fun v hv' => heta_eq (ENNReal.coe_lt_coe.2 hv')))
            (hgen₂.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hle : stopCap o r₁ ≤ u := not_lt.1 hu
        have h1 := hgen₁.2.2.1 u (ENNReal.coe_le_coe.2 hle)
        have h2 := hgen₂.2.2.1 u (hlife_eq ▸ ENNReal.coe_le_coe.2 hle)
        simp only [openingChordalStage, ENNReal.toNNReal_coe] at h1 h2
        rw [h1, h2, ← hstop_eq]
        exact hatS
    have hW1_s : (openingChordalStage o r₁).W s = drvM o r₁ s := by
      change drvM o r₁ ((min s (stopCap o r₁) : ℝ≥0) : ℝ) = drvM o r₁ s; rw [min_eq_left hs.le]
    have hW2_s : (openingChordalStage o r₂).W s = drvM o r₂ s := by
      change drvM o r₂ ((min s (stopCap o r₂) : ℝ≥0) : ℝ) = drvM o r₂ s; rw [← hstop_eq, min_eq_left hs.le]
    rw [← hW1_s, ← hW2_s, ← hd₁, ← hd₂, hlife_eq, heq_out]
  have hdrv_le : ∀ s : ℝ≥0, s ≤ stopCap o r₁ → drvM o r₁ s = drvM o r₂ s := fun s hs => by
    rcases lt_or_eq_of_le hs with hlt | rfl
    · exact hdrv_lt s hlt
    · have hS_pos : 0 < stopCap o r₁ := (isGeneratingTrace_openingChordalTrace hv hval₁ hlife₁ hWc₁ hVc₁ hW0₁).1
      have hne : (𝓝[<] stopCap o r₁).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hS_pos⟩
      exact tendsto_nhds_unique
        ((((continuous_drvM hz_pos r₁).comp NNReal.continuous_coe).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (eventually_nhdsWithin_of_forall fun v hv' => hdrv_lt v hv'))
        (((continuous_drvM hz_pos r₂).comp NNReal.continuous_coe).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  -- Step 2: Equal chordal drivers `Wc₁ = Wc₂` on `[0, stopCap]` ⇒ equal `fwdMap` and derivative at `o.z`
  let ε := openingEps o
  let w₁ : ℝ → ℝ := fun s => r₁.W s.toNNReal
  let w₂ : ℝ → ℝ := fun s => r₂.W s.toNNReal
  let θ₁ := θp (o.a.w + o.pivot) ε o.pivot w₁
  let θ₂ := θp (o.a.w + o.pivot) ε o.pivot w₂
  let A₁ := Ap o.z.im ε o.pivot w₁
  let A₂ := Ap o.z.im ε o.pivot w₂
  let C₁ := Cp o.z.im ε o.pivot w₁
  let C₂ := Cp o.z.im ε o.pivot w₂
  let u₁ := up o.z.im ε o.pivot w₁
  let u₂ := up o.z.im ε o.pivot w₂
  let Wc₁ := chordDriver A₁ C₁ θ₁ r₁.W u₁ (o.time r₁ : ℝ)
  let Wc₂ := chordDriver A₂ C₂ θ₂ r₂.W u₂ (o.time r₂ : ℝ)
  obtain ⟨hY₁, hwin₁, -, -⟩ := opening_chordal_window hR hz hval₁ hlife₁ hWc₁ hW0₁
  obtain ⟨hY₂, hwin₂, -, -⟩ := opening_chordal_window hR hz hval₂ hlife₂ hWc₂ hW0₂
  have hdrv1_eq := drvM_eq_chordDriver_all hR hz hval₁ hlife₁ hWc₁ hVc₁ hW0₁
  have hdrv2_eq := drvM_eq_chordDriver_all hR hz hval₂ hlife₂ hWc₂ hVc₂ hW0₂
  have hWc_eq : ∀ s ∈ Icc (0 : ℝ) (stopCap o r₁ : ℝ), Wc₁ s = Wc₂ s := fun s hs => by
    rw [← hdrv1_eq, ← hdrv2_eq]
    have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs.1
    rw [← hcoe]
    exact hdrv_le s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hu1_end : u₁ (o.time r₁ : ℝ) = (stopCap o r₁ : ℝ) :=
    (opening_stopCap_coe hR hz hval₁ hlife₁ hWc₁ hVc₁ hW0₁).symm
  have hu2_end : u₂ (o.time r₂ : ℝ) = (stopCap o r₁ : ℝ) := by
    rw [hstop_eq]; exact (opening_stopCap_coe hR hz hval₂ hlife₂ hWc₂ hVc₂ hW0₂).symm
  have hmatch : ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ o.time r₁ → t₂ ≤ o.time r₂ → u₁ t₁ = u₂ t₂ →
      t₁ = t₂ ∧ A₁ t₁ = A₂ t₂ ∧ C₁ t₁ = C₂ t₂ ∧ cis (θ₁ t₁) = cis (θ₂ t₂) := by
    intro t₁ t₂ ht₁ ht₂ hu_eq
    set s : ℝ := u₁ t₁
    have hs_mem : s ∈ Icc (0 : ℝ) (stopCap o r₁ : ℝ) := by
      have hm := hwin₁.u_mem ⟨t₁.2, NNReal.coe_le_coe.2 ht₁⟩; rwa [hu1_end] at hm
    have hfwd_eq : ∀ z, QuantumZipper.fwdMap Wc₁ s z = QuantumZipper.fwdMap Wc₂ s z := fun z =>
      InteractingSLE.fwdMap_eq_of_eqOn hs_mem.1 fun v hv' =>
        hWc_eq v ⟨hv'.1, hv'.2.trans hs_mem.2⟩
    have hval1 := opening_chart_at_target hR hz hval₁ hlife₁ hWc₁ hW0₁ ht₁
    have hval2 := opening_chart_at_target hR hz hval₂ hlife₂ hWc₂ hW0₂ ht₂
    rw [← hu_eq] at hval2
    have hval_eq : (C₁ t₁ : ℂ) + (A₁ t₁ : ℂ) * Complex.I = (C₂ t₂ : ℂ) + (A₂ t₂ : ℂ) * Complex.I := by
      rw [← hval1, ← hval2, hfwd_eq o.z, hWc_eq s hs_mem]
    have hA_eq : A₁ t₁ = A₂ t₂ := by simpa using congrArg Complex.im hval_eq
    have hC_eq : C₁ t₁ = C₂ t₂ := by simpa using congrArg Complex.re hval_eq
    have hder1 := opening_chart_deriv_at_target hR hz hval₁ hlife₁ hWc₁ hW0₁ ht₁
    have hder2 := opening_chart_deriv_at_target hR hz hval₂ hlife₂ hWc₂ hW0₂ ht₂
    rw [← hu_eq] at hder2
    have hder_eq : ((A₁ t₁ : ℂ) * Complex.I * (2 / cis (θ₁ t₁))) * (Real.exp (t₁ : ℝ) : ℂ) * deriv o.f o.z =
        ((A₂ t₂ : ℂ) * Complex.I * (2 / cis (θ₂ t₂))) * (Real.exp (t₂ : ℝ) : ℂ) * deriv o.f o.z := by
      have hf_fun : QuantumZipper.fwdMap Wc₁ s = QuantumZipper.fwdMap Wc₂ s := funext hfwd_eq
      rw [← hder1, ← hder2, hf_fun]
    have hA_pos : 0 < A₁ t₁ := hwin₁.A_pos t₁ ⟨t₁.2, NNReal.coe_le_coe.2 ht₁⟩
    have hdf_ne : deriv o.f o.z ≠ 0 := deriv_opening_f_target_ne_zero hz_pos
    have hnorm_eq := congrArg norm hder_eq
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA_pos,
      abs_of_pos (hA_eq ▸ hA_pos), abs_of_pos (Real.exp_pos _), Complex.norm_I, norm_ofNat,
      Complex.norm_exp_ofReal_mul_I, mul_one, div_one] at hnorm_eq
    have hexp_eq : Real.exp (t₁ : ℝ) = Real.exp (t₂ : ℝ) := by
      have hfac2 : A₂ t₂ * 2 * ‖deriv o.f o.z‖ ≠ 0 := by
        have := norm_ne_zero_iff.2 hdf_ne; rw [← hA_eq]; positivity
      rw [hA_eq] at hnorm_eq
      exact mul_right_cancel₀ hfac2 (by linarith)
    have ht_eq : t₁ = t₂ := Subtype.ext (Real.exp_injective hexp_eq)
    rw [ht_eq, hA_eq] at hder_eq
    have hcis_eq : cis (θ₁ t₂) = cis (θ₂ t₂) := by
      have hnz : (A₂ t₂ : ℂ) * Complex.I * 2 * (Real.exp (t₂ : ℝ) : ℂ) * deriv o.f o.z ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (hA_eq ▸ hA_pos).ne')
          Complex.I_ne_zero) two_ne_zero) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')) hdf_ne
      have h1 : (cis (θ₁ t₂))⁻¹ * ((A₂ t₂ : ℂ) * Complex.I * 2 * (Real.exp (t₂ : ℝ) : ℂ) * deriv o.f o.z) =
          (cis (θ₂ t₂))⁻¹ * ((A₂ t₂ : ℂ) * Complex.I * 2 * (Real.exp (t₂ : ℝ) : ℂ) * deriv o.f o.z) := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hder_eq
      exact inv_injective (mul_right_cancel₀ hnz h1)
    exact ⟨ht_eq, hA_eq, hC_eq, ht_eq ▸ hcis_eq⟩
  have htime_eq : o.time r₁ = o.time r₂ := (hmatch le_rfl le_rfl (hu1_end.trans hu2_end.symm)).1
  have hpt : ∀ t : ℝ≥0, t ≤ o.time r₁ →
      u₁ t = u₂ t ∧ A₁ t = A₂ t ∧ C₁ t = C₂ t ∧ cis (θ₁ t) = cis (θ₂ t) := fun t ht => by
    have hs_mem : u₁ t ∈ Icc (0 : ℝ) (u₂ (o.time r₂ : ℝ)) := by
      rw [hu2_end, ← hu1_end]; exact hwin₁.u_mem ⟨t.2, NNReal.coe_le_coe.2 ht⟩
    have hinv := invClock_spec (o.time r₂).2 hwin₂.continuousOn_u up_zero hs_mem
    let t₂ : ℝ≥0 := (invClock u₂ (o.time r₂ : ℝ) (u₁ t)).toNNReal
    have ht₂_coe : (t₂ : ℝ) = invClock u₂ (o.time r₂ : ℝ) (u₁ t) := Real.coe_toNNReal _ hinv.1.1
    have ht₂_le : t₂ ≤ o.time r₂ := NNReal.coe_le_coe.1 (ht₂_coe.symm ▸ hinv.1.2)
    have hu_eq : u₁ t = u₂ t₂ := by rw [ht₂_coe, hinv.2]
    obtain ⟨heqt, hA, hC, hcis⟩ := hmatch ht ht₂_le hu_eq
    subst heqt; exact ⟨hu_eq, hA, hC, hcis⟩
  have hθ_eq : EqOn θ₁ θ₂ (Icc (0 : ℝ) (o.time r₁ : ℝ)) := by
    refine eqOn_of_cis_eqOn (o.time r₁).2 hwin₁.continuousOn_θ (htime_eq ▸ hwin₂.continuousOn_θ) ?_ ?_
    · dsimp only [θ₁, θ₂]
      rw [θp_zero (hWc₁.comp continuous_real_toNNReal) (openingEps_pos hz_pos) (openingEps_lt_pi hz_pos),
        θp_zero (hWc₂.comp continuous_real_toNNReal) (openingEps_pos hz_pos) (openingEps_lt_pi hz_pos)]
    · intro x hx
      have hxn : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx.1
      simpa [hxn] using (hpt x.toNNReal (Real.toNNReal_le_iff_le_coe.2 hx.2)).2.2.2
  -- Strict anti-monotonicity of `Real.cot` on `(0, π)` ⇒ `r₁.W = r₂.W` on `[0, o.time r₁]`
  have hW_eq : ∀ t ≤ o.time r₁, r₁.W t = r₂.W t := fun t ht => by
    obtain ⟨hu, hA, hC, -⟩ := hpt t ht
    have hθt : θ₁ t = θ₂ t := hθ_eq ⟨t.2, NNReal.coe_le_coe.2 ht⟩
    have hε : 0 < ε := openingEps_pos hz_pos
    have hY1t := hY₁ t ⟨t.2, NNReal.coe_le_coe.2 ht⟩
    have hY2t := hY₂ t ⟨t.2, NNReal.coe_le_coe.2 (htime_eq ▸ ht)⟩
    have hphase₁ : o.a.w + o.pivot - w₁ 0 - o.pivot = 2 * π * ((0 : ℤ) : ℝ) := by simp [w₁, hW0₁]
    have hphase₂ : o.a.w + o.pivot - w₂ 0 - o.pivot = 2 * π * ((0 : ℤ) : ℝ) := by simp [w₂, hW0₂]
    have hzc₁ : zc θ₁ r₁.W t = Real.cot (Yp ε o.pivot w₁ t / 2) := by
      rw [zc_eq_of_inside (fun _ _ => rfl) hphase₁ t.2 ⟨by linarith [hY1t.1], by linarith [hY1t.2]⟩,
        Zp, GapPath.gDrift_of_mem ⟨by linarith [hY1t.1], by linarith [hY1t.2]⟩]
    have hzc₂ : zc θ₂ r₂.W t = Real.cot (Yp ε o.pivot w₂ t / 2) := by
      rw [zc_eq_of_inside (fun _ _ => rfl) hphase₂ t.2 ⟨by linarith [hY2t.1], by linarith [hY2t.2]⟩,
        Zp, GapPath.gDrift_of_mem ⟨by linarith [hY2t.1], by linarith [hY2t.2]⟩]
    have hWc1 : Wc₁ (u₁ t) = A₁ t * Real.cot (Yp ε o.pivot w₁ t / 2) + C₁ t := by
      have h1 := hwin₁.chordDriver_clock ⟨t.2, NNReal.coe_le_coe.2 ht⟩
      change Wc₁ (u₁ t) = A₁ t * zc θ₁ r₁.W t + C₁ t at h1; rw [h1, hzc₁]
    have hWc2 : Wc₂ (u₂ t) = A₂ t * Real.cot (Yp ε o.pivot w₂ t / 2) + C₂ t := by
      have h2 := hwin₂.chordDriver_clock ⟨t.2, NNReal.coe_le_coe.2 (htime_eq ▸ ht)⟩
      change Wc₂ (u₂ t) = A₂ t * zc θ₂ r₂.W t + C₂ t at h2; rw [h2, hzc₂]
    have hs_mem : u₁ t ∈ Icc (0 : ℝ) (stopCap o r₁ : ℝ) := by
      rw [← hu1_end]; exact hwin₁.u_mem ⟨t.2, NNReal.coe_le_coe.2 ht⟩
    have hcot_eq : Real.cot (Yp ε o.pivot w₁ t / 2) = Real.cot (Yp ε o.pivot w₂ t / 2) := by
      have heq := hWc_eq (u₁ t) hs_mem
      rw [hWc1, hu, hWc2, hA, hC] at heq
      exact mul_left_cancel₀ (hA ▸ hwin₁.A_pos t ⟨t.2, NNReal.coe_le_coe.2 ht⟩).ne' (by linarith)
    have hcot_anti : StrictAntiOn Real.cot (Ioo 0 π) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 π) ?_ ?_
      · exact continuousOn_of_forall_continuousAt fun x hx => by
          have hs := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
          have h := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs).continuousAt
          have heq : Real.cot = fun y => Real.cos y / Real.sin y := funext Real.cot_eq_cos_div_sin
          exact heq ▸ h
      · intro x hx
        rw [interior_Ioo] at hx
        have hs := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
        have hd := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs
        have heq : Real.cot = fun y => Real.cos y / Real.sin y := funext Real.cot_eq_cos_div_sin
        rw [heq, hd.deriv]
        have h1 := Real.sin_sq_add_cos_sq x
        have hpos : 0 < Real.sin x ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
        have hnum : -Real.sin x * Real.sin x - Real.cos x * Real.cos x = -1 := by nlinarith
        rw [hnum]; exact div_neg_of_neg_of_pos (by norm_num) hpos
    have hY_eq : Yp ε o.pivot w₁ t = Yp ε o.pivot w₂ t := by
      have hmem₁ : Yp ε o.pivot w₁ t / 2 ∈ Ioo (0 : ℝ) π := ⟨by linarith [hY1t.1], by linarith [hY1t.2]⟩
      have hmem₂ : Yp ε o.pivot w₂ t / 2 ∈ Ioo (0 : ℝ) π := ⟨by linarith [hY2t.1], by linarith [hY2t.2]⟩
      linarith [hcot_anti.injOn hmem₁ hmem₂ hcot_eq]
    have hd1 := θp_sub_w_eq_Yp (θ0 := o.a.w + o.pivot) (ε := ε) (y0 := o.pivot) (w := w₁) hphase₁ t.2
    have hd2 := θp_sub_w_eq_Yp (θ0 := o.a.w + o.pivot) (ε := ε) (y0 := o.pivot) (w := w₂) hphase₂ t.2
    simp only [w₁, w₂, Real.toNNReal_coe] at hd1 hd2
    linarith
  have hV_eq := radial_force_eq_of_driver_eq hsol₁ hsol₂
    (by simp [hlife₁]) (by simp [hlife₂]) hW_eq
  exact ⟨htime_eq, fun t ht => ⟨hW_eq t ht, hV_eq t ht⟩⟩

/-! ### Stopping a `RadialCode` preserves `timeM` and `cutM` -/

theorem tipM_eq_of_W_eqOn {W₁ W₂ : Angle} {t : ℝ≥0}
    (h1 : Continuous W₁) (h2 : Continuous W₂) (h : ∀ s ≤ t, W₁ s = W₂ s) :
    N20_1T.tipM t W₁ = N20_1T.tipM t W₂ := by
  exact IGBlueprint.Lib.N35_2.tipM_prefix (r := ⟨W₁, fun _ _ => 0, ⊤⟩) (s := ⟨W₂, fun _ _ => 0, ⊤⟩) h1 h2 h

theorem timeM_cutM_stopRadialCode {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {c : RadialCode} (hval : (decodeRadial c).valid) (hlife : (decodeRadial c).life = ⊤)
    (hW0 : (decodeRadial c).W 0 = o.a.w) :
    let r := decodeRadial c
    let T := timeM o r
    let r' := decodeRadial (stopRadialCode T c)
    timeM o r' = T ∧ cutM o r' = o.cut r := by
  intro r T r'
  have hWc : Continuous r.W := (decodeRadial_continuous c).1
  have hWc' : Continuous r'.W := (decodeRadial_continuous _).1
  have hT_eq : T = o.time r := timeM_eq hR hz hval hlife hWc hW0
  have hW_agree : ∀ s ≤ T, r'.W s = r.W s := fun s hs => by
    have hp := past_of_stopRadialCode c T
    have hW := congrFun (congrArg Prod.fst hp) s
    simpa [r', r, Radial.past, min_eq_right hs] using hW
  have htip_agree : ∀ s ≤ T, N20_1T.tipM s r'.W = r.tip s := fun s hs => by
    rw [tipM_eq_of_W_eqOn hWc' hWc (fun u hu => hW_agree u (hu.trans hs))]
    exact N20_1T.tipM_eq hWc (hval.2 s (by simp [hlife]))
  obtain ⟨hT_norm, hT_lt⟩ := opening_exit_norm hR hz hval hlife hWc hW0
  obtain ⟨hT_le_log2, -⟩ := opening_time_le_log_two hR hz hval hlife hWc
  have hT_cap : T ≤ (Real.log 2 + 1).toNNReal := by
    rw [hT_eq]
    exact hT_le_log2.trans (Real.toNNReal_mono (by linarith))
  -- Show `timeM o r' = T`: every `a < T` fails the defining set (since `‖o.inv (tipM q r'.W)‖ < o.R` on `[0, a]`),
  -- while `T` belongs to the defining set (by left-continuity of `‖o.inv (r.tip ·)‖` at `T`)!
  have htime_eq : timeM o r' = T := by
    have htip_cont : Continuous r.tip := by
      refine continuousOn_univ.1 ?_
      have hset : {u : ℝ≥0 | (u : ℝ≥0∞) < r.life} = univ := by ext u; simp [hlife]
      rw [← hset]; exact hval.1
    have hnorm_cont : ContinuousOn (fun u : ℝ≥0 => ‖o.inv (r.tip u)‖) (Icc 0 T) := by
      unfold Opening.inv
      exact (((htip_cont.continuousOn.mul continuousOn_const).sub continuousOn_const).div
        (htip_cont.continuousOn.sub continuousOn_const) fun u hu =>
          sub_ne_zero.2 (tip_ne_poleImage_le_time hR hz hval hlife hWc hW0 (hT_eq ▸ hu.2))).norm
    refine le_antisymm ?_ ?_
    · refine csInf_le (OrderBot.bddBelow _) (mem_insert_of_mem _ fun n => ?_)
      have hT_pos : 0 < T := by
        rw [hT_eq]
        by_contra h0
        have h0' : o.time r = 0 := le_antisymm (not_lt.1 h0) bot_le
        have := hT_norm; rw [h0'] at this
        have htip0 : r.tip 0 = cis o.a.w := by
          have hW := (hWc.comp continuous_real_toNNReal).continuousOn (s := Icc 0 ((0 : ℝ≥0) : ℝ))
          have hgen := hval.2 0 (by simp [hlife])
          have hinv0_D : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
            have hsol : DiskSol r.W 0 z (fun _ => z) :=
              ⟨rfl, fun _ _ => hzD, fun u hu => by
                have hu0 : u = 0 := le_antisymm hu.2 hu.1; subst hu0; simp only [NNReal.coe_zero, Icc_self]
                rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
            have hg0 : r.g 0 z = z := (Classical.epsilon_spec (show z ∈ r.dom 0 from ⟨fun _ => z, hsol⟩)).1
            have h1 := (RadGen.invOn_radial hW).2 ⟨fun _ => z, hsol⟩
            change radialInv r.W 0 z = z; change radialMap r.W 0 z = z at hg0; rwa [hg0] at h1
          have hcis_cl : cis (r.W 0) ∈ closure D := by
            rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right]
            exact (Complex.norm_exp_ofReal_mul_I _).le
          have hne : (𝓝[D] (cis (r.W 0))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcis_cl
          have heq := tendsto_nhds_unique ((hgen.1 _ hcis_cl).tendsto.mono_left (nhdsWithin_mono _ subset_closure))
            ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0_D z hzD).symm))
          simpa [Radial.tip, hW0] using heq
        have hinv_cis : o.inv (cis o.a.w) = 0 := by
          have h := inv_cis_eq_cot o (by linarith) ⟨le_rfl, by unfold fullTurn; positivity⟩
            (opening_pivot_spec o (by linarith)).1.1.ne
          rw [add_zero, sub_zero, location_zero_val o (by linarith)] at h; simpa using h
        rw [htip0, hinv_cis, norm_zero] at this; linarith
      have hlim : Tendsto (fun u : ℝ≥0 => ‖o.inv (r.tip u)‖) (𝓝[Icc 0 T] T) (𝓝 o.R) := by
        simpa [hT_eq, hT_norm] using hnorm_cont T ⟨bot_le, le_rfl⟩
      obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (0 : ℝ) ((T : ℝ) - δ) < (T : ℝ) from
        max_lt (NNReal.coe_pos.2 hT_pos) (by linarith))
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left _ _).trans hq1.le
      have hq_nn : ((q : ℝ).toNNReal : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (by exact_mod_cast hq0)
      have hq_le : (q : ℝ).toNNReal ≤ T := NNReal.coe_le_coe.1 (hq_nn.symm ▸ hq2.le)
      refine ⟨q, hq0, hq2.le, ?_⟩
      rw [htip_agree _ hq_le]
      have hd := hclose ⟨bot_le, hq_le⟩ (by
        rw [NNReal.dist_eq, hq_nn, abs_of_neg (by linarith)]; linarith [le_max_right (0 : ℝ) ((T : ℝ) - δ)])
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.1 hd).1]
    · refine le_csInf ⟨_, mem_insert _ _⟩ fun a ha => ?_
      rcases mem_insert_iff.1 ha with rfl | haS
      · exact hT_cap
      · by_contra hlt; push_neg at hlt
        have hcomp : IsCompact (Icc (0 : ℝ≥0) a) := isCompact_Icc
        obtain ⟨u₀, hu₀, hmax⟩ := hcomp.exists_isMaxOn ⟨0, left_mem_Icc.2 bot_le⟩
          (hnorm_cont.mono (Icc_subset_Icc_right hlt.le))
        have hlt_R : ‖o.inv (r.tip u₀)‖ < o.R := hT_lt u₀ (hT_eq ▸ hu₀.2.trans_lt hlt)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt_R)
        obtain ⟨q, hq0, hqa, hqn⟩ := haS n
        have hq_le : (q : ℝ).toNNReal ≤ a := Real.toNNReal_le_iff_le_coe.2 hqa
        rw [htip_agree _ (hq_le.trans hlt.le)] at hqn
        have hle_max : ‖o.inv (r.tip (q : ℝ).toNNReal)‖ ≤ ‖o.inv (r.tip u₀)‖ :=
          hmax ⟨bot_le, hq_le⟩
        linarith
  refine ⟨htime_eq, ?_⟩
  -- Since `timeM o r' = timeM o r` and `tipM s r'.W = tipM s r.W` for all `s ≤ T`, `cutPtM o u r' = cutPtM o u r` for all `u`, hence `cutM o r' = cutM o r = o.cut r`!
  have hpt_eq : ∀ u : unitInterval, cutPtM o u r' = cutPtM o u r := fun u => by
    unfold cutPtM
    rw [htime_eq]
    congr 1; funext n; congr 2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl_le : (Nat.floor ((2 : ℝ) ^ n * (T : ℝ)) : ℝ) / (2 : ℝ) ^ n ≤ (T : ℝ) := by
      rw [div_le_iff₀ hpos, mul_comm]; exact Nat.floor_le (mul_nonneg hpos.le T.2)
    have hle : (((Nat.floor ((2 : ℝ) ^ n * (T : ℝ)) : ℝ) / (2 : ℝ) ^ n) * (u : ℝ)).toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.2 ((mul_le_of_le_one_right (by positivity) u.2.2).trans hfl_le)
    exact tipM_eq_of_W_eqOn hWc' hWc (fun s hs => hW_agree s (hs.trans hle))
  have hreg_iff : (r' ∈ CutRegSet o) ↔ (r ∈ CutRegSet o) := by
    simp [CutRegSet, hpt_eq]
  have hext_eq : cutExtPt o r' = cutExtPt o r := by
    funext u; simp [cutExtPt, hpt_eq]
  have hraw_eq : rawCut o r' = rawCut o r := by
    unfold rawCut; simp only [hreg_iff, hext_eq]
  rw [cutM, hraw_eq, ← cutM, ← cutM_eq hR hz hval hlife hWc hW0]

/-! ### Lusin–Souslin universal one-step Borel decoder `(stepTime, stepPast)` -/

/-- **Universal one-step Borel decoder**:
Given `h24_1 : DiskGraphPremise q b C`, for any valid opening `o`, there exists ONE measurable
pair `(stepTime, stepPast) : DiskField → ℝ≥0 × Radial` (independent of `J`) such that for EVERY
`J : Measure DiskPair` satisfying `DiskSurvival q b C o.a J`, `J`-almost surely:
- `stepTime x.2 = o.time x.1`, and
- `∀ t ≤ o.time x.1, (stepPast x.2).W t = x.1.W t ∧ ∀ i, (stepPast x.2).V i t = x.1.V i t`. -/
theorem exists_universal_step_decoder {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    (h24_1 : DiskGraphPremise q b C) :
    ∃ (stepTime : DiskField → ℝ≥0) (stepPast : DiskField → Radial),
      Measurable stepTime ∧ Measurable stepPast ∧
      (∀ h, Continuous (stepPast h).W ∧ ∀ i, Continuous ((stepPast h).V i)) ∧
      ∀ (J : Measure DiskPair), DiskSurvival q b C o.a J →
        ∀ᵐ x ∂J, stepTime x.2 = o.time x.1 ∧
          ∀ t ≤ o.time x.1, (stepPast x.2).W t = x.1.W t ∧ ∀ i, (stepPast x.2).V i t = x.1.V i t := by
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  obtain ⟨G_ref, hGm, hGref⟩ := exists_universal_cut_graph hq hv h24_1
  let ν : Measure Radial := radial q (b / Real.sqrt q) o.a
  haveI : IsProbabilityMeasure ν := by
    obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 o.a hv.1.1).2.1.exists
    haveI : IsProbabilityMeasure e.P := hSDE.1
    rw [← hlaw]; infer_instance
  let νc : Measure RadialCode := ν.map encodeRadial
  haveI : IsProbabilityMeasure νc := inferInstance
  let Gc : Set RadialCode := {c |
    let r := decodeRadial c
    r.valid ∧ r.life = ⊤ ∧ r.W 0 = o.a.w ∧
      ∃ B, r.solves q (b / Real.sqrt q) o.a B}
  have hGc_full : ∀ᵐ c ∂νc, c ∈ Gc := by
    have hval1 := ((n21_1 q b C hq).1 o.a hv.1.1).2.2.2.2
    have hlife1 := ae_life_eq_top_of_legal (μ := b / Real.sqrt q) hq hv.1
    have hnot_killed : ¬ o.a.killed := by
      intro hk
      have h0 : ∀ᵐ r ∂ν, r.life = 0 := hval1.mono fun r hr => hr.2.2 hk
      have hboth := h0.and hlife1
      obtain ⟨r, hr0, hrt⟩ := hboth.exists
      exact zero_ne_top (hr0.symm.trans hrt)
    obtain ⟨P, hP, F', Xc, hXc, hXc_c, hLc⟩ :=
      exists_radialCode_experiment (μ := b / Real.sqrt q) hq hv.1.1 hnot_killed
    letI : IsProbabilityMeasure P := hP
    have hmap_eq : νc = P.map (encodeRadial ∘ Xc) := by
      dsimp only [νc, ν]
      rw [← hLc, Measure.map_map measurable_encodeRadial hXc.2.1]
    rw [hmap_eq]
    have hval_P : ∀ᵐ ω ∂P, (Xc ω).valid :=
      ae_of_ae_map hXc.2.1.aemeasurable (hLc.symm ▸ hval1.mono fun _ h => h.1)
    have hlife_P : ∀ᵐ ω ∂P, (Xc ω).life = ⊤ :=
      ae_of_ae_map hXc.2.1.aemeasurable (hLc.symm ▸ hlife1)
    refine N4_6.ae_map_of_injOn (measurable_encodeRadial.comp hXc.2.1) measurable_id
      MeasurableSet.univ Function.injective_id.injOn (ae_of_all _ fun _ => mem_univ _) ?_
    filter_upwards [hval_P, hlife_P, hXc.2.2.2.2, hXc.2.2.1.1.eval_zero_ae_eq_zero] with ω hvP hlP hsolP hb0
    have hdec : decodeRadial (encodeRadial (Xc ω)) = Xc ω := decodeRadial_encode (hXc_c ω)
    exact ⟨hdec.symm ▸ hvP, hdec.symm ▸ hlP, hdec.symm ▸ (radial_initial_state hsolP hb0).1,
      codeNoise · ω, hdec.symm ▸ hsolP⟩
  obtain ⟨N, hNsup, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hGc_full)
  let Bc : Set RadialCode := Nᶜ
  have hBcm : MeasurableSet Bc := hNm.compl
  have hBc_sub : Bc ⊆ Gc := fun c hc => by by_contra h; exact hc (hNsup h)
  let p : RadialCode → ℝ≥0 × RadialCode := fun c =>
    (timeM o (decodeRadial c), stopRadialCode (timeM o (decodeRadial c)) c)
  have hpm : Measurable p :=
    ((measurable_timeM o).comp measurable_decodeRadial).prodMk
      (measurable_stopRadialCode_eval.comp
        (measurable_id.prodMk ((measurable_timeM o).comp measurable_decodeRadial)))
  let μp : Measure (ℝ≥0 × RadialCode) := νc.map p
  haveI : IsProbabilityMeasure μp := inferInstance
  have hS_nm : NullMeasurableSet (p '' Bc) μp :=
    InteractingSLE.nullMeasurableSet_image_of_measurable hpm hBcm μp
  obtain ⟨B₀, hB₀_sub, hB₀m, hB₀_ae⟩ := hS_nm.exists_measurable_subset_ae_eq
  -- `cutOfPair : ℝ≥0 × RadialCode → Curve := fun q => cutM o (decodeRadial q.2)` is measurable AND injective on `B₀`!
  let cutOfPair : ℝ≥0 × RadialCode → Curve := fun q => cutM o (decodeRadial q.2)
  have hcutOfPair_m : Measurable cutOfPair :=
    (measurable_cutM o).comp (measurable_decodeRadial.comp measurable_snd)
  have hinj : InjOn cutOfPair B₀ := by
    intro y₁ hy₁ y₂ hy₂ hceq
    obtain ⟨c₁, hc₁, rfl⟩ := hB₀_sub hy₁
    obtain ⟨c₂, hc₂, rfl⟩ := hB₀_sub hy₂
    obtain ⟨hval₁, hlife₁, hW0₁, B₁, hsol₁⟩ := hBc_sub hc₁
    obtain ⟨hval₂, hlife₂, hW0₂, B₂, hsol₂⟩ := hBc_sub hc₂
    have hcut₁ := (timeM_cutM_stopRadialCode hR hz hval₁ hlife₁ hW0₁).2
    have hcut₂ := (timeM_cutM_stopRadialCode hR hz hval₂ hlife₂ hW0₂).2
    obtain ⟨htime, hWV⟩ := opening_radial_eq_of_cut_eq hv hval₁ hlife₁ hsol₁ hW0₁
      hval₂ hlife₂ hsol₂ hW0₂ (hcut₁.symm.trans (hceq.trans hcut₂))
    have ht1 : timeM o (decodeRadial c₁) = o.time (decodeRadial c₁) :=
      timeM_eq hR hz hval₁ hlife₁ hsol₁.1.1 hW0₁
    have ht2 : timeM o (decodeRadial c₂) = o.time (decodeRadial c₂) :=
      timeM_eq hR hz hval₂ hlife₂ hsol₂.1.1 hW0₂
    refine Prod.ext (ht1.trans (htime.trans ht2.symm)) ?_
    rw [ht1, ht2, htime]
    -- `stopRadialCode T c` depends ONLY on `(decodeRadial c).W`, `(decodeRadial c).V` on `[0, T]` and `c.2.2 = ⊤`!
    have hl1 : c₁.2.2 = ⊤ := hlife₁
    have hl2 : c₂.2.2 = ⊤ := hlife₂
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · unfold stopAngleCode
      congr 1; funext s
      exact (hWV (min (o.time (decodeRadial c₂)) s) (htime ▸ min_le_left _ _)).1
    · funext i; unfold stopAngleCode
      congr 1; funext s
      exact (hWV (min (o.time (decodeRadial c₂)) s) (htime ▸ min_le_left _ _)).2 i
    · simp [stopRadialCode, hl1, hl2]
  obtain ⟨L, hLm, hL⟩ := InteractingSLE.Exist.exists_measurable_leftInverse_of_injOn
    hcutOfPair_m hB₀m hinj
  have hB₀_full : ∀ᵐ c ∂νc, p c ∈ B₀ := by
    have hSc : μp (p '' Bc)ᶜ = 0 := by
      rw [Measure.map_apply₀ hpm.aemeasurable hS_nm.compl]
      exact measure_mono_null (fun c hc => by by_contra h; exact hc ⟨c, h, rfl⟩) hN0
    have hB₀c : μp B₀ᶜ = 0 := by rw [measure_congr hB₀_ae.compl]; exact hSc
    refine (ae_map_iff hpm.aemeasurable hB₀m).1 ?_
    show B₀ ∈ ae μp
    rw [← compl_compl B₀, compl_mem_ae_iff]; exact hB₀c
  have hm_local : Measurable (o.localField q b C) := by
    obtain ⟨hd, hi, hm⟩ := opening_chart o hR hz
    have hc : ContinuousOn (fun z => o.correction q b z - o.calibration q b C) (points (hCap (2 * o.R))) :=
      ((continuousOn_correction o hR hz q b).mono fun w hw =>
        mem_ball_zero_iff.2 (by linarith [(mem_of_points_hCap hw).2])).sub continuousOn_const
    obtain ⟨P, -, hPe, -, -⟩ := N4_6FieldCompose.pullAdd_rule (U := dWin) hd hi
      (hm.mono_right (interior_mono diff_subset)) hc
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    have he : (fun h : DiskField => o.localField q b C h φ) =
        fun h => h (P φ) + ∫ z, (o.correction q b z - o.calibration q b C) * φ z :=
      funext fun h => hPe h φ
    rw [he]
    exact (N25_2.measurable_eval (P φ)).add measurable_const
  let decMap : DiskField → ℝ≥0 × RadialCode := fun h => L (G_ref (o.localField q b C h))
  have hdec_m : Measurable decMap := hLm.comp (hGm.comp hm_local)
  refine ⟨fun h => (decMap h).1, fun h => decodeRadial (decMap h).2,
    measurable_fst.comp hdec_m, measurable_decodeRadial.comp (measurable_snd.comp hdec_m),
    fun h => decodeRadial_continuous (decMap h).2,
    fun J hJ => ?_⟩
  have hG_J := hGref J hJ
  have hcont_J : ∀ᵐ x ∂J, x.1 ∈ IGBlueprint.Lib.RadTransfer.Cont := by
    have hcont1 : ∀ᵐ r ∂ν, r ∈ IGBlueprint.Lib.RadTransfer.Cont := by
      obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 o.a hv.1.1).2.1.exists
      rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
      filter_upwards [hSDE.2.2.2.2] with ω hω; exact ⟨hω.1.1, hω.1.2.1⟩
    exact ae_of_ae_map measurable_fst.aemeasurable (hJ.2.1.1.symm ▸ hcont1)
  have hB₀_J : ∀ᵐ x ∂J, encodeRadial x.1 ∈ Bc ∧ p (encodeRadial x.1) ∈ B₀ := by
    have h1 : ∀ᵐ c ∂νc, c ∈ Bc ∧ p c ∈ B₀ :=
      (ae_iff.2 (by simpa [Bc] using hN0)).and hB₀_full
    have h2 : ∀ᵐ r ∂ν, encodeRadial r ∈ Bc ∧ p (encodeRadial r) ∈ B₀ :=
      (ae_map_iff measurable_encodeRadial.aemeasurable (hBcm.inter (hpm hB₀m))).1 h1
    exact ae_of_ae_map measurable_fst.aemeasurable (hJ.2.1.1.symm ▸ h2)
  filter_upwards [hG_J, hcont_J, hB₀_J] with x hGx hcont ⟨hxBc, hxpB₀⟩
  obtain ⟨hval, hlife, hW0, B, hsol⟩ := hBc_sub hxBc
  have hdec_eq : decodeRadial (encodeRadial x.1) = x.1 := decodeRadial_encode hcont
  have hcut_eq : cutOfPair (p (encodeRadial x.1)) = o.cut x.1 := by
    rw [← hdec_eq]
    exact (timeM_cutM_stopRadialCode hR hz hval hlife hW0).2
  have hLp : decMap x.2 = p (encodeRadial x.1) := by
    dsimp only [decMap]; rw [hGx, ← hcut_eq]; exact hL _ hxpB₀
  rw [hLp]
  have htm : timeM o (decodeRadial (encodeRadial x.1)) = o.time x.1 := by
    rw [timeM_eq hR hz hval hlife hsol.1.1 hW0, hdec_eq]
  refine ⟨htm, fun t ht => ?_⟩
  have hp := past_of_stopRadialCode (encodeRadial x.1) (timeM o (decodeRadial (encodeRadial x.1)))
  have hW_eq := congrFun (congrArg Prod.fst hp) t
  have hV_eq := fun i => congrFun (congrFun (congrArg (Prod.fst ∘ Prod.snd) hp) i) t
  simp only [Radial.past, htm, min_eq_right ht, hdec_eq] at hW_eq hV_eq
  exact ⟨hW_eq, hV_eq⟩

end IGBlueprint.Lib.N24_2
