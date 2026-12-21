import IGBlueprint.Lib.N24_1OpeningGeom
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Node 24.1: Measurable versions of `o.time` and `o.cut` on `Radial`

Using `N20_1T.tipM` (the Borel tip readout at rational times), we build:
- `timeM o : Radial → ℝ≥0`, measurable and equal to `o.time r` whenever `r.valid`, `r.life = ⊤`,
  `Continuous r.W`, and `r.W 0 = o.a.w`;
- `cutM o : Radial → Curve`, measurable and equal to `o.cut r` on the same full-measure set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N20_1T

attribute [local instance] sphMetric sph_secondCountable

private theorem sph_borel_inst : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] sph_borel_inst

/-- Measurable version of `o.time r`, clamped at `log 2 + 1` so the infimum set is always nonempty. -/
def timeM (o : Opening) (r : Radial) : ℝ≥0 :=
  sInf (insert (Real.log 2 + 1).toNNReal
    {a : ℝ≥0 | ∀ n : ℕ, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ (a : ℝ) ∧
      o.R - 1 / ((n : ℝ) + 1) < ‖o.inv (tipM (q : ℝ).toNNReal r.W)‖})

theorem measurable_inv_tipM (o : Opening) (t : ℝ≥0) :
    Measurable fun r : Radial => ‖o.inv (tipM t r.W)‖ := by
  have hm_tip : Measurable fun r : Radial => tipM t r.W := (measurable_tipM t).comp measurable_W
  have hm_inv : Measurable o.inv := by
    unfold Opening.inv
    exact ((measurable_id.mul measurable_const).sub measurable_const).div
      (measurable_id.sub measurable_const)
  exact (hm_inv.comp hm_tip).norm

theorem measurable_timeM (o : Opening) : Measurable (timeM o) := by
  refine measurable_of_Iio fun a => ?_
  let cap : ℝ≥0 := (Real.log 2 + 1).toNNReal
  let S : Radial → Set ℝ≥0 := fun r =>
    {x : ℝ≥0 | ∀ n : ℕ, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ (x : ℝ) ∧
      o.R - 1 / ((n : ℝ) + 1) < ‖o.inv (tipM (q : ℝ).toNNReal r.W)‖}
  have heq : timeM o ⁻¹' Iio a =
      ({r : Radial | cap < a} ∪
        ⋃ (b : ℚ) (_ : 0 ≤ b ∧ (b : ℝ) < (a : ℝ)),
          ⋂ n : ℕ, ⋃ (q : ℚ) (_ : 0 ≤ q ∧ (q : ℝ) ≤ (b : ℝ)),
            {r : Radial | o.R - 1 / ((n : ℝ) + 1) < ‖o.inv (tipM (q : ℝ).toNNReal r.W)‖}) := by
    ext r
    simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq, mem_iUnion, mem_iInter, exists_prop]
    have hne : (insert cap (S r)).Nonempty := ⟨cap, mem_insert _ _⟩
    rw [timeM, csInf_lt_iff (OrderBot.bddBelow _) hne]
    constructor
    · rintro ⟨x, hx, hxa⟩
      rcases mem_insert_iff.1 hx with rfl | hxS
      · exact Or.inl hxa
      · right
        obtain ⟨b, hxb, hba⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hxa)
        have hb0 : (0 : ℚ) ≤ b := by exact_mod_cast (x.2.trans hxb.le)
        refine ⟨b, ⟨hb0, hba⟩, fun n => ?_⟩
        obtain ⟨q, hq0, hqx, hqn⟩ := hxS n
        exact ⟨q, ⟨hq0, hqx.trans hxb.le⟩, hqn⟩
    · rintro (hcap | ⟨b, ⟨hb0, hba⟩, hb⟩)
      · exact ⟨cap, mem_insert _ _, hcap⟩
      · have hb_nn : ((b : ℝ).toNNReal : ℝ) = (b : ℝ) := Real.coe_toNNReal _ (by exact_mod_cast hb0)
        refine ⟨(b : ℝ).toNNReal, mem_insert_of_mem _ fun n => ?_,
          NNReal.coe_lt_coe.1 (by rwa [hb_nn])⟩
        obtain ⟨q, ⟨hq0, hqb⟩, hqn⟩ := hb n
        exact ⟨q, hq0, by rwa [hb_nn], hqn⟩
  rw [heq]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_)
  exact measurableSet_lt measurable_const (measurable_inv_tipM o _)

theorem timeM_eq {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWcont : Continuous r.W)
    (hW0 : r.W 0 = o.a.w) :
    timeM o r = o.time r := by
  have hz_pos : 0 < o.z.im := by linarith
  obtain ⟨hT_le, -⟩ := opening_time_le_log_two hR hz hval hlife hWcont
  obtain ⟨hT_norm, hT_lt⟩ := opening_exit_norm hR hz hval hlife hWcont hW0
  have htip_eq (t : ℝ≥0) : tipM t r.W = r.tip t :=
    tipM_eq hWcont (hval.2 t (by simp [hlife]))
  have htip_cont : Continuous r.tip := by
    refine continuousOn_univ.1 ?_
    have hset : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by ext t; simp [hlife]
    rw [← hset]
    exact hval.1
  -- Show `r.tip t ≠ o.poleImage` for `t ≤ o.time r` (so `t ↦ ‖o.inv (r.tip t)‖` is continuous on `[0, o.time r]`).
  have hT_pos : 0 < o.time r := by
    by_contra h0
    have h0' : o.time r = 0 := le_antisymm (not_lt.1 h0) (bot_le)
    have hW := (hWcont.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (0 : ℝ))
    have hgen := hval.2 0 (by simp [hlife])
    have hinv0 : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
      have hsol : DiskSol r.W 0 z (fun _ => z) := by
        refine ⟨rfl, fun _ _ => hzD, fun u hu => ?_⟩
        have hu0 : u = 0 := le_antisymm hu.2 hu.1
        subst hu0
        simp only [NNReal.coe_zero, Icc_self]
        rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
        exact tendsto_bot
      have hdom : z ∈ r.dom 0 := ⟨fun _ => z, hsol⟩
      have hg0 : r.g 0 z = z := (Classical.epsilon_spec hdom).1
      calc r.inv 0 z = r.inv 0 (r.g 0 z) := by rw [hg0]
        _ = z := (RadGen.invOn_radial hW).2 hdom
    have htip0 : r.tip 0 = cis o.a.w := by
      have hlim : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (cis (r.W 0))) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0 z hzD).symm)
      have hcl : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (r.inv 0 (cis (r.W 0)))) :=
        (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right,
          cis, Complex.norm_exp_ofReal_mul_I])).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
      have hne : (𝓝[D] (cis (r.W 0))).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero,
          mem_closedBall, dist_zero_right, cis, Complex.norm_exp_ofReal_mul_I]
      simpa only [Radial.tip, Radial.inv, radialTip, hW0] using tendsto_nhds_unique hcl hlim
    have hf0 : o.f 0 = cis o.a.w := by
      have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
      unfold Opening.f Opening.poleImage
      field_simp [hz0, star_ne_zero.2 hz0]; ring
    have hinv_tip0 : o.inv (r.tip 0) = 0 := by
      rw [htip0, ← hf0]; simpa using (N29_1.opening_inv_f_real o hz_pos 0).2
    rw [h0', hinv_tip0, norm_zero] at hT_norm
    linarith
  have hT_ne_pole : r.tip (o.time r) ≠ o.poleImage := by
    intro h
    have h0 : o.inv (r.tip (o.time r)) = 0 := by rw [h]; unfold Opening.inv; simp
    rw [h0, norm_zero] at hT_norm
    linarith
  have hcont_at : ContinuousAt (fun t : ℝ≥0 => ‖o.inv (r.tip t)‖) (o.time r) := by
    have hinv_cont : ContinuousAt o.inv (r.tip (o.time r)) := by
      unfold Opening.inv
      exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hT_ne_pole)
    exact (hinv_cont.comp htip_cont.continuousAt).norm
  -- 1. `o.time r ∈ S r`, hence `timeM o r ≤ o.time r`.
  have hmem_T : o.time r ∈ {a : ℝ≥0 | ∀ n : ℕ, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ (a : ℝ) ∧
      o.R - 1 / ((n : ℝ) + 1) < ‖o.inv (tipM (q : ℝ).toNNReal r.W)‖} := by
    intro n
    have hlt_R : o.R - 1 / ((n : ℝ) + 1) < ‖o.inv (r.tip (o.time r))‖ := by
      rw [hT_norm]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hev : ∀ᶠ t in 𝓝 (o.time r), o.R - 1 / ((n : ℝ) + 1) < ‖o.inv (r.tip t)‖ :=
      hcont_at.eventually (isOpen_Ioi.mem_nhds hlt_R)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (show (0 : ℝ) < (o.time r : ℝ) from hT_pos)
      (sub_lt_self (o.time r : ℝ) hδ))
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast ((le_max_left _ _).trans hq1.le)
    refine ⟨q, hq0, hq2.le, ?_⟩
    rw [htip_eq]
    apply hball
    rw [NNReal.dist_eq, Real.coe_toNNReal _ (by exact_mod_cast hq0), abs_lt]
    exact ⟨by linarith [(le_max_right _ _).trans_lt hq1], by linarith⟩
  have hle : timeM o r ≤ o.time r := csInf_le (OrderBot.bddBelow _) (mem_insert_of_mem _ hmem_T)
  -- 2. Reverse inequality: no `a < o.time r` is in `insert cap (S r)`.
  have hge : o.time r ≤ timeM o r := by
    apply le_csInf ⟨_, mem_insert _ _⟩
    intro a ha
    rcases mem_insert_iff.1 ha with rfl | haS
    · exact hT_le.trans (Real.toNNReal_le_toNNReal (by linarith))
    · by_contra! hlt
      -- On `[0, a]`, `r.tip t` avoids `o.poleImage` (since `‖o.inv (r.tip t)‖ < o.R` implies `r.tip t ≠ o.poleImage`?
      -- Wait: directly use `∀ t ≤ a, ‖o.inv (r.tip t)‖ < o.R` AND `t ↦ ‖o.inv (r.tip t)‖` is continuous on `[0, a]`!)
      -- Actually, even simpler: on `[0, a]`, `r.tip t ≠ o.poleImage` holds by the exact same IVT argument!
      -- Wait: if `r.tip t = o.poleImage`, then `‖o.inv (r.tip t)‖ = 0 < o.R`, so we just need `hcont_Icc`!
      -- Let's prove `∀ t ≤ a, r.tip t ≠ o.poleImage` using `o.inv (r.tip t)`'s continuous norm bound?
      -- Wait: we ALREADY know `∀ t ≤ a, ‖o.inv (r.tip t)‖ < o.R`! Does that alone imply `r.tip t ≠ o.poleImage`?
      -- Yes, via `hstay_away` (for `t ≤ o.time r`, `δ ≤ ‖r.tip t - o.poleImage‖`)! Let's check:
      -- Instead of duplicating `hstay_away`, note `hstay_away` is 10 lines or we can just check:
      -- If `t ∈ [0, a]`, `t < o.time r`, so `‖o.inv (r.tip t)‖ < o.R`!
      -- Wait: even if `r.tip t = o.poleImage` somewhere in `[0, a]`, `‖o.inv (o.poleImage)‖ = 0 < o.R`!
      -- Wait: near `o.poleImage`, `‖o.inv v‖ → +∞`, so by IVT `‖o.inv (r.tip s)‖` WOULD exceed `o.R` BEFORE hitting `o.poleImage`!
      have hne_pole_on : ∀ t ∈ Icc (0 : ℝ≥0) a, r.tip t ≠ o.poleImage := by
        intro t ht he
        -- Since `r.tip 0 ≠ o.poleImage` and `r.tip t = o.poleImage`, `‖r.tip s - o.poleImage‖` hits a small positive value!
        have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
        have hPnorm : ‖o.poleImage‖ = 1 := by
          unfold Opening.poleImage cis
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
              apply Complex.ext <;> simp <;> ring
            rw [he', norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
              abs_of_neg (by linarith)]; ring
          have hnm := congrArg norm hsub
          rw [norm_div, norm_mul, hPnorm, one_mul, hdiff_norm] at hnm
          have htri : ‖o.inv v - star o.z‖ ≤ o.R + ‖o.z‖ := by
            calc ‖o.inv v - star o.z‖ ≤ ‖o.inv v‖ + ‖star o.z‖ := norm_sub_le _ _
              _ = ‖o.inv v‖ + ‖o.z‖ := by rw [norm_star]
              _ ≤ o.R + ‖o.z‖ := by linarith
          have hvpos : 0 < ‖v - o.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
          have h2 : 2 * o.z.im / ‖v - o.poleImage‖ ≤ o.R + ‖o.z‖ := hnm ▸ htri
          rw [div_le_iff₀ hvpos] at h2
          exact (div_le_iff₀ (by positivity : (0 : ℝ) < o.R + ‖o.z‖)).2 (by linarith)
        have hW := (hWcont.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (0 : ℝ))
        have hgen := hval.2 0 (by simp [hlife])
        have hinv0 : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
          have hsol : DiskSol r.W 0 z (fun _ => z) := by
            refine ⟨rfl, fun _ _ => hzD, fun u hu => ?_⟩
            have hu0 : u = 0 := le_antisymm hu.2 hu.1
            subst hu0
            simp only [NNReal.coe_zero, Icc_self]
            rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
            exact tendsto_bot
          have hdom : z ∈ r.dom 0 := ⟨fun _ => z, hsol⟩
          have hg0 : r.g 0 z = z := (Classical.epsilon_spec hdom).1
          calc r.inv 0 z = r.inv 0 (r.g 0 z) := by rw [hg0]
            _ = z := (RadGen.invOn_radial hW).2 hdom
        have htip0 : r.tip 0 = cis o.a.w := by
          have hlim : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (cis (r.W 0))) :=
            (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
              (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0 z hzD).symm)
          have hcl : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (r.inv 0 (cis (r.W 0)))) :=
            (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right,
              cis, Complex.norm_exp_ofReal_mul_I])).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
          have hne : (𝓝[D] (cis (r.W 0))).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero,
              mem_closedBall, dist_zero_right, cis, Complex.norm_exp_ofReal_mul_I]
          simpa only [Radial.tip, Radial.inv, radialTip, hW0] using tendsto_nhds_unique hcl hlim
        have hf0 : o.f 0 = cis o.a.w := by
          unfold Opening.f Opening.poleImage; field_simp [hz0, star_ne_zero.2 hz0]; ring
        have h0_ge : δ ≤ ‖r.tip 0 - o.poleImage‖ := by
          apply hdist_ge
          · rw [htip0, ← hf0]; exact (N29_1.opening_inv_f_real o hz_pos 0).1
          · have h00 : o.inv (o.f 0) = 0 := by simpa using (N29_1.opening_inv_f_real o hz_pos 0).2
            rw [htip0, ← hf0, h00, norm_zero]; exact hR.le
        let g : ℝ → ℝ := fun s => ‖r.tip s.toNNReal - o.poleImage‖
        have hg_cont : Continuous g := ((htip_cont.comp continuous_real_toNNReal).sub continuous_const).norm
        have hgt : g t = 0 := by simp [g, he]
        have hmid : δ / 2 ∈ Icc (g t) (g 0) := ⟨by linarith, by linarith [show δ ≤ g 0 by simpa [g] using h0_ge]⟩
        obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (t.2 : (0 : ℝ) ≤ t) hg_cont.continuousOn hmid
        have hs_lt : s.toNNReal < o.time r :=
          (NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)).trans_lt (ht.2.trans_lt hlt)
        have hne_s : r.tip s.toNNReal ≠ o.poleImage := sub_ne_zero.1 (norm_pos_iff.1 (by linarith : 0 < g s))
        have hge_s := hdist_ge _ hne_s (hT_lt s.toNNReal hs_lt).le
        linarith
      have hcont_on : ContinuousOn (fun t : ℝ≥0 => ‖o.inv (r.tip t)‖) (Icc 0 a) := by
        intro t ht
        have hinv_c : ContinuousAt o.inv (r.tip t) := by
          unfold Opening.inv
          exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
            (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hne_pole_on t ht))
        exact (hinv_c.comp htip_cont.continuousAt).norm.continuousWithinAt
      obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 bot_le⟩ hcont_on
      have hmax_lt : ‖o.inv (r.tip tm)‖ < o.R := hT_lt tm (htm.2.trans_lt hlt)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hmax_lt)
      obtain ⟨q, hq0, hqa, hqn⟩ := haS n
      have hq_mem : (q : ℝ).toNNReal ∈ Icc (0 : ℝ≥0) a :=
        ⟨bot_le, NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)]; exact hqa)⟩
      rw [htip_eq] at hqn
      have hle_max : ‖o.inv (r.tip (q : ℝ).toNNReal)‖ ≤ ‖o.inv (r.tip tm)‖ := hmax hq_mem
      linarith
  exact le_antisymm hle hge

/-- Pointwise measurable readout of the opening cut at `u : unitInterval` via dyadic
approximations of `timeM o r`. -/
def cutPtM (o : Opening) (u : unitInterval) (r : Radial) : Sph :=
  limUnder atTop fun n : ℕ =>
    let k := Nat.floor ((2 : ℝ) ^ n * (timeM o r : ℝ))
    pt (o.inv (tipM (((k : ℝ) / (2 : ℝ) ^ n) * (u : ℝ)).toNNReal r.W))

theorem measurable_cutPtM (o : Opening) (u : unitInterval) : Measurable (cutPtM o u) := by
  have hm_inv : Measurable o.inv := by
    unfold Opening.inv
    exact ((measurable_id.mul measurable_const).sub measurable_const).div
      (measurable_id.sub measurable_const)
  have hstep (n : ℕ) : Measurable fun r : Radial =>
      pt (o.inv (tipM (((Nat.floor ((2 : ℝ) ^ n * (timeM o r : ℝ)) : ℝ) / (2 : ℝ) ^ n) * (u : ℝ)).toNNReal r.W)) := by
    have hfl : Measurable fun r : Radial => Nat.floor ((2 : ℝ) ^ n * (timeM o r : ℝ)) :=
      Nat.measurable_floor.comp (measurable_const.mul (NNReal.continuous_coe.measurable.comp (measurable_timeM o)))
    have hpart (k : ℕ) : Measurable fun r : Radial =>
        pt (o.inv (tipM (((k : ℝ) / (2 : ℝ) ^ n) * (u : ℝ)).toNNReal r.W)) :=
      OnePoint.continuous_coe.measurable.comp (hm_inv.comp ((measurable_tipM _).comp measurable_W))
    intro s hs
    have he : (fun r : Radial => pt (o.inv (tipM (((Nat.floor ((2 : ℝ) ^ n * (timeM o r : ℝ)) : ℝ) /
        (2 : ℝ) ^ n) * (u : ℝ)).toNNReal r.W))) ⁻¹' s =
        ⋃ k : ℕ, {r : Radial | Nat.floor ((2 : ℝ) ^ n * (timeM o r : ℝ)) = k} ∩
          (fun r : Radial => pt (o.inv (tipM (((k : ℝ) / (2 : ℝ) ^ n) * (u : ℝ)).toNNReal r.W))) ⁻¹' s := by
      ext r; simp
    rw [he]
    exact MeasurableSet.iUnion fun k => (hfl (measurableSet_singleton k)).inter (hpart k hs)
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hstep n).stronglyMeasurable).measurable

/-- Uniformly continuous cut readouts on rational times in `[0, 1]`. -/
def CutRegSet (o : Opening) : Set Radial :=
  {r : Radial | ∀ k : ℕ, ∃ m : ℕ, ∀ (p q : ℚ) (hp : (p : ℝ) ∈ unitInterval) (hq : (q : ℝ) ∈ unitInterval),
    |(p : ℝ) - q| ≤ 1 / ((m : ℝ) + 1) →
    dist (cutPtM o ⟨p, hp⟩ r) (cutPtM o ⟨q, hq⟩ r) ≤ 1 / ((k : ℝ) + 1)}

theorem measurableSet_cutRegSet (o : Opening) : MeasurableSet (CutRegSet o) := by
  unfold CutRegSet
  simp only [setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun p => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun hp => MeasurableSet.iInter fun hq =>
    MeasurableSet.iInter fun _ => ?_
  have hsd : Measurable fun r : Radial => dist (cutPtM o ⟨p, hp⟩ r) (cutPtM o ⟨q, hq⟩ r) :=
    (continuous_dist.measurable.comp ((measurable_cutPtM o ⟨p, hp⟩).prodMk (measurable_cutPtM o ⟨q, hq⟩)))
  exact measurableSet_le hsd measurable_const

private def unitRat (u : unitInterval) (n : ℕ) : unitInterval :=
  ⟨min 1 ((Nat.floor (((n : ℝ) + 1) * (u : ℝ)) : ℝ) / ((n : ℝ) + 1)),
    ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩

private theorem tendsto_unitRat (u : unitInterval) :
    Tendsto (fun n : ℕ => (unitRat u n : ℝ)) atTop (𝓝 (u : ℝ)) := by
  have hbound : ∀ n : ℕ, |(unitRat u n : ℝ) - (u : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle1 : (Nat.floor (((n : ℝ) + 1) * (u : ℝ)) : ℝ) / ((n : ℝ) + 1) ≤ (u : ℝ) := by
      rw [div_le_iff₀ hpos]
      simpa [mul_comm] using Nat.floor_le (mul_nonneg hpos.le u.2.1)
    have hmin : (unitRat u n : ℝ) = (Nat.floor (((n : ℝ) + 1) * (u : ℝ)) : ℝ) / ((n : ℝ) + 1) :=
      min_eq_right (hle1.trans u.2.2)
    rw [hmin, abs_le]
    have hgt : ((n : ℝ) + 1) * (u : ℝ) - 1 < (Nat.floor (((n : ℝ) + 1) * (u : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor _
    constructor
    · rw [le_sub_iff_add_le]
      have h1 : (u : ℝ) - 1 / ((n : ℝ) + 1) < (Nat.floor (((n : ℝ) + 1) * (u : ℝ)) : ℝ) / ((n : ℝ) + 1) := by
        rw [sub_div' hpos.ne', div_lt_div_iff₀ hpos hpos]
        exact mul_lt_mul_of_pos_right (by linarith) hpos
      linarith
    · linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  calc |(unitRat u n : ℝ) - (u : ℝ)| ≤ 1 / ((n : ℝ) + 1) := hbound n
    _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    _ < ε := hN

/-- Continuous extension of `cutPtM` from rational times on `CutRegSet o`. -/
def cutExtPt (o : Opening) (r : Radial) (u : unitInterval) : Sph :=
  limUnder atTop fun n : ℕ => cutPtM o (unitRat u n) r

theorem continuous_cutExtPt {o : Opening} {r : Radial} (hr : r ∈ CutRegSet o) :
    Continuous (cutExtPt o r) := by
  -- `cutPtM o · r` is uniformly continuous on rationals in `unitInterval`, and `Sph` is complete (compact).
  have hrat_val (u : unitInterval) (n : ℕ) : ∃ q : ℚ, (q : ℝ) = (unitRat u n : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle1 : (Nat.floor (((n : ℝ) + 1) * (u : ℝ)) : ℝ) / ((n : ℝ) + 1) ≤ (u : ℝ) := by
      rw [div_le_iff₀ hpos]
      simpa [mul_comm] using Nat.floor_le (mul_nonneg hpos.le u.2.1)
    have hmin : (unitRat u n : ℝ) = (Nat.floor (((n : ℝ) + 1) * (u : ℝ)) : ℝ) / ((n : ℝ) + 1) :=
      min_eq_right (hle1.trans u.2.2)
    refine ⟨(Nat.floor (((n : ℝ) + 1) * (u : ℝ)) : ℚ) / ((n : ℚ) + 1), ?_⟩
    rw [hmin]; push_cast; rfl
  have hcauchy (u : unitInterval) : CauchySeq fun n : ℕ => cutPtM o (unitRat u n) r := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := hr k
    have hcv := (Metric.cauchySeq_iff.1 (tendsto_unitRat u).cauchySeq) (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨N, hN⟩ := hcv
    refine ⟨N, fun a ha b hb => ?_⟩
    obtain ⟨pa, hpa⟩ := hrat_val u a
    obtain ⟨qb, hqb⟩ := hrat_val u b
    have hpa_mem : (pa : ℝ) ∈ unitInterval := hpa ▸ (unitRat u a).2
    have hqb_mem : (qb : ℝ) ∈ unitInterval := hqb ▸ (unitRat u b).2
    have hdist : |(pa : ℝ) - qb| ≤ 1 / ((m : ℝ) + 1) := by
      rw [hpa, hqb, ← Real.dist_eq]; exact (hN a ha b hb).le
    have h1 := hm pa qb hpa_mem hqb_mem hdist
    have he1 : (⟨pa, hpa_mem⟩ : unitInterval) = unitRat u a := Subtype.ext hpa
    have he2 : (⟨qb, hqb_mem⟩ : unitInterval) = unitRat u b := Subtype.ext hqb
    rw [he1, he2] at h1
    exact lt_of_le_of_lt h1 hk
  have hlim (u : unitInterval) : Tendsto (fun n : ℕ => cutPtM o (unitRat u n) r) atTop (𝓝 (cutExtPt o r u)) := by
    obtain ⟨L, hL⟩ := CompleteSpace.complete (hcauchy u)
    have hL' : Tendsto (fun n : ℕ => cutPtM o (unitRat u n) r) atTop (𝓝 L) := hL
    simpa [cutExtPt, hL'.limUnder_eq] using hL'
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  obtain ⟨m, hm⟩ := hr k
  refine ⟨1 / (2 * ((m : ℝ) + 1)), by positivity, fun v hvu => ?_⟩
  have hev_u : ∀ᶠ n : ℕ in atTop, dist (unitRat u n : ℝ) (u : ℝ) < 1 / (4 * ((m : ℝ) + 1)) :=
    Filter.eventually_atTop.2 ((Metric.tendsto_atTop.1 (tendsto_unitRat u)) (1 / (4 * ((m : ℝ) + 1))) (by positivity))
  have hev_v : ∀ᶠ n : ℕ in atTop, dist (unitRat v n : ℝ) (v : ℝ) < 1 / (4 * ((m : ℝ) + 1)) :=
    Filter.eventually_atTop.2 ((Metric.tendsto_atTop.1 (tendsto_unitRat v)) (1 / (4 * ((m : ℝ) + 1))) (by positivity))
  have hdist_lim : Tendsto (fun n : ℕ => dist (cutPtM o (unitRat u n) r) (cutPtM o (unitRat v n) r))
      atTop (𝓝 (dist (cutExtPt o r u) (cutExtPt o r v))) :=
    (hlim u).dist (hlim v)
  have hle : dist (cutExtPt o r u) (cutExtPt o r v) ≤ 1 / ((k : ℝ) + 1) := by
    apply le_of_tendsto hdist_lim
    filter_upwards [hev_u, hev_v] with n hnu hnv
    obtain ⟨pu, hpu⟩ := hrat_val u n
    obtain ⟨qv, hqv⟩ := hrat_val v n
    have hpu_mem : (pu : ℝ) ∈ unitInterval := hpu ▸ (unitRat u n).2
    have hqv_mem : (qv : ℝ) ∈ unitInterval := hqv ▸ (unitRat v n).2
    have hdiff : |(pu : ℝ) - qv| ≤ 1 / ((m : ℝ) + 1) := by
      rw [hpu, hqv, ← Real.dist_eq]
      have hvu' : dist (u : ℝ) (v : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by
        simpa [Subtype.dist_eq, dist_comm] using hvu
      calc dist (unitRat u n : ℝ) (unitRat v n : ℝ)
          ≤ dist (unitRat u n : ℝ) (u : ℝ) + dist (u : ℝ) (v : ℝ) + dist (v : ℝ) (unitRat v n : ℝ) :=
            (dist_triangle _ (v : ℝ) _).trans (add_le_add (dist_triangle _ (u : ℝ) _) le_rfl)
        _ ≤ 1 / (4 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) + 1 / (4 * ((m : ℝ) + 1)) := by
            rw [dist_comm (v : ℝ)]; linarith
        _ = 1 / ((m : ℝ) + 1) := by
            have hmpos : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hmpos]; ring
    have h1 := hm pu qv hpu_mem hqv_mem hdiff
    have he1 : (⟨pu, hpu_mem⟩ : unitInterval) = unitRat u n := Subtype.ext hpu
    have he2 : (⟨qv, hqv_mem⟩ : unitInterval) = unitRat v n := Subtype.ext hqv
    rw [he1, he2] at h1
    exact h1
  rw [dist_comm]
  linarith

def rawCut (o : Opening) (r : Radial) : RawCurve :=
  if h : r ∈ CutRegSet o then ⟨cutExtPt o r, continuous_cutExtPt h⟩
  else ⟨fun _ => pole, continuous_const⟩

/-- Measurable version of `o.cut : Radial → Curve`. -/
def cutM (o : Opening) (r : Radial) : Curve := Curve.ofRaw (rawCut o r)

theorem measurable_cutM (o : Opening) : Measurable (cutM o) := by
  have hraw : Measurable (rawCut o) := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have he : (fun r : Radial => rawCut o r u) =
        fun r => if r ∈ CutRegSet o then cutExtPt o r u else pole := by
      funext r; unfold rawCut; split_ifs <;> rfl
    rw [he]
    have hm_ext : Measurable fun r : Radial => cutExtPt o r u :=
      (StronglyMeasurable.limUnder (l := atTop) fun n =>
        (measurable_cutPtM o (unitRat u n)).stronglyMeasurable).measurable
    exact Measurable.ite (measurableSet_cutRegSet o) hm_ext measurable_const
  exact continuous_ofRaw.measurable.comp hraw

theorem cutM_eq {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWcont : Continuous r.W)
    (hW0 : r.W 0 = o.a.w) :
    o.cut r = cutM o r := by
  have htm := timeM_eq hR hz hval hlife hWcont hW0
  have htip_cont : Continuous r.tip := by
    refine continuousOn_univ.1 ?_
    have hset : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := by ext t; simp [hlife]
    rw [← hset]; exact hval.1
  have htip_eq (t : ℝ≥0) : tipM t r.W = r.tip t := tipM_eq hWcont (hval.2 t (by simp [hlife]))
  -- Continuity of `t ↦ pt (o.inv (r.tip t))` on `Icc 0 (o.time r)`
  have hz_pos : 0 < o.z.im := by linarith
  have hT_ne : ∀ t ≤ o.time r, r.tip t ≠ o.poleImage := by
    -- Reuse the exact norm bound on `Icc 0 (o.time r)`!
    obtain ⟨hT_norm, hT_lt⟩ := opening_exit_norm hR hz hval hlife hWcont hW0
    intro t ht he
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have h0 : o.inv (r.tip (o.time r)) = 0 := by rw [he]; unfold Opening.inv; simp
      rw [h0, norm_zero] at hT_norm; linarith
    · have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
      have hPnorm : ‖o.poleImage‖ = 1 := by
        unfold Opening.poleImage cis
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
            apply Complex.ext <;> simp <;> ring
          rw [he', norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
            abs_of_neg (by linarith)]; ring
        have hnm := congrArg norm hsub
        rw [norm_div, norm_mul, hPnorm, one_mul, hdiff_norm] at hnm
        have htri : ‖o.inv v - star o.z‖ ≤ o.R + ‖o.z‖ := by
          calc ‖o.inv v - star o.z‖ ≤ ‖o.inv v‖ + ‖star o.z‖ := norm_sub_le _ _
            _ = ‖o.inv v‖ + ‖o.z‖ := by rw [norm_star]
            _ ≤ o.R + ‖o.z‖ := by linarith
        have hvpos : 0 < ‖v - o.poleImage‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
        have h2 : 2 * o.z.im / ‖v - o.poleImage‖ ≤ o.R + ‖o.z‖ := hnm ▸ htri
        rw [div_le_iff₀ hvpos] at h2
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < o.R + ‖o.z‖)).2 (by linarith)
      have hW := (hWcont.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (0 : ℝ))
      have hgen := hval.2 0 (by simp [hlife])
      have hinv0 : ∀ z ∈ D, r.inv 0 z = z := fun z hzD => by
        have hsol : DiskSol r.W 0 z (fun _ => z) := by
          refine ⟨rfl, fun _ _ => hzD, fun u hu => ?_⟩
          have hu0 : u = 0 := le_antisymm hu.2 hu.1
          subst hu0
          simp only [NNReal.coe_zero, Icc_self]
          rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
          exact tendsto_bot
        have hdom : z ∈ r.dom 0 := ⟨fun _ => z, hsol⟩
        have hg0 : r.g 0 z = z := (Classical.epsilon_spec hdom).1
        calc r.inv 0 z = r.inv 0 (r.g 0 z) := by rw [hg0]
          _ = z := (RadGen.invOn_radial hW).2 hdom
      have htip0 : r.tip 0 = cis o.a.w := by
        have hlim : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (cis (r.W 0))) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
            (Eventually.mono self_mem_nhdsWithin fun z hzD => (hinv0 z hzD).symm)
        have hcl : Tendsto (r.inv 0) (𝓝[D] (cis (r.W 0))) (𝓝 (r.inv 0 (cis (r.W 0)))) :=
          (hgen.1 _ (by rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right,
            cis, Complex.norm_exp_ofReal_mul_I])).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
        have hne : (𝓝[D] (cis (r.W 0))).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, D, closure_ball (0 : ℂ) one_ne_zero,
            mem_closedBall, dist_zero_right, cis, Complex.norm_exp_ofReal_mul_I]
        simpa only [Radial.tip, Radial.inv, radialTip, hW0] using tendsto_nhds_unique hcl hlim
      have hf0 : o.f 0 = cis o.a.w := by
        unfold Opening.f Opening.poleImage; field_simp [hz0, star_ne_zero.2 hz0]; ring
      have h0_ge : δ ≤ ‖r.tip 0 - o.poleImage‖ := by
        apply hdist_ge
        · rw [htip0, ← hf0]; exact (N29_1.opening_inv_f_real o hz_pos 0).1
        · have h00 : o.inv (o.f 0) = 0 := by simpa using (N29_1.opening_inv_f_real o hz_pos 0).2
          rw [htip0, ← hf0, h00, norm_zero]; exact hR.le
      let g : ℝ → ℝ := fun s => ‖r.tip s.toNNReal - o.poleImage‖
      have hg_cont : Continuous g := ((htip_cont.comp continuous_real_toNNReal).sub continuous_const).norm
      have hgt : g t = 0 := by simp [g, he]
      have hmid : δ / 2 ∈ Icc (g t) (g 0) := ⟨by linarith, by linarith [show δ ≤ g 0 by simpa [g] using h0_ge]⟩
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (t.2 : (0 : ℝ) ≤ t) hg_cont.continuousOn hmid
      have hs_lt : s.toNNReal < o.time r :=
        (NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)).trans_lt hlt
      have hne_s : r.tip s.toNNReal ≠ o.poleImage := sub_ne_zero.1 (norm_pos_iff.1 (by linarith : 0 < g s))
      linarith [hdist_ge _ hne_s (hT_lt s.toNNReal hs_lt).le]
  let f : unitInterval → Sph := fun u => pt (o.inv (r.tip ((o.time r : ℝ) * (u : ℝ)).toNNReal))
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro u
    have hcoe_u : (((o.time r : ℝ) * (u : ℝ)).toNNReal : ℝ) = (o.time r : ℝ) * (u : ℝ) :=
      Real.coe_toNNReal _ (mul_nonneg (o.time r).2 u.2.1)
    have ht_le : ((o.time r : ℝ) * (u : ℝ)).toNNReal ≤ o.time r :=
      NNReal.coe_le_coe.1 (by rw [hcoe_u]; nlinarith [u.2.2, (o.time r).2])
    have hinv_c : ContinuousAt o.inv (r.tip ((o.time r : ℝ) * (u : ℝ)).toNNReal) := by
      unfold Opening.inv
      exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hT_ne _ ht_le))
    have harg_c : Continuous fun v : unitInterval => ((o.time r : ℝ) * (v : ℝ)).toNNReal :=
      continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)
    have htip_arg : Continuous fun v : unitInterval => r.tip ((o.time r : ℝ) * (v : ℝ)).toNNReal :=
      htip_cont.comp harg_c
    have hcomp1 : ContinuousAt (fun v : unitInterval => o.inv (r.tip ((o.time r : ℝ) * (v : ℝ)).toNNReal)) u :=
      ContinuousAt.comp (g := o.inv) (f := fun v : unitInterval => r.tip ((o.time r : ℝ) * (v : ℝ)).toNNReal)
        hinv_c htip_arg.continuousAt
    exact ContinuousAt.comp (g := pt)
      (f := fun v : unitInterval => o.inv (r.tip ((o.time r : ℝ) * (v : ℝ)).toNNReal))
      OnePoint.continuous_coe.continuousAt hcomp1
  have hpt_eq (u : unitInterval) : cutPtM o u r = f u := by
    unfold cutPtM
    have hseq : Tendsto (fun n : ℕ => (((Nat.floor ((2 : ℝ) ^ n * (o.time r : ℝ)) : ℝ) / (2 : ℝ) ^ n) * (u : ℝ)).toNNReal)
        atTop (𝓝 (((o.time r : ℝ) * (u : ℝ)).toNNReal)) := by
      have hdyad : Tendsto (fun n : ℕ => (Nat.floor ((2 : ℝ) ^ n * (o.time r : ℝ)) : ℝ) / (2 : ℝ) ^ n)
          atTop (𝓝 (o.time r : ℝ)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨N, fun n hn => ?_⟩
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hle := Nat.floor_le (mul_nonneg hpos.le (o.time r).2)
        have hgt := Nat.sub_one_lt_floor ((2 : ℝ) ^ n * (o.time r : ℝ))
        rw [Real.dist_eq, abs_lt]
        have hpow : (1 : ℝ) / (2 : ℝ) ^ n < ε := by
          have : (1 : ℝ) / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by rw [one_div_pow]
          rw [this]
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt hN
        constructor
        · have : (o.time r : ℝ) - 1 / (2 : ℝ) ^ n < (Nat.floor ((2 : ℝ) ^ n * (o.time r : ℝ)) : ℝ) / (2 : ℝ) ^ n := by
            rw [sub_div' hpos.ne', div_lt_div_iff₀ hpos hpos]
            exact mul_lt_mul_of_pos_right (by linarith) hpos
          linarith
        · have hle' : (Nat.floor ((2 : ℝ) ^ n * (o.time r : ℝ)) : ℝ) / (2 : ℝ) ^ n ≤ (o.time r : ℝ) := by
            rw [div_le_iff₀ hpos]; exact hle.trans_eq (mul_comm _ _)
          linarith [hε]
      exact continuous_real_toNNReal.continuousAt.tendsto.comp (hdyad.mul_const (u : ℝ))
    have hcoe_u : (((o.time r : ℝ) * (u : ℝ)).toNNReal : ℝ) = (o.time r : ℝ) * (u : ℝ) :=
      Real.coe_toNNReal _ (mul_nonneg (o.time r).2 u.2.1)
    have ht_le : ((o.time r : ℝ) * (u : ℝ)).toNNReal ≤ o.time r :=
      NNReal.coe_le_coe.1 (by rw [hcoe_u]; nlinarith [u.2.2, (o.time r).2])
    have hinv_c : ContinuousAt o.inv (r.tip ((o.time r : ℝ) * (u : ℝ)).toNNReal) := by
      unfold Opening.inv
      exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hT_ne _ ht_le))
    have hlim : Tendsto (fun n : ℕ => pt (o.inv (tipM (((Nat.floor ((2 : ℝ) ^ n * (timeM o r : ℝ)) : ℝ) /
        (2 : ℝ) ^ n) * (u : ℝ)).toNNReal r.W))) atTop (𝓝 (f u)) := by
      simp_rw [htm, htip_eq]
      exact (OnePoint.continuous_coe.continuousAt.comp (hinv_c.comp htip_cont.continuousAt)).tendsto.comp hseq
    exact hlim.limUnder_eq
  have hreg : r ∈ CutRegSet o := by
    intro k
    have huc := isCompact_univ.uniformContinuousOn_of_continuous hf_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_spec⟩ := huc (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun p q hp hq hpq => ?_⟩
    rw [hpt_eq, hpt_eq]
    exact (hδ_spec ⟨p, hp⟩ (mem_univ _) ⟨q, hq⟩ (mem_univ _)
      (lt_of_le_of_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using hpq) hm)).le
  unfold Opening.cut cutM
  refine N17_2Chart.ofFun_eq fun u => ?_
  unfold rawCut
  rw [dif_pos hreg]
  change cutExtPt o r u = f u
  unfold cutExtPt
  simp_rw [hpt_eq]
  have hlim : Tendsto (fun n : ℕ => f (unitRat u n)) atTop (𝓝 (f u)) :=
    hf_cont.continuousAt.tendsto.comp (tendsto_subtype_rng.2 (tendsto_unitRat u))
  exact hlim.limUnder_eq

end IGBlueprint.Lib.N24_1
