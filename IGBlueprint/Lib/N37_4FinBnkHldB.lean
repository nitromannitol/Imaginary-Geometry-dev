import IGBlueprint.Lib.N37_4FinBnkHldA
import IGBlueprint.Lib.N56_7FinMark
import IGBlueprint.Lib.N56_7FinStart
import IGBlueprint.Lib.N38_6FinBack
import IGBlueprint.Lib.N28_1FinStart

/-!
# Node 37.4, part `NeverStep`

Hold (`holdFlow`) from time 0, a short turn up to a visit of the gap `π`, then a path which misses its force point (`exists_markAvoid`).
`Hld.near_fwd`: during the turn a point whose preimage is close to the start of a circle trajectory stays close to this trajectory;
here the trajectory is the one of the force point. Result: `neverStep : NeverStep`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin.Hld
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

/-- **The forward comparison** (counterpart of `N20_1J.inv_near`). -/
theorem near_fwd {W : Angle} {T : ℝ≥0} (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) {c : ℝ → ℂ}
    (hc : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt c (radField W r (c r)) (Icc 0 (T : ℝ)) r)
    {κ : ℝ} (hκ : 0 < κ) (hsep : ∀ r ∈ Icc 0 (T : ℝ), κ ≤ ‖1 - c r * cis (-W r.toNNReal)‖)
    {v : ℂ} (hv : v ∈ D) (hvc : ‖radialInv W T v - c 0‖ * Real.exp ((1 + 8 / κ ^ 2) * T) < κ / 2) :
    ‖v - c T‖ ≤ ‖radialInv W T v - c 0‖ * Real.exp ((1 + 8 / κ ^ 2) * T) := by
  obtain ⟨y, hyT, hy⟩ := backward_exists hW hv
  rw [radialInv_eq_of_solOn hW hv hy hyT] at hvc ⊢
  set K : ℝ := 1 + 8 / κ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  let St : ℝ → Set ℂ := fun s => {ζ | κ / 2 ≤ ‖1 - ζ * cis (-W s.toNNReal)‖}
  have hlip : ∀ s, LipschitzOnWith (Real.toNNReal K) (radField W s) (St s) := fun s => by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]
    have := N20_1J.field_lip (half_pos hκ) ha hb
    have h2 : 2 / (κ / 2) ^ 2 = 8 / κ ^ 2 := by field_simp; ring
    rw [h2] at this
    exact this
  have hfc : ContinuousOn y (Icc 0 (T : ℝ)) := fun r hr => (hy r hr).2.continuousWithinAt
  have hgc : ContinuousOn c (Icc 0 (T : ℝ)) := fun r hr => (hc r hr).continuousWithinAt
  have key := N20_1J.stay (φ := fun s => ‖y s - c s‖) (hfc.sub hgc).norm hvc fun t ht hbelow => by
    have hn (s : ℝ) (hs : s ∈ Ico 0 t) : Icc 0 (T : ℝ) ∈ 𝓝[Ici s] s :=
      Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2.trans_le ht.2⟩
    have hg := dist_le_of_trajectories_ODE_of_mem (v := radField W) (s := St) (K := Real.toNNReal K)
      (a := 0) (b := t) (fun s _ => hlip s) (hfc.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => (hy s ⟨hs.1, hs.2.le.trans ht.2⟩).2.mono_of_mem_nhdsWithin (hn s hs))
      (fun s hs => by
        have hs' : s ∈ Icc 0 (T : ℝ) := ⟨hs.1, hs.2.le.trans ht.2⟩
        have h1 := hsep s hs'
        have h2 := hbelow s hs
        show κ / 2 ≤ ‖1 - y s * cis (-W s.toNNReal)‖
        have h3 := norm_sub_norm_le (1 - c s * cis (-W s.toNNReal)) ((y s - c s) * cis (-W s.toNNReal))
        rw [show 1 - c s * cis (-W s.toNNReal) - (y s - c s) * cis (-W s.toNNReal) = 1 - y s * cis (-W s.toNNReal) by ring,
          norm_mul, norm_cis, mul_one] at h3
        linarith)
      (hgc.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => (hc s ⟨hs.1, hs.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin (hn s hs))
      (fun s hs => by
        have h1 := hsep s ⟨hs.1, hs.2.le.trans ht.2⟩
        show κ / 2 ≤ ‖1 - c s * cis (-W s.toNNReal)‖
        linarith)
      (δ := ‖y 0 - c 0‖) (by rw [dist_eq_norm])
      t (right_mem_Icc.2 ht.1)
    rw [dist_eq_norm, Real.coe_toNNReal _ hK0, sub_zero] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK0)) (norm_nonneg _))
  have := key T (right_mem_Icc.2 T.coe_nonneg)
  simpa only [hyT] using this

/-- The constant of the turn. -/
def tk : ℝ := Real.exp ((1 + 8 / (2 * Real.sin (π / 2 / 2)) ^ 2) * 1)

theorem tk_pos : 0 < tk := Real.exp_pos _

/-- **The turn.** The gap of the circle trajectory `ψ` stays in `[π/2, 3π/2]`; also for points of the closed disk. -/
theorem turn_near {W : Angle} (hW : Continuous W) {T : ℝ≥0} (hT : (T : ℝ) ≤ 1) (hg : diskGenerated W T) {ψ : ℝ → ℝ}
    (hψ : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt ψ (Real.cot ((ψ r - W r.toNNReal) / 2)) (Icc 0 (T : ℝ)) r)
    (hb : ∀ r ∈ Icc 0 (T : ℝ), ψ r - W r.toNNReal ∈ Icc (π / 2) (3 * π / 2)) {m : ℝ} (hm : m ≤ 1 / 2)
    {v : ℂ} (hv : v ∈ closure D) (h : ‖radialInv W T v - cis (ψ 0)‖ * tk < m) : ‖v - cis (ψ T)‖ ≤ m := by
  have hpi := Real.pi_pos
  have hs4 : Real.sin (π / 2 / 2) = √2 / 2 := by rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four]
  have hs : 1 ≤ 2 * Real.sin (π / 2 / 2) := by
    rw [hs4]
    have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  have hb' : ∀ r ∈ Icc 0 (T : ℝ), ψ r - W r.toNNReal ∈ Icc (π / 2) (2 * π - π / 2) := fun r hr =>
    ⟨(hb r hr).1, by linarith [(hb r hr).2]⟩
  have hsin : ∀ r ∈ Icc 0 (T : ℝ), Real.sin ((ψ r - W r.toNNReal) / 2) ≠ 0 := fun r hr =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hb r hr).1]) (by linarith [(hb r hr).2])).ne'
  have : NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.1 hv
  have hlim : Tendsto (radialInv W T) (𝓝[D] v) (𝓝 (radialInv W T v)) := ((hg.1 v hv).mono subset_closure).tendsto
  have h1 : ∀ᶠ u in 𝓝[D] v, ‖radialInv W T u - cis (ψ 0)‖ * tk < m :=
    ((hlim.sub_const _).norm.mul_const tk).eventually (Iio_mem_nhds h)
  have hid : Tendsto (fun u : ℂ => u) (𝓝[D] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (hid.sub_const (cis (ψ T))).norm ?_
  filter_upwards [h1, self_mem_nhdsWithin] with u hu huD
  have hE : Real.exp ((1 + 8 / (2 * Real.sin (π / 2 / 2)) ^ 2) * T) ≤ tk :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT (by positivity))
  have hle := (mul_le_mul_of_nonneg_left hE (norm_nonneg (radialInv W T u - cis (ψ 0)))).trans_lt hu
  refine (near_fwd (c := fun r => cis (ψ r)) (RadSew.contW hW T) (N20_1J.circle_traj hψ hsin) (by linarith)
    (fun r hr => ?_) huD (by linarith)).trans hle.le
  rw [cis_mul_cis, ← sub_eq_add_neg]
  exact N20_1J.sep_of_gap (half_pos hpi) (hb' r hr)

theorem ae_W_zero {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r.W 0 = w := by
  filter_upwards [N28_1Fin.ae_gap_zero (μ := μ) (w := w) hq hρ hx,
    N20_1.ae_V_zero (q := q) (μ := μ) (w := w) hρ hx] with r h1 h2
  rw [Radial.oneGap, h2] at h1
  linarith

end IGBlueprint.Lib.N37_4Fin.Hld

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib Hld N20_1 N20_1X N20_1Z N20_1ForceEvent N56_7Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

/-- **The radial path misses a compact set off the radius for all times**, if holding the driver has the effect `HoldFlow`. -/
theorem neverStep : NeverStep := by
  intro hflow q ρ μ w x hq hρ hx K hK hKD hr
  have hpi := Real.pi_gt_three
  have hq0 : 0 < q := hq.1
  have hcr : crit q < ρ := by unfold crit; linarith [hq.2]
  have hxI : x ∈ Icc (0 : ℝ) (2 * π) := Ioo_subset_Icc_self hx
  let P := OneRadial q ρ μ w x
  obtain ⟨d, hd, p, hp, hscreen⟩ := exists_markAvoid (μ := μ) hq0 hρ hcr
  obtain ⟨η₀, hη₀, B, hB, hBpos, hBspec⟩ := exists_turn_event (μ := μ) hq0 hρ
  -- the sizes
  let m := min (d / 2) (1 / 2)
  have hm : 0 < m := lt_min (half_pos hd) (by norm_num)
  have hmd : m < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hm2 : m ≤ 1 / 2 := min_le_right _ _
  let e := m / tk / 4
  have he : 0 < e := div_pos (div_pos hm tk_pos) (by norm_num)
  have hetk : 3 * e * tk < m := by
    have h : e * tk = m / 4 := by simp only [e]; field_simp [tk_pos.ne']
    nlinarith
  let η := min η₀ e
  have hη : 0 < η := lt_min hη₀ he
  -- the hold
  let δ := min x (2 * π - x) / 2
  have hx' : 0 < min x (2 * π - x) := lt_min hx.1 (by linarith [hx.2])
  have hδ : δ ∈ Ioo 0 π := ⟨half_pos hx', by
    have h1 := min_le_left x (2 * π - x)
    have h2 := min_le_right x (2 * π - x)
    simp only [δ]; linarith⟩
  have hxδ : x ∈ Icc δ (2 * π - δ) := by
    have h1 := min_le_left x (2 * π - x)
    have h2 := min_le_right x (2 * π - x)
    constructor <;> simp only [δ] <;> linarith
  obtain ⟨L₀, hL₀⟩ := hflow w K hK hKD hr e he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_holdGap_near_pi (half_pos hη))
  let L : ℝ≥0 := 1 + (L₀ + N.toNNReal)
  have hL : 0 < L := by dsimp [L]; positivity
  have hLL : L₀ ≤ L := le_self_add.trans le_add_self
  have hNL : N ≤ (L : ℝ) := (Real.le_coe_toNNReal N).trans
    (NNReal.coe_le_coe.2 (le_add_self.trans le_add_self))
  obtain ⟨ε₀, hε₀, hhold⟩ := hL₀ L hLL
  let ε := min ε₀ e
  have hε : 0 < ε := lt_min hε₀ he
  let U : ℝ≥0 := 1 / 100
  let T := U + U
  let cap := L + T
  let τ := levelStop π L cap
  let H := holdEvent L ε η
  have hH : MeasurableSet H := measurableSet_holdEvent ..
  have hHpos : 0 < P {r | r.past L ∈ H} := holdEvent_pos hq0 hρ hδ hε hη hxδ (hN L hNL x)
  have hCpos : 0 < P {r | r.past L ∈ H ∧ r.rest L ∈ B} := by
    apply concat_pos hq0 hρ hxI L hH hB hHpos
    intro r hr
    have hForce' : |r.oneGap L - π| < η := by simpa [Radial.past, Radial.oneGap] using hr.2
    exact hBpos _ _ (hForce'.le.trans (min_le_left _ _))
  let E : Set Hist := cut L ⁻¹' H ∩ turnHistory L T
  have hE : MeasurableSet E := ((measurable_cut L) hH).inter (measurableSet_turnHistory L T)
  have hac : L ≤ cap := le_self_add
  have hae := ae_force_regularity (μ := μ) (w := w) hq0 hρ hxI
  have hcont : ∀ᵐ r ∂P, Continuous r.oneGap := hae.mono fun _ hr => hr.2.1
  have hgood := N20_1G.good hq0 (μ := μ) (w := w) hρ hxI
  have hτpos : 0 < P {r | τ r < cap ∧ r.past (τ r) ∈ E} := by
    refine hCpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hgood, hcont] with r hr hG hmem
    have hWr : Continuous (r.rest L).W := hr.2.2.1.comp (continuous_const.add continuous_id)
    have hGr : Continuous (r.rest L).oneGap := hG.comp (continuous_const.add continuous_id)
    obtain ⟨hspec, hlo, hhi⟩ := hBspec _ hmem.2 hWr hGr
    have hlt : τ r < cap := levelStop_lt_of_crossing hG le_self_add
      (show L + U ≤ cap from by dsimp [cap, T]; gcongr; exact le_self_add) hlo hhi
    have haτ : L ≤ τ r := le_levelStop hac π r
    refine ⟨hlt, ?_, turnHistory_of_turn haτ hlt.le (fun t ht => ?_)⟩
    · change cut L (r.past (τ r)) ∈ H
      rw [cut_past haτ]
      exact hmem.1
    · simpa only [Radial.rest, Radial.oneGap, add_zero] using hspec t ht
  have hpos : 0 < P {r | τ r < cap ∧ r.past (τ r) ∈ E ∧ r.rest (τ r) ∈ markAvoid d} :=
    (ENNReal.mul_pos hp.ne' hτpos.ne').trans_le
      (measure_screen_on_stopped_history hq0 hρ hxI hac hcont (measurableSet_markAvoid d) hscreen hE)
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hgood, hae, N23_1Fin.ae_allGen (μ := μ) (w := w) hq0 hρ hxI, ae_W_zero (μ := μ) (w := w) hq0 hρ hxI,
    ae_valid_rest_at_recordStop hq0 hρ hxI (recordStop_levelStop hcont π hac)]
      with r hr hF hA hW0 hvalid hmem
  obtain ⟨hlife, -, hW, -⟩ := hr
  obtain ⟨-, hG, heq⟩ := hF
  obtain ⟨hτlt, ⟨hHτ, hturn⟩, hmem⟩ := hmem
  have haτ : L ≤ τ r := le_levelStop hac π r
  have hHa : r.past L ∈ H := by
    change cut L (r.past (τ r)) ∈ H at hHτ
    rwa [cut_past haτ] at hHτ
  obtain ⟨htube, hgap⟩ := holdEvent_spec hW hHa
  rw [hW0] at htube
  obtain ⟨hold1, hold2⟩ := hhold r.W hA fun t ht => (htube t ht).trans (min_le_left _ _)
  -- the turn
  let v := τ r - L
  have hv : v ≤ T := tsub_le_iff_right.2 (by simpa [cap, add_comm] using hτlt.le)
  have hav : L + v = τ r := add_tsub_cancel_of_le haτ
  have hv1 : (v : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hv).trans (by norm_num [T, U])
  have hgeom := turnHistory_spec hW hG haτ hτlt.le hturn
  let ψ (u : ℝ) := r.V 0 (L + u.toNNReal)
  have hψ0 : ‖cis (ψ 0) + cis w‖ ≤ 2 * e := by
    have h1 := N20_1T.norm_cis_sub_le (ψ 0) (w + π)
    have h2 : cis (w + π) = -cis w := by
      rw [← cis_mul_cis, show cis π = -1 by simp [cis, Complex.exp_pi_mul_I], mul_neg_one]
    rw [h2, sub_neg_eq_add] at h1
    refine h1.trans ?_
    have h3 : ψ 0 - (w + π) = (r.oneGap L - π) + (r.W L - w) := by
      simp only [ψ, Real.toNNReal_zero, add_zero, Radial.oneGap]; ring
    rw [h3]
    have h4 : η ≤ e := min_le_right _ _
    have h5 : ε ≤ e := min_le_right _ _
    linarith [abs_add_le (r.oneGap L - π) (r.W L - w), htube L le_rfl]
  -- `K` seen during the turn
  have hnear : ∀ t ≤ v, ∀ y ∈ closure D, radialInv r.W (L + t) y ∈ K → ‖y - cis (r.V 0 (L + t))‖ ≤ m := by
    intro t ht y hy hyK
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 v := Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
    have hA' := N28_1Fin.allGen_shift hA L
    rw [RadSew.radialInv_add_closure hW (hA.gen0 L).1 (hA'.gen0 t).1 hy] at hyK
    have h1 := hold2 _ (RadSew.radialInv_mem_closure hA'.cont (hA'.gen0 t).1 hy) hyK
    have hin (u : ℝ≥0) (hu : u ≤ v) : r.oneGap (L + u) ∈ Ioo 0 (2 * π) := by
      have hb := (hgeom u hu).2
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have h2 := turn_near hA'.cont ((NNReal.coe_le_coe.2 ht).trans hv1) (hA'.gen0 t) (ψ := ψ)
      (fun u hu => (force_deriv_on_segment hG heq hL hin u (hsub hu)).mono hsub)
      (fun u hu => (hgeom u.toNNReal (Real.toNNReal_le_iff_le_coe.2 (hsub hu).2)).2) hm2 hy (by
        have h3 := norm_sub_le (radialInv (shiftW r.W L) t y + cis w) (cis (ψ 0) + cis w)
        rw [add_sub_add_right_eq_sub] at h3
        exact (mul_le_mul_of_nonneg_right (by linarith : _ ≤ 3 * e) tk_pos.le).trans_lt hetk)
    simpa only [ψ, Real.toNNReal_coe] using h2
  -- the force point is missed after the turn
  have hmiss : ∀ u, d ≤ ‖radialTip (shiftW r.W (τ r)) u - cis (r.V 0 (τ r))‖ := by
    have h := (missAt_iff (RadSew.continuous_shiftW hW (τ r)) hvalid (by simp [Radial.rest, hlife])).1
      (show r.rest (τ r) ∈ missAt (cis ((r.rest (τ r)).V 0 0)) d from hmem)
    intro u
    have h' : d ≤ ‖radialTip (shiftW r.W (τ r)) u - cis (r.V 0 (τ r + 0))‖ := h u
    rwa [add_zero] at h'
  intro t htK
  rcases le_total t L with h1 | h1
  · exact hold1 t h1 htK
  rcases le_total t (τ r) with h2 | h2
  · obtain ⟨u, rfl⟩ := exists_add_of_le h1
    have hu : u ≤ v := le_of_add_le_add_left (hav.symm ▸ h2)
    have h3 := hnear u hu _ (RadSew.mem_closure_D_cis _) htK
    have hb := (hgeom u hu).2
    have h4 := N20_1J.sep_of_gap (φ := r.oneGap (L + u)) (half_pos Real.pi_pos) ⟨hb.1, by linarith [hb.2]⟩
    have h5 : ‖cis (r.W (L + u)) - cis (r.V 0 (L + u))‖ = ‖1 - cis (r.oneGap (L + u))‖ := by
      rw [show cis (r.W (L + u)) - cis (r.V 0 (L + u)) = cis (r.W (L + u)) * (1 - cis (r.oneGap (L + u))) by
        rw [mul_sub, mul_one, cis_mul_cis, Radial.oneGap, add_sub_cancel], norm_mul, norm_cis, one_mul]
    have h6 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four] at h4
    linarith
  · change radialTip r.W t ∈ K at htK
    rw [N38_6Fin.tip_split hA h2] at htK
    have hA' := N28_1Fin.allGen_shift hA (τ r)
    have h3 := hnear v le_rfl _ (N23_1Fin.tip_mem_closure hA'.cont (hA'.gen0 (t - τ r))) (by rwa [hav])
    rw [hav] at h3
    linarith [hmiss (t - τ r)]

theorem neverBack : NeverBack := neverStep holdFlow

end IGBlueprint.Lib.N37_4Fin
