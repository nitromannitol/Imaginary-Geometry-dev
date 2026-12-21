import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N30_1ArcSphereChart
import IGBlueprint.Lib.N30_1CommonBanks
import InteractingSLE.Foundations.Topology.Schoenflies.Plane

/-! Universal topological flattening (`Flattening`) for any `Passage.localArc` in Node 27.3:
- `AsympLinear H c`: a plane homeomorphism `H : ℂ ≃ₜ ℂ` satisfying `H z / z → c ≠ 0` at `∞`.
- `pairLift_of_asympLinear`: every `AsympLinear` plane homeomorphism admits a global `PairLift univ H L`
  via the rescaling homotopy `H_t(z) = t * H(z / t)` and `N27_2.lift_pairs`.
- `schoenflies_plane_asympLinear`: Schoenflies homeomorphism `H : ℂ ≃ₜ ℂ` for any Jordan curve `Γ`
  whose exterior branch is conformal at `∞` (`E z = p + (g z⁻¹)⁻¹`), hence `AsympLinear` with
  `c = (deriv g 0)⁻¹ ≠ 0`.
- `circleArcFlattener`: explicit compactly supported homeomorphism `Φ : ℂ ≃ₜ ℂ` (`Φ z = z` for
  `‖z‖ ≥ 4`) flattening the upper unit-circle arc `{x + i√(1-x²) | |x| ≤ 1/4}` onto `ℝ + i`.
- `exists_flattening_of_localArc`: every `a.localArc s` admits `F : Flattening` with `F.straight a s`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical
open InteractingSLE.Foundations.Schoenflies InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap

namespace IGBlueprint.Lib.N27_3

open IGBlueprint

/-- Asymptotic linearity of a plane map at infinity with nonzero slope `c`. -/
def AsympLinear (H : ℂ → ℂ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ Tendsto (fun z : ℂ => H z / z) (cobounded ℂ) (𝓝 c)

theorem asympLinear_id : AsympLinear id 1 := by
  refine ⟨one_ne_zero, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz
  simp [div_self hz0]

theorem asympLinear_addRight (a : ℂ) : AsympLinear (fun z => z + a) 1 := by
  refine ⟨one_ne_zero, ?_⟩
  have ha : Tendsto (fun z : ℂ => a / z) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Tendsto (fun z : ℂ => ‖a‖ * ‖z‖⁻¹) (cobounded ℂ) (𝓝 (‖a‖ * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).const_mul ‖a‖
    rw [mul_zero] at hnorm
    exact hnorm.congr fun z => by rw [norm_div, div_eq_mul_inv]
  have h1 : Tendsto (fun z : ℂ => (1 : ℂ) + a / z) (cobounded ℂ) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add ha
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz
  rw [add_div, div_self hz0]

theorem asympLinear_mulLeft {u : ℂ} (hu : u ≠ 0) : AsympLinear (fun z => u * z) u := by
  refine ⟨hu, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz
  rw [mul_div_cancel_right₀ _ hz0]

theorem asympLinear_neg : AsympLinear (fun z : ℂ => -z) (-1) := by
  simpa [neg_one_mul] using asympLinear_mulLeft (neg_ne_zero.2 one_ne_zero)

theorem tendsto_cobounded_of_homeomorph (H : ℂ ≃ₜ ℂ) :
    Tendsto H (cobounded ℂ) (cobounded ℂ) := by
  rw [← isProperMap_iff_tendsto_cocompact, ← Metric.cobounded_eq_cocompact]
  exact H.isProperMap

theorem asympLinear_symm {H : ℂ ≃ₜ ℂ} {c : ℂ} (hH : AsympLinear H c) :
    AsympLinear H.symm c⁻¹ := by
  refine ⟨inv_ne_zero hH.1, ?_⟩
  have hcob := tendsto_cobounded_of_homeomorph H.symm
  have h1 : Tendsto (fun w : ℂ => H (H.symm w) / H.symm w) (cobounded ℂ) (𝓝 c) :=
    hH.2.comp hcob
  have h2 : Tendsto (fun w : ℂ => (w / H.symm w)⁻¹) (cobounded ℂ) (𝓝 c⁻¹) := by
    refine (h1.inv₀ hH.1).congr fun w => ?_
    simp [H.apply_symm_apply]
  exact h2.congr fun w => inv_div w (H.symm w)

theorem asympLinear_comp {H₁ H₂ : ℂ ≃ₜ ℂ} {c₁ c₂ : ℂ}
    (h₁ : AsympLinear H₁ c₁) (h₂ : AsympLinear H₂ c₂) :
    AsympLinear (H₁.trans H₂) (c₂ * c₁) := by
  refine ⟨mul_ne_zero h₂.1 h₁.1, ?_⟩
  have hcob₁ := tendsto_cobounded_of_homeomorph H₁
  have hprod : Tendsto (fun z : ℂ => (H₂ (H₁ z) / H₁ z) * (H₁ z / z)) (cobounded ℂ) (𝓝 (c₂ * c₁)) :=
    (h₂.2.comp hcob₁).mul h₁.2
  refine hprod.congr' ?_
  have hne : ∀ᶠ z in cobounded ℂ, H₁ z ≠ 0 :=
    (hcob₁.eventually (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0)).mono fun z hz =>
      norm_pos_iff.1 hz
  filter_upwards [hne] with z hz
  change (H₂ (H₁ z) / H₁ z) * (H₁ z / z) = H₂ (H₁ z) / z
  rw [div_mul_div_cancel₀ hz]

/-- Every `AsympLinear` homeomorphism of `ℂ` admits a global `PairLift univ H L`
via the rescaling homotopy `H_t(z) = t * H(z / t)` and `N27_2.lift_pairs`. -/
theorem pairLift_of_asympLinear {H : ℂ ≃ₜ ℂ} {c : ℂ} (hH : AsympLinear H c) :
    ∃ L, PairLift univ H L := by
  let Q : unitInterval → ℂ → ℂ → ℂ := fun t z w =>
    if (t : ℝ) = 0 then c
    else ((t : ℂ) * (H (w / (t : ℂ)) - H (z / (t : ℂ)))) / (w - z)
  refine N27_2.lift_pairs H.injective.injOn Q ?_ ?_ ?_ (c := c) ?_ ?_
  · -- `ContinuousOn (fun p => Q p.1 p.2.1 p.2.2) (univ ×ˢ {p | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2})`
    rintro ⟨t, z, w⟩ ⟨_, _, _, hzw⟩
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    by_cases ht0 : (t : ℝ) = 0
    · -- Continuity at `t = 0`: use `‖t' * H(u/t') - c * u‖ ≤ t' * M + η * ‖u‖`!
      have hQ0 : Q t z w = c := by simp [Q, ht0]
      refine ContinuousAt.continuousWithinAt ?_
      rw [Metric.continuousAt_iff, hQ0]
      intro ε hε
      let δ : ℝ := ‖w - z‖ / 2
      have hδ : 0 < δ := half_pos (norm_pos_iff.2 hwz)
      let Rpt : ℝ := max ‖z‖ ‖w‖ + 1
      have hRpt : 1 ≤ Rpt := by linarith [le_max_of_le_left (norm_nonneg z)]
      let η : ℝ := ε * δ / (4 * Rpt + 4)
      have hη : 0 < η := div_pos (mul_pos hε hδ) (by linarith)
      have hev : ∀ᶠ u in cobounded ℂ, ‖H u / u - c‖ < η :=
        hH.2.eventually (Metric.ball_mem_nhds c hη)
      rw [Metric.eventually_cobounded_iff] at hev
      obtain ⟨R₀, hR₀⟩ := hev
      let R : ℝ := max R₀ 1
      have hR : 1 ≤ R := le_max_right _ _
      -- Bound `‖H u - c * u‖` on the compact ball `closedBall 0 R`.
      have hcont_diff : Continuous (fun u : ℂ => ‖H u - c * u‖) :=
        ((H.continuous.sub (continuous_const.mul continuous_id)).norm)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_diff.continuousOn
      let M' : ℝ := max M 1
      have hM' : 1 ≤ M' := le_max_right _ _
      have hbound : ∀ u : ℂ, ‖H u - c * u‖ ≤ M' + η * ‖u‖ := fun u => by
        by_cases hu : ‖u‖ ≤ R
        · have h1 : ‖H u - c * u‖ ≤ M := by
            have := hM u (mem_closedBall_zero_iff.2 hu)
            simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using this
          have h2 : 0 ≤ η * ‖u‖ := mul_nonneg hη.le (norm_nonneg u)
          linarith [le_max_left M (1 : ℝ)]
        · push_neg at hu
          have hu0 : u ≠ 0 := norm_pos_iff.1 (by linarith)
          have hR₀u : R₀ < dist u 0 := by rw [dist_zero_right]; linarith [le_max_left R₀ (1 : ℝ)]
          have hlt := hR₀ u hR₀u
          have hmul : ‖H u - c * u‖ = ‖u‖ * ‖H u / u - c‖ := by
            rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hu0, mul_comm u c]
          rw [hmul]
          have h1 : ‖u‖ * ‖H u / u - c‖ ≤ ‖u‖ * η := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg u)
          linarith [mul_comm ‖u‖ η]
      let ρ : ℝ := min (min (δ / 2) (1 / 2)) (ε * δ / (4 * M'))
      have hρ : 0 < ρ := lt_min (lt_min (half_pos hδ) (by norm_num)) (div_pos (mul_pos hε hδ) (by linarith))
      refine ⟨ρ, hρ, ?_⟩
      rintro ⟨t', z', w'⟩ hdist
      have ht'_dist : |(t' : ℝ) - (t : ℝ)| < ρ := by
        have := lt_of_le_of_lt (Prod.dist_fst_le _ _) hdist
        simpa [Subtype.dist_eq, Real.dist_eq] using this
      have hzw'_dist : dist (z', w') (z, w) < ρ := lt_of_le_of_lt (Prod.dist_snd_le _ _) hdist
      have hz'_dist : ‖z' - z‖ < ρ := by
        simpa [dist_eq_norm] using lt_of_le_of_lt (Prod.dist_fst_le _ _) hzw'_dist
      have hw'_dist : ‖w' - w‖ < ρ := by
        simpa [dist_eq_norm] using lt_of_le_of_lt (Prod.dist_snd_le _ _) hzw'_dist
      have hρ_le_δ2 : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hρ_le_half : ρ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hρ_le_M : ρ ≤ ε * δ / (4 * M') := min_le_right _ _
      rw [ht0, sub_zero, abs_of_nonneg t'.2.1] at ht'_dist
      by_cases ht'0 : (t' : ℝ) = 0
      · simp [Q, ht'0, dist_self, hε]
      · have ht'_pos : 0 < (t' : ℝ) := lt_of_le_of_ne t'.2.1 (Ne.symm ht'0)
        have htc_ne : ((t' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht'0
        have hwz'_ge : δ ≤ ‖w' - z'‖ := by
          have htri : ‖w - z‖ ≤ ‖w - w'‖ + ‖w' - z'‖ + ‖z' - z‖ := by
            calc ‖w - z‖ = ‖(w - w') + ((w' - z') + (z' - z))‖ := by ring_nf
              _ ≤ ‖w - w'‖ + ‖(w' - z') + (z' - z)‖ := norm_add_le _ _
              _ ≤ ‖w - w'‖ + (‖w' - z'‖ + ‖z' - z‖) := by gcongr; exact norm_add_le _ _
              _ = ‖w - w'‖ + ‖w' - z'‖ + ‖z' - z‖ := by ring
          rw [norm_sub_rev w w'] at htri
          linarith
        have hwz'_ne : w' - z' ≠ 0 := norm_pos_iff.1 (hδ.trans_le hwz'_ge)
        have hz'_le : ‖z'‖ ≤ Rpt := by
          have := norm_sub_le_norm_sub_add_norm_sub z' z 0
          simp only [sub_zero] at this
          linarith [le_max_left ‖z‖ ‖w‖]
        have hw'_le : ‖w'‖ ≤ Rpt := by
          have := norm_sub_le_norm_sub_add_norm_sub w' w 0
          simp only [sub_zero] at this
          linarith [le_max_right ‖z‖ ‖w‖]
        have hscaled (u : ℂ) : ‖((t' : ℝ) : ℂ) * H (u / ((t' : ℝ) : ℂ)) - c * u‖ ≤ (t' : ℝ) * M' + η * ‖u‖ := by
          have heq : ((t' : ℝ) : ℂ) * H (u / ((t' : ℝ) : ℂ)) - c * u =
              ((t' : ℝ) : ℂ) * (H (u / ((t' : ℝ) : ℂ)) - c * (u / ((t' : ℝ) : ℂ))) := by
            field_simp [htc_ne]; ring
          rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'_pos.le]
          have hb := hbound (u / ((t' : ℝ) : ℂ))
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht'_pos.le] at hb
          calc (t' : ℝ) * ‖H (u / ((t' : ℝ) : ℂ)) - c * (u / ((t' : ℝ) : ℂ))‖
              ≤ (t' : ℝ) * (M' + η * (‖u‖ / (t' : ℝ))) := mul_le_mul_of_nonneg_left hb ht'_pos.le
            _ = (t' : ℝ) * M' + η * ‖u‖ := by field_simp [ht'_pos.ne']
        have hQ_sub : Q t' z' w' - c =
            ((((t' : ℝ) : ℂ) * H (w' / ((t' : ℝ) : ℂ)) - c * w') -
             (((t' : ℝ) : ℂ) * H (z' / ((t' : ℝ) : ℂ)) - c * z')) / (w' - z') := by
          simp only [Q, if_neg ht'0]
          field_simp [hwz'_ne]
          ring
        rw [dist_eq_norm, hQ_sub, norm_div]
        have hnum : ‖(((t' : ℝ) : ℂ) * H (w' / ((t' : ℝ) : ℂ)) - c * w') -
            (((t' : ℝ) : ℂ) * H (z' / ((t' : ℝ) : ℂ)) - c * z')‖ ≤
            2 * ((t' : ℝ) * M') + 2 * (η * Rpt) := by
          calc _ ≤ ‖((t' : ℝ) : ℂ) * H (w' / ((t' : ℝ) : ℂ)) - c * w'‖ +
                  ‖((t' : ℝ) : ℂ) * H (z' / ((t' : ℝ) : ℂ)) - c * z'‖ := norm_sub_le _ _
            _ ≤ ((t' : ℝ) * M' + η * ‖w'‖) + ((t' : ℝ) * M' + η * ‖z'‖) :=
                add_le_add (hscaled w') (hscaled z')
            _ ≤ ((t' : ℝ) * M' + η * Rpt) + ((t' : ℝ) * M' + η * Rpt) := by
                have := mul_le_mul_of_nonneg_left hw'_le hη.le
                have := mul_le_mul_of_nonneg_left hz'_le hη.le
                linarith
            _ = 2 * ((t' : ℝ) * M') + 2 * (η * Rpt) := by ring
        have htM_lt : (t' : ℝ) * M' < ε * δ / 4 := by
          calc (t' : ℝ) * M' < ρ * M' := mul_lt_mul_of_pos_right ht'_dist (by linarith)
            _ ≤ (ε * δ / (4 * M')) * M' := mul_le_mul_of_nonneg_right hρ_le_M (by linarith)
            _ = ε * δ / 4 := by field_simp [show M' ≠ 0 by linarith]
        have hηR_lt : 2 * (η * Rpt) < ε * δ / 2 := by
          have hden : (0 : ℝ) < 4 * Rpt + 4 := by linarith
          have h1 : 2 * (η * Rpt) = ε * δ * (2 * Rpt / (4 * Rpt + 4)) := by dsimp only [η]; ring
          rw [h1]
          have h2 : 2 * Rpt / (4 * Rpt + 4) < 1 / 2 := by
            rw [div_lt_div_iff₀ hden two_pos]; linarith
          calc ε * δ * (2 * Rpt / (4 * Rpt + 4)) < ε * δ * (1 / 2) :=
                mul_lt_mul_of_pos_left h2 (mul_pos hε hδ)
            _ = ε * δ / 2 := by ring
        calc _ ≤ (2 * ((t' : ℝ) * M') + 2 * (η * Rpt)) / δ :=
              div_le_div₀ (by positivity) hnum hδ hwz'_ge
          _ < (2 * (ε * δ / 4) + ε * δ / 2) / δ :=
              div_lt_div_of_pos_right (by linarith) hδ
          _ = ε := by field_simp [hδ.ne']; ring
    · -- Continuity at `t > 0`: locally equal to a continuous formula!
      refine ContinuousAt.continuousWithinAt ?_
      have hopen : IsOpen {q : unitInterval × ℂ × ℂ | (q.1 : ℝ) ≠ 0 ∧ q.2.2 - q.2.1 ≠ 0} :=
        (isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)).inter
          (isOpen_ne.preimage ((continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)))
      have hmem : (t, z, w) ∈ {q : unitInterval × ℂ × ℂ | (q.1 : ℝ) ≠ 0 ∧ q.2.2 - q.2.1 ≠ 0} :=
        ⟨ht0, hwz⟩
      let g : unitInterval × ℂ × ℂ → ℂ := fun q =>
        (((q.1 : ℝ) : ℂ) * (H (q.2.2 / ((q.1 : ℝ) : ℂ)) - H (q.2.1 / ((q.1 : ℝ) : ℂ)))) / (q.2.2 - q.2.1)
      have hgc : ContinuousAt g (t, z, w) := by
        have htC : ContinuousAt (fun q : unitInterval × ℂ × ℂ => ((q.1 : ℝ) : ℂ)) (t, z, w) :=
          (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
        have htc0 : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
        have hwC : ContinuousAt (fun q : unitInterval × ℂ × ℂ => q.2.2) (t, z, w) :=
          (continuous_snd.comp continuous_snd).continuousAt
        have hzC : ContinuousAt (fun q : unitInterval × ℂ × ℂ => q.2.1) (t, z, w) :=
          (continuous_fst.comp continuous_snd).continuousAt
        have hHw : ContinuousAt (fun q : unitInterval × ℂ × ℂ => H (q.2.2 / ((q.1 : ℝ) : ℂ))) (t, z, w) :=
          H.continuous.continuousAt.comp (hwC.div htC htc0)
        have hHz : ContinuousAt (fun q : unitInterval × ℂ × ℂ => H (q.2.1 / ((q.1 : ℝ) : ℂ))) (t, z, w) :=
          H.continuous.continuousAt.comp (hzC.div htC htc0)
        exact (htC.mul (hHw.sub hHz)).div (hwC.sub hzC) hwz
      refine hgc.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with q hq
      simp only [g, Q, if_neg hq.1]
  · -- Nonvanishing of `Q t z w` for `z ≠ w`
    intro t z _ w _ hzw
    dsimp only [Q]
    split_ifs with ht0
    · exact hH.1
    · have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
      have hdiv_ne : w / ((t : ℝ) : ℂ) ≠ z / ((t : ℝ) : ℂ) := fun he =>
        hzw.symm ((div_left_inj' htc).1 he)
      exact div_ne_zero (mul_ne_zero htc (sub_ne_zero.2 (H.injective.ne hdiv_ne))) (sub_ne_zero.2 hzw.symm)
  · -- Symmetry `Q t z w = Q t w z`
    intro t z w
    dsimp only [Q]
    split_ifs with ht0
    · rfl
    · rw [← neg_div_neg_eq, neg_sub, ← mul_neg, neg_sub]
  · -- Value at `t = 0`
    intro z w; simp [Q]
  · -- Value at `t = 1`
    intro z w _
    simp [Q]

/-- Exterior Schoenflies map that is also asymptotically linear at `∞`, obtained by keeping the
holomorphic derivative `deriv g 0 ≠ 0` from `schoenflies_disc`. -/
theorem schoenflies_exterior_asympLinear {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {p : ℂ} (hp : p ∈ Γᶜ)
    (hb : IsBounded (connectedComponentIn Γᶜ p)) :
    ∃ (E : ℂ → ℂ) (c : ℂ), ContinuousOn E {z | 1 ≤ ‖z‖} ∧ InjOn E {z | 1 ≤ ‖z‖} ∧
      E '' {z | 1 < ‖z‖} = Γᶜ \ connectedComponentIn Γᶜ p ∧ E '' sphere 0 1 = Γ ∧
      Tendsto E (cobounded ℂ) (cobounded ℂ) ∧ AsympLinear E c := by
  set U := connectedComponentIn Γᶜ p with hU
  obtain ⟨-, V, hVo, hVc, -, hd, hun, -⟩ := jordan_split hΓ hp hb
  have hΓc : IsCompact Γ := isCompact_of_isJordanCurve hΓ
  have hUo : IsOpen U := hΓc.isClosed.isOpen_compl.connectedComponentIn
  have hpU : p ∈ U := mem_connectedComponentIn hp
  have hVΓ : V ⊆ Γᶜ := hun ▸ subset_union_right
  have hpV : p ∉ V := fun h => hd.ne_of_mem hpU h rfl
  have hpΓ : p ∉ Γ := hp
  have hVeq : Γᶜ \ U = V := by
    ext z
    constructor
    · rintro ⟨hz, hzU⟩; rw [hun] at hz; exact hz.resolve_left hzU
    · exact fun hz => ⟨hVΓ hz, fun hzU => hd.ne_of_mem hzU hz rfl⟩
  rw [hVeq]
  set K := invAt p
  have himg : ∀ S, K.symm '' S = K ⁻¹' S := fun S => by
    ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun h => ⟨K z, h, K.symm_apply_apply z⟩⟩
  have hK0 : K 0 = p := by simp [K]
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo p hpU
  obtain ⟨R, hR, hRU⟩ := (hb.union hΓc.isBounded).subset_closedBall_lt 0 p
  set ε := R⁻¹
  have hε : 0 < ε := inv_pos.mpr hR
  have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ < ε → K w ∈ V := by
    intro w hw hwR
    have hgt : R < ‖K w - p‖ := by
      simp only [K, invAt_apply, add_sub_cancel_left, norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hw) hR).mp hwR
    have hnot : K w ∉ U ∪ Γ := fun h => (not_le.mpr hgt) (by
      have := hRU h; rwa [mem_closedBall, dist_eq_norm] at this)
    have : K w ∈ U ∪ V := by rw [← hun]; exact fun h => hnot (Or.inr h)
    exact this.resolve_left fun h => hnot (Or.inl h)
  set Γ' := K ⁻¹' Γ
  have hJ' : IsJordanCurve Γ' := by
    rw [show Γ' = K.symm '' Γ from (himg Γ).symm]
    exact isJordanCurve_image hΓ (continuousOn_inv_sub hpΓ) K.symm.injective.injOn
  set W := K ⁻¹' V ∪ ball 0 ε
  have hKV0 : (0 : ℂ) ∉ K ⁻¹' V := by rw [mem_preimage, hK0]; exact hpV
  have hWsub : W ⊆ K ⁻¹' V ∪ {0} := by
    rintro w (hw | hw)
    · exact Or.inl hw
    · by_cases h0 : w = 0
      · exact Or.inr h0
      · exact Or.inl (hfar w h0 (mem_ball_zero_iff.mp hw))
  have hWΓ' : W ⊆ Γ'ᶜ := by
    intro w hw
    rcases hWsub hw with hw | hw
    · exact hVΓ hw
    · rw [mem_singleton_iff.mp hw]; show K 0 ∉ Γ; rw [hK0]; exact hpΓ
  have hKVpre : IsPreconnected (K ⁻¹' V) := by
    rw [← himg]; exact hVc.image _ (continuousOn_inv_sub hpV)
  have hw0 : ((ε / 2 : ℝ) : ℂ) ∈ K ⁻¹' V ∩ ball 0 ε := by
    have hn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact ⟨hfar _ hne (by rw [hn]; linarith), mem_ball_zero_iff.mpr (by rw [hn]; linarith)⟩
  have hWc : IsPreconnected W :=
    hKVpre.union _ hw0.1 hw0.2 (convex_ball (0 : ℂ) ε).isPreconnected
  have hWo : IsOpen W := (isOpen_invAt_preimage hVo hpV).union isOpen_ball
  have hvo : IsOpen (K ⁻¹' (U \ {p})) :=
    isOpen_invAt_preimage (hUo.sdiff isClosed_singleton) fun h => h.2 rfl
  have hdisj : Disjoint W (K ⁻¹' (U \ {p})) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    rcases hWsub hw with hw | hw
    · exact hd.ne_of_mem hw'.1 hw rfl
    · rw [mem_singleton_iff.mp hw] at hw'; exact hw'.2 hK0
  have hcover : Γ'ᶜ ⊆ W ∪ K ⁻¹' (U \ {p}) := by
    intro w hw
    have : K w ∈ U ∪ V := by rw [← hun]; exact hw
    rcases this with hU' | hV'
    · by_cases hKp : K w = p
      · left; right
        have : w = 0 := by rw [← K.symm_apply_apply w, hKp]; simp [K]
        rw [this]; exact mem_ball_self hε
      · exact Or.inr ⟨hU', hKp⟩
    · exact Or.inl (Or.inl hV')
  have h0W : (0 : ℂ) ∈ W := Or.inr (mem_ball_self hε)
  have hccW : connectedComponentIn Γ'ᶜ 0 = W := by
    apply Subset.antisymm
    · exact IsPreconnected.subset_left_of_subset_union hWo hvo hdisj
        ((connectedComponentIn_subset _ _).trans hcover)
        ⟨0, mem_connectedComponentIn (hWΓ' h0W), h0W⟩ isPreconnected_connectedComponentIn
    · exact hWc.subset_connectedComponentIn h0W hWΓ'
  have hWb : IsBounded W := by
    refine IsBounded.union ((isBounded_closedBall (x := (0 : ℂ)) (r := r⁻¹)).subset ?_) isBounded_ball
    intro w hw
    have hw0 : w ≠ 0 := fun h => hKV0 (h ▸ hw)
    have hge : r ≤ ‖w‖⁻¹ := by
      by_contra hlt
      have hball : K w ∈ ball p r := by
        rw [mem_ball, dist_eq_norm]; show ‖p + w⁻¹ - p‖ < r
        rw [add_sub_cancel_left, norm_inv]; exact not_le.mp hlt
      exact hd.ne_of_mem (hrU hball) hw rfl
    rw [mem_closedBall_zero_iff]
    exact (le_inv_comm₀ hr (norm_pos_iff.mpr hw0)).mp hge
  obtain ⟨g, hgc, hgi, hgd, hg0, hgb, hgs⟩ := schoenflies_disc hJ' (hWΓ' h0W) (hccW ▸ hWb)
  rw [hccW] at hgb
  have hinvB : ∀ z : ℂ, 1 ≤ ‖z‖ → z⁻¹ ∈ closedBall (0 : ℂ) 1 ∧ z⁻¹ ≠ 0 := fun z hz =>
    ⟨by rw [mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ hz,
      inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le hz))⟩
  have hgne : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 0 → g w ≠ 0 := fun w hw hw0 h =>
    hw0 (hgi hw (mem_closedBall_self zero_le_one) (h.trans hg0.symm))
  have hinvimg : ∀ S : Set ℂ, (fun z : ℂ => z⁻¹) '' S = (fun z : ℂ => z⁻¹) ⁻¹' S := fun S =>
    congrFun (image_eq_preimage_of_inverse (f := fun z : ℂ => z⁻¹) (g := fun z : ℂ => z⁻¹)
      inv_inv inv_inv) S
  let E : ℂ → ℂ := fun z => K (g z⁻¹)
  have hdg0_ne : deriv g 0 ≠ 0 :=
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hgd (hgi.mono ball_subset_closedBall)
      (mem_ball_self one_pos)
  have hdg0 : HasDerivAt g (deriv g 0) 0 :=
    (hgd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hinv_tendsto : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono fun z hz =>
      inv_ne_zero (norm_pos_iff.1 hz)⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).congr fun z => (norm_inv z).symm
  have hsl : Tendsto (fun z : ℂ => g z⁻¹ / z⁻¹) (cobounded ℂ) (𝓝 (deriv g 0)) := by
    have h1 := hdg0.tendsto_slope_zero.comp hinv_tendsto
    exact h1.congr fun z => by simp [hg0, div_eq_inv_mul]
  have hp_zero : Tendsto (fun z : ℂ => p / z) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).const_mul ‖p‖
    rw [mul_zero] at h1
    exact h1.congr fun z => by rw [norm_div, div_eq_mul_inv]
  have hE_asymp : AsympLinear E (deriv g 0)⁻¹ := by
    refine ⟨inv_ne_zero hdg0_ne, ?_⟩
    have hsum : Tendsto (fun z : ℂ => p / z + (g z⁻¹ / z⁻¹)⁻¹) (cobounded ℂ) (𝓝 (0 + (deriv g 0)⁻¹)) :=
      hp_zero.add (hsl.inv₀ hdg0_ne)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
    have hgz0 : g z⁻¹ ≠ 0 := hgne _ (hinvB z hz.le).1 (hinvB z hz.le).2
    show p / z + (g z⁻¹ / z⁻¹)⁻¹ = (p + (g z⁻¹)⁻¹) / z
    field_simp [hz0, hgz0]
  have hE_cob : Tendsto E (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm := (hE_asymp.2.norm.mul tendsto_norm_cobounded_atTop)
    have hcpos : 0 < ‖(deriv g 0)⁻¹‖ := norm_pos_iff.2 (inv_ne_zero hdg0_ne)
    have htop : Tendsto (fun z : ℂ => ‖E z / z‖ * ‖z‖) (cobounded ℂ) atTop :=
      Filter.Tendsto.pos_mul_atTop hcpos hE_asymp.2.norm tendsto_norm_cobounded_atTop
    refine htop.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz
    rw [norm_div, div_mul_cancel₀ _ hz.ne']
  refine ⟨E, (deriv g 0)⁻¹, ?_, ?_, ?_, ?_, hE_cob, hE_asymp⟩
  · refine (continuousOn_invAt p).comp (hgc.comp (continuousOn_inv₀.mono fun z hz => ?_)
      fun z hz => (hinvB z hz).1) fun z hz => hgne _ (hinvB z hz).1 (hinvB z hz).2
    exact (hinvB z hz).2 ∘ fun h => by rw [h, inv_zero]
  · exact fun z hz w hw h => inv_injective (hgi (hinvB z hz).1 (hinvB w hw).1 (K.injective h))
  · have hcomp : E = K ∘ g ∘ fun z : ℂ => z⁻¹ := rfl
    rw [hcomp, image_comp, image_comp, hinvimg]
    have h1 : (fun z : ℂ => z⁻¹) ⁻¹' {z : ℂ | 1 < ‖z‖} = ball 0 1 \ {0} := by
      ext w; by_cases hw : w = 0
      · simp [hw]
      · simp [hw, norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hw)]
    have h2 : g '' (ball 0 1 \ {0}) = W \ {0} := by
      rw [← hgb]; ext y; constructor
      · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
        exact ⟨mem_image_of_mem g hw, hgne w (ball_subset_closedBall hw) hw0⟩
      · rintro ⟨⟨w, hw, rfl⟩, hy0⟩
        exact ⟨w, ⟨hw, fun hw0 => hy0 (by rw [hw0, hg0])⟩, rfl⟩
    rw [h1, h2]
    ext z; constructor
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      rcases hWsub hw with h | h
      · exact h
      · exact absurd h hw0
    · intro hz
      refine ⟨K.symm z, ⟨Or.inl ?_, ?_⟩, K.apply_symm_apply z⟩
      · simpa using hz
      · intro h0; exact hpV (by rw [← hK0, ← h0, K.apply_symm_apply]; exact hz)
  · have hcomp : E = K ∘ g ∘ fun z : ℂ => z⁻¹ := rfl
    rw [hcomp, image_comp, image_comp, hinvimg]
    have h1 : (fun z : ℂ => z⁻¹) ⁻¹' sphere (0 : ℂ) 1 = sphere 0 1 := by
      ext w; simp [mem_sphere_zero_iff_norm, norm_inv]
    rw [h1, hgs]
    change K '' (K ⁻¹' Γ) = Γ
    exact image_preimage_eq Γ K.surjective

/-- Schoenflies plane homeomorphism that is asymptotically linear at `∞`. -/
theorem schoenflies_plane_asympLinear {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {p : ℂ} (hp : p ∈ Γᶜ)
    (hb : IsBounded (connectedComponentIn Γᶜ p)) :
    ∃ (H : ℂ ≃ₜ ℂ) (c : ℂ), H '' sphere 0 1 = Γ ∧
      H '' ball 0 1 = connectedComponentIn Γᶜ p ∧ H 0 = p ∧ AsympLinear H c := by
  set U := connectedComponentIn Γᶜ p
  obtain ⟨f, hfc, hfi, -, hf0, hfb, hfs⟩ := schoenflies_disc hΓ hp hb
  obtain ⟨E, c, hEc, hEi, hEout, hEs, hEt, hEas⟩ := schoenflies_exterior_asympLinear hΓ hp hb
  set ψ : ℂ → ℂ := fun z => invFunOn f (sphere 0 1) (E z)
  have hEmaps : MapsTo E (sphere 0 1) (f '' sphere 0 1) := by
    rw [hfs, ← hEs]; exact mapsTo_image _ _
  have hfsI : InjOn f (sphere 0 1) := hfi.mono sphere_subset_closedBall
  have hsph1 : sphere (0 : ℂ) 1 ⊆ {z | 1 ≤ ‖z‖} := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz; exact le_of_eq hz.symm
  have hψc : ContinuousOn ψ (sphere 0 1) :=
    (LQGMetric.GM.p412c_invFun_contOn (isCompact_sphere 0 1)
      (hfc.mono sphere_subset_closedBall) hfsI).comp (hEc.mono hsph1) hEmaps
  have hfψ : ∀ z ∈ sphere (0 : ℂ) 1, f (ψ z) = E z := fun z hz => invFunOn_eq (hEmaps hz)
  have hψm : MapsTo ψ (sphere 0 1) (sphere 0 1) := fun z hz => invFunOn_mem (hEmaps hz)
  have hψi : InjOn ψ (sphere 0 1) := fun z hz w hw h =>
    hEi (hsph1 hz) (hsph1 hw) (by rw [← hfψ z hz, ← hfψ w hw, h])
  have hψs : SurjOn ψ (sphere 0 1) (sphere 0 1) := by
    intro w hw
    have : f w ∈ E '' sphere 0 1 := by rw [hEs, ← hfs]; exact mem_image_of_mem f hw
    obtain ⟨z, hz, hzw⟩ := this
    exact ⟨z, hz, hfsI (hψm hz) hw (by rw [hfψ z hz, hzw])⟩
  obtain ⟨Ψ, hΨc, hΨi, hΨn, hΨψ, hΨb, -, hΨs⟩ := alexander_trick hψc hψm hψi hψs
  set H : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then f (Ψ z) else E z
  have hΨcb : ∀ z : ℂ, ‖z‖ ≤ 1 → Ψ z ∈ closedBall 0 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, hΨn]; exact hz
  have hfΨc : ContinuousOn (fun z => f (Ψ z)) {z | ‖z‖ ≤ 1} :=
    hfc.comp hΨc.continuousOn fun z hz => hΨcb z hz
  have hHc : Continuous H := by
    refine continuous_if_le continuous_norm continuous_const hfΨc hEc ?_
    intro z hz
    have hz' : z ∈ sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm]; exact hz
    rw [hΨψ z hz', hfψ z hz']
  have hHin : EqOn H (fun z => f (Ψ z)) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz; simp [H, hz]
  have hHout : EqOn H E {z | 1 < ‖z‖} := fun z hz => by
    simp [H, not_le.mpr (show 1 < ‖z‖ from hz)]
  have himB : H '' ball 0 1 = U := by
    rw [(hHin.mono ball_subset_closedBall).image_eq, ← image_image (g := f), hΨb, hfb]
  have himS : H '' sphere 0 1 = Γ := by
    rw [(hHin.mono sphere_subset_closedBall).image_eq, ← image_image (g := f), hΨs, hfs]
  have himO : H '' {z | 1 < ‖z‖} = Γᶜ \ U := by rw [hHout.image_eq, hEout]
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 → H z ∈ U ∪ Γ := fun z hz => by
    rcases hz.lt_or_eq with hz | hz
    · exact Or.inl (himB ▸ mem_image_of_mem H (mem_ball_zero_iff.mpr hz))
    · exact Or.inr (himS ▸ mem_image_of_mem H (mem_sphere_zero_iff_norm.mpr hz))
  have hout : ∀ z : ℂ, 1 < ‖z‖ → H z ∈ Γᶜ \ U := fun z hz =>
    himO ▸ mem_image_of_mem H (show z ∈ {z : ℂ | 1 < ‖z‖} from hz)
  have hdis : ∀ z w : ℂ, ‖z‖ ≤ 1 → 1 < ‖w‖ → H z ≠ H w := fun z w hz hw h => by
    have h1 := hin z hz; have h2 := hout w hw; rw [h] at h1
    rcases h1 with h1 | h1
    · exact h2.2 h1
    · exact h2.1 h1
  have hHi : Function.Injective H := by
    intro z w h
    rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · rw [hHin (mem_closedBall_zero_iff.mpr hz), hHin (mem_closedBall_zero_iff.mpr hw)] at h
      exact hΨi (hfi (hΨcb z hz) (hΨcb w hw) h)
    · exact absurd h (hdis z w hz hw)
    · exact absurd h.symm (hdis w z hw hz)
    · rw [hHout hz, hHout hw] at h
      exact hEi (le_of_lt hz) (le_of_lt hw) h
  have hHs : Function.Surjective H := by
    intro w
    by_cases hwU : w ∈ U
    · rw [← himB] at hwU; obtain ⟨z, -, hz⟩ := hwU; exact ⟨z, hz⟩
    by_cases hwΓ : w ∈ Γ
    · rw [← himS] at hwΓ; obtain ⟨z, -, hz⟩ := hwΓ; exact ⟨z, hz⟩
    have hwO : w ∈ Γᶜ \ U := ⟨hwΓ, hwU⟩
    rw [← himO] at hwO; obtain ⟨z, -, hz⟩ := hwO; exact ⟨z, hz⟩
  have hHt : Tendsto H (cobounded ℂ) (cobounded ℂ) := by
    refine hEt.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
    exact (hHout hz).symm
  have hHp : IsProperMap H := isProperMap_iff_tendsto_cocompact.mpr
    ⟨hHc, by simpa only [← Metric.cobounded_eq_cocompact] using hHt⟩
  let Hh : ℂ ≃ₜ ℂ := (Equiv.ofBijective H ⟨hHi, hHs⟩).toHomeomorphOfContinuousClosed hHc hHp.isClosedMap
  have hHas : AsympLinear Hh c := by
    refine ⟨hEas.1, hEas.2.congr' ?_⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
    change E z / z = H z / z
    rw [hHout hz]
  refine ⟨Hh, c, himS, himB, ?_, hHas⟩
  show H 0 = p
  have hΨ0 : Ψ 0 = 0 := norm_eq_zero.mp (by rw [hΨn, norm_zero])
  rw [hHin (mem_closedBall_self zero_le_one)]; simp only [hΨ0, hf0]

/-! ### Explicit compactly supported homeomorphism flattening an arc of the unit circle -/

private def arcLiftG (x : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - min (x ^ 2) (1 / 4))) * max 0 (min 1 (2 - 4 * |x|))

private def arcLiftPsi (y : ℝ) : ℝ :=
  max 0 (min 1 (2 - |y - 1|))

private lemma arcLiftG_bounds (x : ℝ) : 0 ≤ arcLiftG x ∧ arcLiftG x ≤ 1 / 2 := by
  have hsq : 3 / 4 ≤ 1 - min (x ^ 2) (1 / 4) := by linarith [min_le_right (x ^ 2) (1 / 4 : ℝ)]
  have hle1 : 1 - min (x ^ 2) (1 / 4) ≤ 1 := by linarith [le_min (sq_nonneg x) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hrt_le : Real.sqrt (1 - min (x ^ 2) (1 / 4)) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle1
  have hrt_ge : 1 / 2 ≤ Real.sqrt (1 - min (x ^ 2) (1 / 4)) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcut0 : 0 ≤ max 0 (min 1 (2 - 4 * |x|)) := le_max_left _ _
  have hcut1 : max 0 (min 1 (2 - 4 * |x|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  refine ⟨mul_nonneg (by linarith) hcut0, ?_⟩
  calc arcLiftG x ≤ (1 - Real.sqrt (1 - min (x ^ 2) (1 / 4))) * 1 :=
        mul_le_mul_of_nonneg_left hcut1 (by linarith)
    _ ≤ 1 / 2 := by linarith

private lemma arcLiftPsi_lipschitz (y₁ y₂ : ℝ) :
    |arcLiftPsi y₂ - arcLiftPsi y₁| ≤ |y₂ - y₁| := by
  have h1 : |min 1 (2 - |y₂ - 1|) - min 1 (2 - |y₁ - 1|)| ≤ |(2 - |y₂ - 1|) - (2 - |y₁ - 1|)| := by
    rw [abs_le]
    have hl := abs_le.1 (le_refl |(2 - |y₂ - 1|) - (2 - |y₁ - 1|)|)
    constructor <;> simp only [sub_le_iff_le_add, le_sub_iff_add_le, min_le_iff, le_min_iff] at * <;>
      by_cases hA : (1 : ℝ) ≤ 2 - |y₂ - 1| <;> by_cases hB : (1 : ℝ) ≤ 2 - |y₁ - 1| <;>
      simp [min_eq_left, min_eq_right, hA, hB, le_of_not_ge] <;> linarith [hl.1, hl.2]
  have h2 : |max 0 (min 1 (2 - |y₂ - 1|)) - max 0 (min 1 (2 - |y₁ - 1|))| ≤
      |min 1 (2 - |y₂ - 1|) - min 1 (2 - |y₁ - 1|)| := by
    by_cases hA : (0 : ℝ) ≤ min 1 (2 - |y₂ - 1|) <;> by_cases hB : (0 : ℝ) ≤ min 1 (2 - |y₁ - 1|) <;>
      simp [max_eq_right, max_eq_left, hA, hB, le_of_not_ge]
    · exact le_rfl
    · rw [abs_of_nonneg hA, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_neg, abs_of_nonneg hB, abs_of_nonpos (by linarith)]; linarith
    · exact abs_nonneg _
  have h3 : |(2 - |y₂ - 1|) - (2 - |y₁ - 1|)| = ||y₁ - 1| - |y₂ - 1|| := by
    have : (2 - |y₂ - 1|) - (2 - |y₁ - 1|) = |y₁ - 1| - |y₂ - 1| := by ring
    rw [this]
  calc |arcLiftPsi y₂ - arcLiftPsi y₁|
      ≤ |min 1 (2 - |y₂ - 1|) - min 1 (2 - |y₁ - 1|)| := h2
    _ ≤ |(2 - |y₂ - 1|) - (2 - |y₁ - 1|)| := h1
    _ = ||y₁ - 1| - |y₂ - 1|| := h3
    _ ≤ |(y₁ - 1) - (y₂ - 1)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |y₂ - y₁| := by rw [sub_sub_sub_cancel_right, abs_sub_comm]

/-- Explicit compactly supported homeomorphism of `ℂ` flattening the upper arc of `sphere 0 1`
around `i` onto the horizontal line `Im z = 1`, equal to `id` for `‖z‖ ≥ 4`. -/
theorem exists_circleArcFlattener :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z : ℂ, 4 ≤ ‖z‖ → Φ z = z) ∧ AsympLinear Φ 1 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, |z.re| ≤ 1 / 4 → 0 ≤ z.im → Φ z = (z.re : ℂ) + Complex.I := by
  let f : ℂ → ℂ := fun z => z + ((arcLiftG z.re * arcLiftPsi z.im : ℝ) : ℂ) * Complex.I
  have hf_cont : Continuous f := by
    unfold f arcLiftG arcLiftPsi
    fun_prop
  have hf_id : ∀ z : ℂ, 4 ≤ ‖z‖ → f z = z := fun z hz => by
    have hcases : (1 / 2 : ℝ) ≤ |z.re| ∨ 2 ≤ |z.im - 1| := by
      by_contra h; push_neg at h
      have hre : z.re ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
      have him : |z.im| < 3 := by
        have := abs_sub_abs_le_abs_sub z.im 1
        simp only [abs_one] at this; linarith
      have him2 : z.im ^ 2 < 9 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
      have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith
    have hzero : arcLiftG z.re * arcLiftPsi z.im = 0 := by
      rcases hcases with hx | hy
      · have : arcLiftG z.re = 0 := by
          unfold arcLiftG
          have h1 : 2 - 4 * |z.re| ≤ 0 := by linarith
          have h2 : min 1 (2 - 4 * |z.re|) ≤ 0 := (min_le_right _ _).trans h1
          rw [max_eq_left h2, mul_zero]
        rw [this, zero_mul]
      · have : arcLiftPsi z.im = 0 := by
          unfold arcLiftPsi
          have h1 : 2 - |z.im - 1| ≤ 0 := by linarith
          have h2 : min 1 (2 - |z.im - 1|) ≤ 0 := (min_le_right _ _).trans h1
          exact max_eq_left h2
        rw [this, mul_zero]
    simp [f, hzero]
  -- For fixed `x`, `y ↦ y + arcLiftG x * arcLiftPsi y` is strictly increasing with slope `≥ 1/2`.
  have hmono_y (x : ℝ) : StrictMono (fun y : ℝ => y + arcLiftG x * arcLiftPsi y) := by
    intro y₁ y₂ hlt
    have hg := arcLiftG_bounds x
    have hlip := arcLiftPsi_lipschitz y₁ y₂
    rw [abs_of_pos (sub_pos.2 hlt)] at hlip
    have hdiff : |arcLiftG x * (arcLiftPsi y₂ - arcLiftPsi y₁)| ≤ (1 / 2) * (y₂ - y₁) := by
      rw [abs_mul, abs_of_nonneg hg.1]
      exact mul_le_mul hg.2 hlip (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 hdiff).1]
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ heq
    have hre : z₁.re = z₂.re := by
      have := congrArg Complex.re heq
      simpa [f] using this
    have him : z₁.im + arcLiftG z₁.re * arcLiftPsi z₁.im = z₂.im + arcLiftG z₂.re * arcLiftPsi z₂.im := by
      have := congrArg Complex.im heq
      simpa [f] using this
    rw [hre] at him
    exact Complex.ext hre ((hmono_y z₂.re).injective him)
  have hf_surj : Function.Surjective f := by
    intro w
    let ψ : ℝ → ℝ := fun y => y + arcLiftG w.re * arcLiftPsi y
    have hψc : Continuous ψ := by unfold ψ arcLiftPsi; fun_prop
    have hψ_bdd : ∀ y, |arcLiftG w.re * arcLiftPsi y| ≤ 1 / 2 := fun y => by
      have hg := arcLiftG_bounds w.re
      have hp0 : 0 ≤ arcLiftPsi y := le_max_left _ _
      have hp1 : arcLiftPsi y ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [abs_of_nonneg (mul_nonneg hg.1 hp0)]
      nlinarith
    have hlo : ψ (w.im - 1) ≤ w.im := by
      have := (abs_le.1 (hψ_bdd (w.im - 1))).2; dsimp only [ψ]; linarith
    have hhi : w.im ≤ ψ (w.im + 1) := by
      have := (abs_le.1 (hψ_bdd (w.im + 1))).1; dsimp only [ψ]; linarith
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by linarith : w.im - 1 ≤ w.im + 1) hψc.continuousOn ⟨hlo, hhi⟩
    refine ⟨⟨w.re, y⟩, Complex.ext (by simp [f]) (by simpa [f, ψ] using hy)⟩
  have hf_cob : Tendsto f (cobounded ℂ) (cobounded ℂ) := by
    refine tendsto_id.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 4] with z hz
    exact (hf_id z hz).symm
  have hf_prop : IsProperMap f := isProperMap_iff_tendsto_cocompact.mpr
    ⟨hf_cont, by simpa only [← Metric.cobounded_eq_cocompact] using hf_cob⟩
  let Φ : ℂ ≃ₜ ℂ := (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).toHomeomorphOfContinuousClosed hf_cont hf_prop.isClosedMap
  have hΦ_as : AsympLinear Φ 1 := by
    refine ⟨one_ne_zero, asympLinear_id.2.congr' ?_⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 4] with z hz
    change z / z = f z / z
    rw [hf_id z hz]
  refine ⟨Φ, hf_id, hΦ_as, ?_⟩
  intro z hz hre him
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := N30_1Arc.re_sq_add_im_sq hz
  have hre2 : z.re ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
  have him_eq : z.im = Real.sqrt (1 - z.re ^ 2) := by
    rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq him]
  have hmin : min (z.re ^ 2) (1 / 4) = z.re ^ 2 := min_eq_left hre2
  have hcut : max 0 (min 1 (2 - 4 * |z.re|)) = 1 := by
    have : 1 ≤ 2 - 4 * |z.re| := by linarith
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hg_val : arcLiftG z.re = 1 - z.im := by
    unfold arcLiftG; rw [hmin, hcut, mul_one, ← him_eq]
  have him_le1 : z.im ≤ 1 := by nlinarith [sq_nonneg z.re]
  have hpsi_val : arcLiftPsi z.im = 1 := by
    unfold arcLiftPsi
    have habs : |z.im - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have : 1 ≤ 2 - |z.im - 1| := by linarith
    rw [min_eq_left this, max_eq_right zero_le_one]
  apply Complex.ext
  · simp [Φ, f]
  · change z.im + arcLiftG z.re * arcLiftPsi z.im = ((z.re : ℂ) + Complex.I).im
    rw [hg_val, hpsi_val]; simp

/-- **Universal Flattening Theorem**: Every local simple arc `a.localArc s` of a `Passage`
admits a global oriented `Flattening` (`F : ℂ ≃ₜ ℂ` with `PairLift univ F L`) straightening `a` at `s`. -/
theorem exists_flattening_of_localArc {a : Passage} {s : ℝ} (h : a.localArc s) :
    ∃ F : Flattening, F.straight a s := by
  obtain ⟨d, hd, hsub, hcont, hinj, _⟩ := h
  -- Reparametrize `a.pos` on `[s - d, s + d]` as a simple arc `w : [0, 1] → ℂ`.
  let w : ℝ → ℂ := fun t => a.pos (s - d + 2 * d * t)
  have hmaps : MapsTo (fun t : ℝ => s - d + 2 * d * t) (Icc 0 1) (Icc (s - d) (s + d)) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hwc : ContinuousOn w (Icc 0 1) :=
    hcont.comp (by fun_prop : Continuous fun t : ℝ => s - d + 2 * d * t).continuousOn hmaps
  have hwi : InjOn w (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ he => by
    have h1 := hinj (hmaps ht₁) (hmaps ht₂) he
    nlinarith [hd]
  have hw_mid : w (1 / 2) = a.pos s := by dsimp only [w]; congr 1; ring
  -- Complete `w` to a Jordan curve `Γ = arc w ∪ arc v`.
  obtain ⟨v, hv, hmeet⟩ := N30_1ArcSphereChart.exists_jordan_completion hwc hwi
  have hw_arc : IsArcFrom w (w 0) (w 1) := ⟨hwc, hwi, rfl, rfl⟩
  let Γ : Set ℂ := arc w ∪ arc v
  have hΓ : IsJordanCurve Γ :=
    ⟨N30_1Arc.loop w v, N30_1Arc.continuousOn_loop hw_arc hv,
      N30_1Arc.injOn_loop hw_arc hv hmeet, N30_1Arc.image_loop hw_arc hv⟩
  obtain ⟨p, hp, -, -, hb, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hΓ
  obtain ⟨H, cH, hHsph, _, _, hHas⟩ := schoenflies_plane_asympLinear hΓ hp hb
  -- `z₀ = H.symm (a.pos s)` lies on `sphere 0 1`.
  have ha_mem_Γ : a.pos s ∈ Γ := Or.inl ⟨1 / 2, by norm_num, hw_mid⟩
  have hz₀_sph : H.symm (a.pos s) ∈ sphere (0 : ℂ) 1 := by
    have : a.pos s ∈ H '' sphere 0 1 := hHsph.symm ▸ ha_mem_Γ
    obtain ⟨z₀, hz₀, hHz₀⟩ := this
    rwa [← hHz₀, H.symm_apply_apply]
  have hz₀_norm : ‖H.symm (a.pos s)‖ = 1 := mem_sphere_zero_iff_norm.1 hz₀_sph
  have hz₀_ne : H.symm (a.pos s) ≠ 0 := norm_pos_iff.1 (by linarith)
  let u : ℂ := Complex.I / H.symm (a.pos s)
  have hu_ne : u ≠ 0 := div_ne_zero Complex.I_ne_zero hz₀_ne
  have hu_norm : ‖u‖ = 1 := by rw [norm_div, Complex.norm_I, hz₀_norm, div_one]
  -- Compose `H.symm` → rotate by `u` → apply `Φ` → subtract `I`.
  obtain ⟨Φ, _, hΦas, hΦflat⟩ := exists_circleArcFlattener
  let Rrot : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ u hu_ne
  let Tshift : ℂ ≃ₜ ℂ := Homeomorph.addRight (-Complex.I)
  let G₁ : ℂ ≃ₜ ℂ := ((H.symm.trans Rrot).trans Φ).trans Tshift
  have hG₁_as : AsympLinear G₁ (1 * (1 * (u * cH⁻¹))) :=
    asympLinear_comp (asympLinear_comp (asympLinear_comp (asympLinear_symm hHas)
      (asympLinear_mulLeft hu_ne)) hΦas) (asympLinear_addRight (-Complex.I))
  have hG₁_0 : G₁ (a.pos s) = 0 := by
    change Φ (u * H.symm (a.pos s)) + -Complex.I = 0
    have hmul : u * H.symm (a.pos s) = Complex.I := div_mul_cancel₀ Complex.I hz₀_ne
    rw [hmul, hΦflat Complex.I (by simp [mem_sphere_zero_iff_norm]) (by norm_num) (by norm_num)]
    simp
  -- For `t` in a small neighborhood of `s`, `u * H.symm (a.pos t) ∈ sphere 0 1` near `I`.
  have hζ_cont : ContinuousOn (fun t : ℝ => u * H.symm (a.pos t)) (Icc (s - d) (s + d)) :=
    (continuous_const.mul H.symm.continuous).comp_continuousOn hcont
  have hζ_at_s : ContinuousAt (fun t : ℝ => u * H.symm (a.pos t)) s :=
    hζ_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hζ_s : u * H.symm (a.pos s) = Complex.I := div_mul_cancel₀ Complex.I hz₀_ne
  have hnear : ∀ᶠ t in 𝓝 s, |(u * H.symm (a.pos t)).re| < 1 / 4 ∧ 0 < (u * H.symm (a.pos t)).im := by
    have h1 : ∀ᶠ t in 𝓝 s, |(u * H.symm (a.pos t)).re| < 1 / 4 := by
      have hc : ContinuousAt (fun t : ℝ => |(u * H.symm (a.pos t)).re|) s :=
        continuous_abs.continuousAt.comp (Complex.continuous_re.continuousAt.comp hζ_at_s)
      exact hc.eventually (gt_mem_nhds (by rw [hζ_s]; norm_num))
    have h2 : ∀ᶠ t in 𝓝 s, 0 < (u * H.symm (a.pos t)).im := by
      have hc : ContinuousAt (fun t : ℝ => (u * H.symm (a.pos t)).im) s :=
        Complex.continuous_im.continuousAt.comp hζ_at_s
      exact hc.eventually (lt_mem_nhds (by rw [hζ_s]; norm_num))
    exact h1.and h2
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.1 hnear
  let δ' : ℝ := min (δ / 2) d
  have hδ' : 0 < δ' := lt_min (half_pos hδ) hd
  have hδ'_le_d : δ' ≤ d := min_le_right _ _
  have hIcc_sub : Icc (s - δ') (s + δ') ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hG₁_im : ∀ t ∈ Icc (s - δ') (s + δ'), (G₁ (a.pos t)).im = 0 := fun t ht => by
    have hdt : dist t s < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (δ / 2) d]
    have hnt := hδ_ball hdt
    have ht_mem_Γ : a.pos t ∈ Γ := by
      left
      let τ : ℝ := (t - (s - d)) / (2 * d)
      refine ⟨τ, ⟨div_nonneg (by linarith [(hIcc_sub ht).1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [(hIcc_sub ht).2])⟩, ?_⟩
      dsimp only [w, τ]; congr 1; field_simp [hd.ne']; ring
    have hHsph_t : H.symm (a.pos t) ∈ sphere (0 : ℂ) 1 := by
      have : a.pos t ∈ H '' sphere 0 1 := hHsph.symm ▸ ht_mem_Γ
      obtain ⟨ζ, hζ, hHζ⟩ := this; rwa [← hHζ, H.symm_apply_apply]
    have hζ_sph : u * H.symm (a.pos t) ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, hu_norm, mem_sphere_zero_iff_norm.1 hHsph_t, mul_one]
    change (Φ (u * H.symm (a.pos t)) + -Complex.I).im = 0
    rw [hΦflat _ hζ_sph hnt.1.le hnt.2.le]
    simp
  have hre_cont : ContinuousOn (fun t => (G₁ (a.pos t)).re) (Icc (s - δ') (s + δ')) :=
    Complex.continuous_re.comp_continuousOn (G₁.continuous.comp_continuousOn (hcont.mono hIcc_sub))
  have hre_inj : InjOn (fun t => (G₁ (a.pos t)).re) (Icc (s - δ') (s + δ')) := fun t₁ ht₁ t₂ ht₂ he =>
    hinj (hIcc_sub ht₁) (hIcc_sub ht₂)
      (G₁.injective (Complex.ext he ((hG₁_im t₁ ht₁).trans (hG₁_im t₂ ht₂).symm)))
  rcases hre_cont.strictMonoOn_of_injOn_Icc' (by linarith : s - δ' ≤ s + δ') hre_inj with hmono | hanti
  · obtain ⟨L, hL⟩ := pairLift_of_asympLinear hG₁_as
    exact ⟨⟨G₁, L⟩, hL, hG₁_0, Icc (s - δ') (s + δ'), Icc_mem_nhds (by linarith) (by linarith), hmono, hG₁_im⟩
  · let G₂ : ℂ ≃ₜ ℂ := G₁.trans (Homeomorph.neg ℂ)
    have hG₂_as : AsympLinear G₂ (-1 * (1 * (1 * (u * cH⁻¹)))) :=
      asympLinear_comp hG₁_as asympLinear_neg
    obtain ⟨L, hL⟩ := pairLift_of_asympLinear hG₂_as
    refine ⟨⟨G₂, L⟩, hL, ?_, Icc (s - δ') (s + δ'), Icc_mem_nhds (by linarith) (by linarith), ?_, ?_⟩
    · change -(G₁ (a.pos s)) = 0; rw [hG₁_0, neg_zero]
    · intro t₁ ht₁ t₂ ht₂ hlt
      change -(G₁ (a.pos t₁)).re < -(G₁ (a.pos t₂)).re
      exact neg_lt_neg (hanti ht₁ ht₂ hlt)
    · intro t ht
      change -(G₁ (a.pos t)).im = 0
      rw [hG₁_im t ht, neg_zero]

/-- Local containment of a simple arc in the real line is locally an equality with that line
(acyclic copy of `N30_1RecordedFlattening.exists_real_bank_of_local_line`, strictly below `S27Arrival`). -/
theorem exists_real_bank_of_local_line {w : ℝ → ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (f : ℂ ≃ₜ ℂ) (h0 : f (w t) = 0)
    (hline : ∀ᶠ u in 𝓝 t, (f (w u)).im = 0) :
    ∃ N : Set ℂ, IsOpen N ∧ w t ∈ N ∧ ∀ z ∈ N, z ∈ arc w ↔ (f z).im = 0 := by
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 (hline.and (isOpen_Ioo.mem_nhds ht))
  let a := t - δ / 2
  let b := t + δ / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hsub : Icc a b ⊆ ball t δ := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b] at hu
    constructor <;> linarith [hu.1, hu.2]
  have hN (u : ℝ) (hu : u ∈ Icc a b) : (f (w u)).im = 0 ∧ u ∈ Ioo (0 : ℝ) 1 := hδsub (hsub hu)
  have ha : 0 ≤ a := (hN a ⟨le_rfl, hab.le⟩).2.1.le
  have hb : b ≤ 1 := (hN b ⟨hab.le, le_rfl⟩).2.2.le
  let x (u : ℝ) := (f (w u)).re
  have hxc : ContinuousOn x (Icc a b) := Complex.continuous_re.comp_continuousOn
    (f.continuous.comp_continuousOn (hwc.mono (Icc_subset_Icc ha hb)))
  have hxi : InjOn x (Icc a b) := by
    intro u hu v hv he
    exact hwi (Icc_subset_Icc ha hb hu) (Icc_subset_Icc ha hb hv) (f.injective
      (Complex.ext he ((hN u hu).1.trans (hN v hv).1.symm)))
  have hxt : x t = 0 := by simp [x, h0]
  have hRange : ∃ ε > (0 : ℝ), Ioo (-ε) ε ⊆ x '' Icc a b := by
    rcases hxc.strictMonoOn_of_injOn_Icc' hab.le hxi with h | h
    · have hl := h (left_mem_Icc.2 hab.le) ⟨hat.le, htb.le⟩ hat
      have hr := h ⟨hat.le, htb.le⟩ (right_mem_Icc.2 hab.le) htb
      rw [hxt] at hl hr
      refine ⟨min (-(x a)) (x b), lt_min (neg_pos.2 hl) hr, ?_⟩
      intro y hy
      exact intermediate_value_Icc hab.le hxc ⟨by linarith [min_le_left (-(x a)) (x b), hy.1],
        hy.2.le.trans (min_le_right _ _)⟩
    · have hl := h (left_mem_Icc.2 hab.le) ⟨hat.le, htb.le⟩ hat
      have hr := h ⟨hat.le, htb.le⟩ (right_mem_Icc.2 hab.le) htb
      rw [hxt] at hl hr
      refine ⟨min (-(x b)) (x a), lt_min (neg_pos.2 hr) hl, ?_⟩
      intro y hy
      exact intermediate_value_Icc' hab.le hxc ⟨by linarith [min_le_left (-(x b)) (x a), hy.1],
        hy.2.le.trans (min_le_right _ _)⟩
  obtain ⟨ε, hε, hx⟩ := hRange
  obtain ⟨M, hMo, htM, hMe⟩ := N30_1CommonBanks.exists_local_subarc hwc hwi ha hab hb
    (show w t ∈ w '' Ioo a b from ⟨t, ⟨hat, htb⟩, rfl⟩)
  let N := M ∩ f ⁻¹' (Complex.re ⁻¹' Ioo (-ε) ε)
  have hNo : IsOpen N := hMo.inter ((isOpen_Ioo.preimage Complex.continuous_re).preimage f.continuous)
  refine ⟨N, hNo, ⟨htM, by change x t ∈ Ioo (-ε) ε; rw [hxt]; exact ⟨neg_neg_of_pos hε, hε⟩⟩, ?_⟩
  intro z hz
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := (hMe z hz.1).1 h
    exact (hN u hu).1
  · intro h
    obtain ⟨u, hu, he⟩ := hx hz.2
    have heq : w u = z := f.injective (Complex.ext he ((hN u hu).1.trans h.symm))
    exact (hMe z hz.1).2 ⟨u, hu, heq⟩

end IGBlueprint.Lib.N27_3
