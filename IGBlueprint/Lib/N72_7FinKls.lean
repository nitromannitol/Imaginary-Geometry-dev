import IGBlueprint.Lib.N72_7FinKlsEvt

/-!
# Node 72.7: `LandStep`

At the critical weight the gap closes exactly at the mark. `lnd_end`: without a bad landing after a rational time (`Bad`), the tip of the closing time `σ`, seen at a rational time `q` close to `σ`,
is the mark, with no extra turn since both are close to the driver of the time `σ`. The backward flow of the mark (`mark_step`) brings this to the given time `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kls

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (coverStep coverStep_comp coverStep_deck continuousOn_coverStep)
open IGBlueprint.Lib.N35_2Fin (visitStop_val visitStop_le_iff le_visitStop)
open IGBlueprint.Lib.N64_7Fin (step_self)
open IGBlueprint.Lib.N72_7Fin.Kfa (Bas Lnd LandStep mark_step bas_ae)
open IGBlueprint.Lib.RadSew (shiftW)

/-- **One path.** -/
theorem lnd_end {r : Radial} (h : Bas r) (e : Side) (hN : ∀ (q : ℚ) (n : ℕ), r ∉ Bad e (q : ℝ).toNNReal n) {u σ : ℝ≥0} (hu : u < σ)
    (hin : ∀ s ∈ Ico u σ, r.oneGap s ∈ Ioo 0 (2 * π)) (hσ : r.oneGap σ = endv e) : coverStep r.W u σ (r.W σ : ℂ) = ((r.W u + r.oneGap u - endv e : ℝ) : ℂ) := by
  have hp := Real.pi_gt_three
  have hA := h.gen
  have hF := Kfa.force h
  -- the times near `σ`
  have c1 : ∀ᶠ s in 𝓝 σ, |r.W s - r.W σ| < π / 32 := (((hA.cont.sub continuous_const).abs).tendsto' σ 0 (by simp)).eventually (gt_mem_nhds (by positivity))
  have c2 : ∀ᶠ s in 𝓝 σ, |r.oneGap s - endv e| < 1 / 2 := (((hF.cont.sub continuous_const).abs).tendsto' σ 0 (by simp [hσ])).eventually (gt_mem_nhds (by norm_num))
  have c3 : ∀ᶠ s in 𝓝[≤] σ, ‖coverStep r.W s σ (r.W σ : ℂ) - r.W σ‖ < 1 := by
    have h1 : Tendsto (fun s => ‖coverStep r.W s σ (r.W σ : ℂ) - r.W σ‖) (𝓝[≤] σ) (𝓝 ‖coverStep r.W σ σ (r.W σ : ℂ) - r.W σ‖) :=
      (((continuousOn_coverStep hA σ (z := (r.W σ : ℂ)) (by simp)) σ self_mem_Iic).tendsto.sub_const (r.W σ : ℂ)).norm
    rw [step_self hA, sub_self, norm_zero] at h1
    exact h1.eventually (gt_mem_nhds one_pos)
  obtain ⟨δ, hδ, c4⟩ := Metric.eventually_nhds_iff.1 ((c1.and c2).and (eventually_nhdsWithin_iff.1 c3))
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hlen : (len n : ℝ) < δ := by
    unfold len; push_cast
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn
    nlinarith
  have hl0 : (0 : ℝ) < len n := by unfold len; push_cast; positivity
  have huR : (u : ℝ) < σ := NNReal.coe_lt_coe.2 hu
  obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn (show max (u : ℝ) (σ - len n) < σ from max_lt huR (by linarith))
  have hq3 : (u : ℝ) < q' := (le_max_left _ _).trans_lt hq1
  have hq4 : (σ : ℝ) - len n < q' := (le_max_right _ _).trans_lt hq1
  set q := (q' : ℝ).toNNReal with hqd
  have hqc : (q : ℝ) = q' := Real.coe_toNNReal _ (u.2.trans hq3.le)
  have huq : u < q := NNReal.coe_lt_coe.1 (by rw [hqc]; exact hq3)
  have hqσ : q < σ := NNReal.coe_lt_coe.1 (by rw [hqc]; exact hq2)
  have hnear : ∀ v ≤ len n, dist (q + v) σ < δ := fun v hv => by
    have h1 : (v : ℝ) ≤ len n := NNReal.coe_le_coe.2 hv
    have h2 : (0 : ℝ) ≤ v := v.2
    rw [NNReal.dist_eq, NNReal.coe_add, hqc, abs_lt]; constructor <;> linarith
  have c5 := fun v hv => c4 (hnear v hv)
  have c6 := c5 0 bot_le
  rw [add_zero] at c6
  obtain ⟨⟨d1, d2⟩, d3⟩ := c6
  have d3 := d3 hqσ.le
  have hgin := hin q ⟨huq.le, hqσ⟩
  -- the closing time
  have hσT : σ < q + len n := NNReal.coe_lt_coe.1 (by rw [NNReal.coe_add, hqc]; linarith)
  have hclo : clo e q n r = σ := by
    refine le_antisymm ((visitStop_le_iff hF.cont hσT).2 ⟨σ, ⟨hqσ.le, le_rfl⟩, hσ⟩) (not_lt.1 fun hlt => ?_)
    have h1 : r.oneGap (clo e q n r) = endv e := visitStop_val hF.cont (hlt.trans hσT)
    have h2 := hin _ ⟨huq.le.trans (le_visitStop le_self_add), hlt⟩
    change r.oneGap (clo e q n r) ∈ _ at h2
    rw [h1] at h2
    cases e
    · exact lt_irrefl _ h2.2
    · exact lt_irrefl _ h2.1
  -- the tip is the mark
  have htip : radialTip (shiftW r.W q) (σ - q) = cis (r.V 0 q) := by
    by_contra hne
    refine hN q' n ⟨?_, hgin, fun v hv => ?_, fun v hv => ?_, ?_⟩
    · show clo e q n r < q + len n
      rw [hclo]; exact hσT
    · have h1 := abs_lt.1 (c5 v hv).1.1
      have h2 := abs_lt.1 d1
      rw [abs_le]; constructor <;> linarith
    · have h1 := abs_lt.1 (c5 v hv).1.2
      cases e
      · have h2 : endv .left = 2 * π := rfl
        rw [h2] at h1
        show 5 * π / 4 ≤ r.oneGap (q + v); linarith
      · have h2 : endv .right = 0 := rfl
        rw [h2] at h1
        show r.oneGap (q + v) ≤ 3 * π / 4; linarith
    · show radialTip (shiftW r.W q) (clo e q n r - q) ≠ cis (r.V 0 q)
      rw [hclo]; exact hne
  have hV : r.V 0 q = r.W q + r.oneGap q := by unfold Radial.oneGap; ring
  obtain ⟨m, hm⟩ : ∃ m : ℤ, coverStep r.W q σ (r.W σ : ℂ) = ((r.W q + r.oneGap q : ℝ) : ℂ) + 2 * π * m := by
    have hAq := N28_1Fin.allGen_shift hA q
    have h1 : coverStep r.W q σ (r.W σ : ℂ) = radialCoverTip (shiftW r.W q) (σ - q) := by
      unfold radialCoverTip coverStep
      rw [show shiftW r.W q (σ - q) = r.W σ by unfold shiftW; rw [add_tsub_cancel_of_le hqσ.le]]
    rw [h1]
    refine N23_1.deck_eq_of_cover_exp_eq ?_
    rw [radialCoverTip_exp hAq.cont (hAq.gen0 _), htip, hV, N23_1Fin.cis_eq_exp]
  have hm' : (2 * π * m + endv e : ℝ) = 0 := by
    have h1 : ‖((r.W q + r.oneGap q + 2 * π * m - r.W σ : ℝ) : ℂ)‖ < 1 := by
      have h2 := d3; rw [hm] at h2
      convert h2 using 2; push_cast; ring
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    have h2 := abs_lt.1 d1
    have h3 := abs_lt.1 d2
    have h4 : |2 * π * m + endv e| < 2 := by
      have := Real.pi_lt_d2
      rw [abs_lt]; constructor <;> linarith
    have hint : ∀ j : ℤ, |2 * π * (j : ℝ)| < 2 → j = 0 := fun j hj => by
      by_contra hne
      have h5 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hj
      nlinarith
    cases e with
    | left =>
      have h5 : (2 * π * m + endv .left : ℝ) = 2 * π * ((m + 1 : ℤ) : ℝ) := by push_cast; show 2 * π * m + 2 * π = _; ring
      rw [h5] at h4 ⊢; rw [hint _ h4]; simp
    | right =>
      have h5 : (2 * π * m + endv .right : ℝ) = 2 * π * (m : ℝ) := by show 2 * π * m + 0 = _; ring
      rw [h5] at h4 ⊢; rw [hint _ h4]; simp
  rw [coverStep_comp hA huq.le hqσ.le (by simp), hm, coverStep_deck hA, mark_step h huq.le fun s hs => hin s ⟨hs.1, hs.2.trans_lt hqσ⟩]
  have h6 : ((2 * π * m : ℝ) : ℂ) = ((-endv e : ℝ) : ℂ) := by congr 1; linarith
  push_cast at h6 ⊢
  rw [h6]; ring

/-- **`LandStep`**: at the critical weight the gap closes exactly at the mark. -/
theorem landStep : LandStep := by
  intro K μ hK
  have hc : -2 < crit K := by unfold crit; linarith
  filter_upwards [bas_ae (μ := μ) (by linarith : (0 : ℝ) < K) hc, ae_all_iff.2 fun q : ℚ => ae_all_iff.2 fun n : ℕ => bad_null (μ := μ) hK .left (q : ℝ).toNNReal n,
    ae_all_iff.2 fun q : ℚ => ae_all_iff.2 fun n : ℕ => bad_null (μ := μ) hK .right (q : ℝ).toNNReal n] with r h h1 h2 u σ hu hin hσ
  rcases hσ with hσ | hσ
  · rw [hσ]; exact lnd_end h .right h2 hu hin hσ
  · rw [hσ]; exact lnd_end h .left h1 hu hin hσ

end IGBlueprint.Lib.N72_7Fin.Kls
