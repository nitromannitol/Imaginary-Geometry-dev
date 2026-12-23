import IGBlueprint.Lib.N72_7FinCwaRng
import IGBlueprint.Lib.N48_5FinExt

/-!
# Node 72.7, `CcpPic`: the wall beyond the last mark

`line_cover`: along a line of the boundary flow the lifted map goes from the end to the start. `Tim`: the picture at a time `v` shortly before the collision. The path from `v`
lands at the last mark, and the points just above the lifted tip come from points of the wall just above the last mark, which the path does not touch. `tim_of`: all late times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good all_offset)
open IGBlueprint.Lib.N49_3Fin (Marks2 Flow Free)
open IGBlueprint.Lib.N48_5Fin.Ext (Line)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep)
open IGBlueprint.Lib.RadSew (shiftW)

variable {W : Angle}

/-- **The lifted map along a line.** -/
theorem line_cover (hA : AllGen W) {τ : ℝ≥0} {α : ℝ} {θ : ℝ → ℝ} (h : Line W τ α θ) : radialCoverInv W τ (θ τ) = α := by
  have hw : Continuous fun r : ℝ => W r.toNNReal := hA.cont.comp continuous_real_toNNReal
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) τ := ⟨le_rfl, τ.2⟩
  have hTm : (τ : ℝ) ∈ Icc (0 : ℝ) τ := ⟨τ.2, le_rfl⟩
  have hs : ∀ r ∈ Icc (0 : ℝ) τ, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := fun r hr =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(h.gap r hr).1]) (by linarith [(h.gap r hr).2])).ne'
  have h1 := N20_2.radialInv_cis_of_flow hw.continuousOn (hA.gen0 τ).1 (Θ := θ) (fun r hr => by
    have := h.flow r hr
    rwa [show Real.cot ((θ r - W r.toNNReal) / 2) = -Real.cot ((W r.toNNReal - θ r) / 2) by
      rw [show (W r.toNNReal - θ r) / 2 = -((θ r - W r.toNNReal) / 2) by ring]; simp [Real.cot_eq_cos_div_sin, div_neg]] at this) hs
  rw [h.zero] at h1
  have hF := N64_1Fin.exp_inv hA τ (θ τ)
  rw [h1, ← N64_1Fin.cis_I] at hF
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hF
  have h2 : radialCoverInv W τ (θ τ) = ((α + 2 * π * n : ℝ) : ℂ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    rw [hn]; push_cast; ring
  have hno : ∀ u ≤ τ, radialTip W u ≠ cis (α + 2 * π * n) := fun u hu e => by
    refine (h.free hA).1 u hu (e.trans ?_)
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    push_cast; ring
  obtain ⟨η, e0, e1, e2, e3⟩ := N72_3Fin.Roo.acc_flow hA hno h2
  obtain ⟨k, hk⟩ := N72_3Fin.Roo.sheet (g := fun x => η x - W x.toNNReal) (ContinuousOn.sub (fun x hx => (e2 x hx).continuousWithinAt) hw.continuousOn) e3
  have hpi := Real.pi_pos
  have a1 := hk _ hTm
  have a2 := hk _ h0m
  have b1 := h.gap _ hTm
  have b2 := h.gap _ h0m
  simp only [e0, e1] at a1 a2
  rw [h.zero] at b2
  have i1 : ∀ m : ℤ, ∀ {x : ℝ}, x ∈ Ioo (2 * π * m) (2 * π * (m + 1)) → x ∈ Ioo 0 (2 * π) → m = 0 := fun m x c1 c2 => by
    have d1 : (m : ℝ) < 1 := by by_contra! hc; nlinarith [c1.1, c2.2]
    have d2 : (-1 : ℝ) < m := by by_contra! hc; nlinarith [c1.2, c2.1]
    have d1' : m < 1 := by exact_mod_cast d1
    have d2' : -1 < m := by exact_mod_cast d2
    omega
  have k0 := i1 k a1 b1
  subst k0
  have n0 : n = 0 := by
    refine i1 n (x := α + 2 * π * n - W (0 : ℝ).toNNReal) ⟨?_, ?_⟩ ?_
    · linarith [b2.1]
    · linarith [b2.2]
    · simpa using a2
  rw [h2, n0]; simp

/-- A flow in the sheet is a line. -/
theorem line_of (hW : Continuous W) {τ : ℝ≥0} {x : ℝ → ℝ} (h : Flow (fun r => W r.toNNReal) x τ) (hg : ∀ r ∈ Icc (0 : ℝ) τ, x r - W r.toNNReal ∈ Ioo 0 (2 * π)) :
    Line W τ (x 0) x := by
  have hw : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  obtain ⟨ε, hε, h1⟩ := N58_1Fin.gap_unif (g := fun r => x r - W r.toNNReal) τ.coe_nonneg (h.cont.sub hw.continuousOn) hg
  exact ⟨rfl, fun r hr => h.deriv hw.continuousOn (a := 0) ⟨le_rfl, τ.2⟩ hε.1 (show 2 * π - ε < 2 * π by linarith [hε.1]) h1 hr, hg⟩

variable {p : ConeProfile} {r : Radial}

/-- **The picture at a late time.** -/
structure Tim (p : ConeProfile) (r : Radial) (v : ℝ≥0) : Prop where
  lt : v < T p r
  low : r.W v < r.V (lst p) v
  top : ∀ u ∈ Ico v (T p r), r.V (lst p) u < r.W u + 2 * π
  tip : coverStep r.W v (T p r) (r.W (T p r)) = ((r.V (lst p) v : ℝ) : ℂ)
  /-- The points above the lifted tip come from the wall. -/
  wall : ∃ η : ℝ → ℝ, ∀ ξ ∈ Ioo (r.W (T p r)) (r.W (T p r) + π), coverStep r.W v (T p r) (ξ : ℂ) = ((η ξ : ℝ) : ℂ) ∧
    r.V (lst p) v < η ξ ∧ η ξ < r.W v + 2 * π ∧ Free (shiftW r.W v) (T p r - v) (η ξ)

/-- The last mark from the time `v` on. -/
theorem last_flow (h : Good p r) {v q : ℝ≥0} (hvq : v ≤ q) :
    Flow (fun x => shiftW r.W v x.toNNReal) (fun x => r.V (lst p) (v + x.toNNReal)) ((q - v : ℝ≥0) : ℝ) := by
  have h1 := (good_marks h).flowQ h.sound.gen.cont q
  have h2 : ((q - v : ℝ≥0) : ℝ) = q - v := NNReal.coe_sub hvq
  rw [h2]
  exact N61_2Fin.flow_shift h1 ⟨v.2, NNReal.coe_le_coe.2 hvq⟩ (fun x hx => by rw [RadSew.toNNReal_add hx.1]; rfl) (fun x hx => by rw [RadSew.toNNReal_add hx.1])

/-- **All late times.** -/
theorem tim_of (h : Good p r) (hl : ∀ v₀ < T p r, ∃ q, v₀ < q ∧ q < T p r ∧ coverStep r.W q (T p r) (r.W (T p r)) = ((r.V (lst p) q : ℝ) : ℂ)) :
    ∃ v₀ < T p r, ∀ v, v₀ < v → v < T p r → Tim p r v := by
  have hA := h.sound.gen
  have hM := good_marks h
  have hpi := Real.pi_gt_three
  set τ := T p r with hτ
  have hT0 : 0 < τ := h.sound.pos
  have hful : r.V (lst p) τ - r.W τ = 0 := by
    have := h.full (N72_3Fin.i1 p)
    unfold Radial.gap at this
    rwa [all_offset, add_zero] at this
  have h1 : ∀ᶠ t in 𝓝 τ, |r.W t - r.W τ| < π / 32 := by
    have := hA.cont.continuousAt (x := τ) (Metric.ball_mem_nhds (r.W τ) (show 0 < π / 32 by positivity))
    filter_upwards [this] with t ht
    rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at ht
  have h2 : ∀ᶠ t in 𝓝 τ, r.V (lst p) t - r.W t < π / 2 := by
    have h3 : Continuous fun t => r.V (lst p) t - r.W t := hM.contQ.sub hA.cont
    exact h3.continuousAt.eventually (Iio_mem_nhds (by show r.V (lst p) τ - r.W τ < π / 2; rw [hful]; positivity))
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  set ε : ℝ := min δ (1 / 6) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  refine ⟨τ - ε.toNNReal, tsub_lt_self hT0 (Real.toNNReal_pos.2 hε0), fun v h4 h5 => ?_⟩
  have h6 : (τ : ℝ) - v < ε := by
    by_contra! hle
    refine h4.not_ge (le_tsub_of_add_le_right ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hε0.le]; linarith
  have hnear : ∀ u, v ≤ u → u ≤ τ → |r.W u - r.W τ| < π / 32 ∧ r.V (lst p) u - r.W u < π / 2 := fun u a1 a2 => h3 (by
    have b1 := NNReal.coe_le_coe.2 a1
    have b2 := NNReal.coe_le_coe.2 a2
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith [min_le_left δ (1 / 6)])
  have hpos : ∀ u < τ, 0 < r.V (lst p) u - r.W u := fun u hu => by linarith [good_apart h hu, hM.low u]
  have hAs := N28_1Fin.allGen_shift hA v
  have hw : Continuous fun x : ℝ => shiftW r.W v x.toNNReal := hAs.cont.comp continuous_real_toNNReal
  set σ := τ - v with hσ
  have hvσ : v + σ = τ := add_tsub_cancel_of_le h5.le
  have hσc : (σ : ℝ) = τ - v := NNReal.coe_sub h5.le
  have hσ0 : (0 : ℝ) ≤ σ := σ.2
  have eσ : shiftW r.W v σ = r.W τ := by unfold RadSew.shiftW; rw [hvσ]
  have e0 : shiftW r.W v 0 = r.W v := by unfold RadSew.shiftW; rw [add_zero]
  have hmem : ∀ x ∈ Icc (0 : ℝ) σ, v ≤ v + x.toNNReal ∧ v + x.toNNReal ≤ τ := fun x hx =>
    ⟨le_self_add, by rw [← hvσ]; exact add_le_add_right (Real.toNNReal_le_iff_le_coe.2 hx.2) v⟩
  have Fm := last_flow h h5.le
  refine ⟨h5, by linarith [hpos v h5], fun u hu => by linarith [(hnear u hu.1 hu.2.le).2], ?_, ?_⟩
  · -- the landing
    obtain ⟨q, q1, q2, q3⟩ := hl v h5
    have hL : Line (shiftW r.W v) ((q - v : ℝ≥0) : ℝ) (r.V (lst p) (v + (0 : ℝ).toNNReal)) (fun x => r.V (lst p) (v + x.toNNReal)) :=
      line_of hAs.cont (last_flow h q1.le) fun x hx => by
        have b1 : v + x.toNNReal ≤ q := by
          rw [← add_tsub_cancel_of_le q1.le]; exact add_le_add_right (Real.toNNReal_le_iff_le_coe.2 hx.2) v
        have b2 := (hnear (v + x.toNNReal) le_self_add (b1.trans q2.le)).2
        have b3 := hpos (v + x.toNNReal) (b1.trans_lt q2)
        exact ⟨b3, by show r.V (lst p) (v + x.toNNReal) - r.W (v + x.toNNReal) < _; linarith⟩
    have hc := line_cover hAs hL
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, add_zero, add_tsub_cancel_of_le q1.le] at hc
    rw [N23_1Fin.coverStep_comp hA q1.le q2.le (by simp), q3]
    exact hc
  · -- the lines above the tip
    obtain ⟨θ, hθT, hθd, hθg, hθ0⟩ := N61_2Fin.mid_line hσ0 (by rw [hσc]; linarith [min_le_right δ (1 / 6)]) hw fun x hx => by
      have a1 := abs_lt.1 (hnear _ (hmem x hx).1 (hmem x hx).2).1
      have a2 := abs_lt.1 (hnear v le_rfl h5.le).1
      show |r.W (v + x.toNNReal) - r.W (v + (0 : ℝ).toNNReal)| ≤ _
      rw [Real.toNNReal_zero, add_zero, abs_le]; constructor <;> linarith
    simp only [Real.toNNReal_coe, eσ] at hθT
    simp only [Real.toNNReal_zero, e0] at hθ0
    have hθi : ∀ x ∈ Icc (0 : ℝ) σ, θ x - shiftW r.W v x.toNNReal ∈ Ioo 0 (2 * π) := fun x hx =>
      ⟨by linarith [(hθg x hx).1], by linarith [(hθg x hx).2]⟩
    have Fθ := N49_3Fin.flow_of_deriv hσ0 hw.continuousOn hθd hθi
    have hm0 : ∀ x ∈ Icc (0 : ℝ) σ, shiftW r.W v x.toNNReal ≤ r.V (lst p) (v + x.toNNReal) := fun x _ => (hM.low _).trans (hM.le _)
    have key : ∀ ξ : ℝ, ∃ y : ℝ, ξ ∈ Ioo (r.W τ) (r.W τ + π) → coverStep r.W v τ (ξ : ℂ) = ((y : ℝ) : ℂ) ∧ r.V (lst p) v < y ∧ y < r.W v + 2 * π ∧ Free (shiftW r.W v) σ y := fun ξ => by
      by_cases hξ : ξ ∈ Ioo (r.W τ) (r.W τ + π)
      swap
      · exact ⟨0, fun h => absurd h hξ⟩
      obtain ⟨η, hηT, e, he, hηd, hηg⟩ := N58_1Fin.between_at (ξ := ξ) hσ0 hw Fm Fθ hm0 (fun x hx => by linarith [(hθi x hx).2])
        (by simp only [Real.toNNReal_coe, hvσ]; linarith [hξ.1]) (by rw [hθT]; exact hξ.2)
      have hηi : ∀ x ∈ Icc (0 : ℝ) σ, η x - shiftW r.W v x.toNNReal ∈ Ioo 0 (2 * π) := fun x hx =>
        ⟨he.1.trans_le (hηg x hx).1, by linarith [he.1, (hηg x hx).2]⟩
      have hL : Line (shiftW r.W v) σ (η 0) η := ⟨rfl, hηd, hηi⟩
      have Fη := hL.toFlow hAs.cont hσ0
      have c1 := N58_1Fin.start_lt hσ0 Fm Fη (by simp only [Real.toNNReal_coe, hvσ, hηT]; linarith [hξ.1])
      have c2 := N58_1Fin.start_lt hσ0 Fη Fθ (by rw [hηT, hθT]; exact hξ.2)
      simp only [Real.toNNReal_zero, add_zero] at c1
      refine ⟨η 0, fun _ => ⟨?_, c1, by linarith [hθ0.2], hL.free hAs⟩⟩
      have := line_cover hAs hL
      rw [hηT] at this; exact this
    choose η hη using key
    exact ⟨η, fun ξ hξ => hη ξ hξ⟩

end IGBlueprint.Lib.N72_7Fin.Ccg
