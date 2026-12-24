import IGBlueprint.Lib.PrintedP8ePath

/-!
# The function of the stopped path returns the recorded stage
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1PrefixRead
open InteractingSLE InteractingSLE.Exist.StagedLaw

theorem pathStage_eq {w : Word} (hw : w.ready) {x : ℝ} {a z : Stage} {σ : ℝ≥0∞}
    {s : ℝ≥0 → ℂ} (hf : a.toDrive.frozen w) (hg : a.generated) {B : ℝ≥0 → ℝ} {κ : ℝ}
    (hp : IsIntegratedSLEPath κ w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun i t => a.toDrive.right w i t) B a.life)
    (hσ : σ ≤ a.life)
    (hzW : Continuous z.W) (hzV : ∀ s i, Continuous (z.V s i)) (hzη : Continuous z.η)
    (hl : z.life = σ) (hW : ∀ t : ℝ≥0, z.W t = a.W (min (t : ℝ≥0∞) σ).toNNReal)
    (hV : ∀ s i (t : ℝ≥0), z.V s i t = a.V s i (min (t : ℝ≥0∞) σ).toNNReal)
    (hη : ∀ t : ℝ≥0, z.η t = a.η (min (t : ℝ≥0∞) σ).toNNReal)
    (hs : ∀ t : ℝ≥0, s t - x = z.η t) : pathStage w x (s, σ) = z := by
  have hF := hp.isForcePath
  have ha0 : a.W 0 = 0 := hF.w_zero
  have hsη : (fun t => s t - (x : ℂ)) = z.η := funext hs
  have hle : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ σ → s t - x = a.η t := by
    intro t ht
    rw [hs, hη, min_eq_left ht, ENNReal.toNNReal_coe]
  have hgen : IsGeneratingTrace a.W σ (fun t => s t - x) := by
    have h0 : s 0 - (x : ℂ) = 0 := by
      rw [hle 0 (by simp)]
      exact hg.1.1
    refine ⟨h0, (hg.1.2.1.mono fun t ht => le_trans ht hσ).congr fun t ht => hle t ht,
      fun t ht => ?_⟩
    have e : (fun u => s u - (x : ℂ)) '' Icc 0 t = a.η '' Icc 0 t :=
      image_congr fun u hu => hle u ((ENNReal.coe_le_coe.2 hu.2).trans ht.le)
    rw [e]
    exact hg.1.2.2 t (ht.trans_le hσ)
  have hbelow : σ ≠ 0 → ∀ (t : ℝ≥0) (n : ℕ), ((min t (below σ n) : ℝ≥0) : ℝ≥0∞) < a.life :=
    fun h t n => (min_below_lt h t n).trans_le hσ
  have hlim (f : ℝ≥0 → ℝ) (hf : Continuous f) (t : ℝ≥0) :
      liminf (fun n => f (min t (below σ n))) atTop = f (min (t : ℝ≥0∞) σ).toNNReal :=
    ((hf.tendsto _).comp (tendsto_below σ t)).liminf_eq
  have hraw : dRaw x (s, σ) = z.W := by
    funext t
    rw [hW]
    unfold dRaw
    by_cases h : σ = 0
    · rw [ite_eq_left h, h, min_eq_right zero_le, ENNReal.toNNReal_zero, ha0]
    · rw [ite_eq_right h]
      have e (n : ℕ) : Lib.N4_1Stage.driverOf (σ, fun u => s u - (x : ℂ))
          (min t (below σ n)) = a.W (min t (below σ n)) :=
        Lib.N4_1Stage.driverOf_eq hf.1.continuousOn ha0 hgen (min_below_lt h t n)
      simp only [e]
      exact hlim _ hf.1 t
  have hreal : ∀ u : ℝ, dReal x (s, σ) u = z.W u.toNNReal := by
    intro u
    have h0 : z.W 0 = 0 := by
      rw [hW, ENNReal.coe_zero, min_eq_left zero_le, ENNReal.toNNReal_zero, ha0]
    rw [dReal, dReg, hraw, StageLaw.reg_eq hzW, h0, sub_zero]
  have hcont := continuous_dReal x (s, σ)
  have h00 := dReal_zero x (s, σ)
  -- the driver before the stopping time
  have hbefore : σ ≠ 0 → ∀ (t : ℝ≥0) (n : ℕ), ∀ u ∈ Icc (0 : ℝ) ((min t (below σ n) : ℝ≥0) : ℝ),
      dReal x (s, σ) u = a.W u.toNNReal ∧ (u.toNNReal : ℝ≥0∞) < a.life := by
    intro h t n u hu
    have hu' : u.toNNReal ≤ min t (below σ n) := Real.toNNReal_le_iff_le_coe.2 hu.2
    have h1 : (u.toNNReal : ℝ≥0∞) < σ :=
      (ENNReal.coe_le_coe.2 hu').trans_lt (min_below_lt h t n)
    refine ⟨?_, h1.trans_le hσ⟩
    rw [hreal, hW, min_eq_left h1.le, ENNReal.toNNReal_coe]
  have hR (i : Fin w.right.length) (t : ℝ≥0) :
      liminf (fun n => dReal x (s, σ) (min t (below σ n)) +
        markPos (dReal x (s, σ)) (min t (below σ n)) (w.xR i)) atTop = z.V .right i t := by
    have hx : 0 ≤ w.xR i := hw.1.2.2.2 i
    have e (n : ℕ) : dReal x (s, σ) (min t (below σ n)) +
        markPos (dReal x (s, σ)) (min t (below σ n)) (w.xR i) =
          a.V .right i (min t (below σ n)) := by
      rw [← NNReal.coe_min]
      by_cases h : σ = 0
      · have hm : min t (below σ n) = 0 := by simp [below, h]
        rw [hm, NNReal.coe_zero, h00, markPos_time_zero hcont h00 hx, zero_add]
        exact (hF.vR_zero i).symm
      set m := min t (below σ n)
      have hmark : IsMark (dReal x (s, σ)) m (w.xR i)
          (fun u => a.V .right i u.toNNReal - dReal x (s, σ) u) := by
        have hm0 : (0 : ℝ) ≤ m := m.coe_nonneg
        have hml : (m : ℝ≥0∞) < a.life := hbelow h t n
        have hb := hbefore h t n
        refine ⟨fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
        · change 0 ≤ a.V .right i u.toNNReal - dReal x (s, σ) u
          rw [(hb u hu).1]
          exact sub_nonneg.2 (hF.w_le_vR (hb u hu).2 i)
        · have h1 : a.V .right i u.toNNReal = w.xR i + ∫ r in (0 : ℝ)..(u.toNNReal : ℝ),
              2 / (a.V .right i r.toNNReal - a.W r.toNNReal) := hF.vR_eq (hb u hu).2 i
          rw [Real.coe_toNNReal u hu.1] at h1
          have h2 : (∫ r in (0 : ℝ)..u, 2 / (a.V .right i r.toNNReal - a.W r.toNNReal)) =
              ∫ r in (0 : ℝ)..u, 2 / (a.V .right i r.toNNReal - dReal x (s, σ) r) := by
            refine intervalIntegral.integral_congr fun r hr => ?_
            rw [uIcc_of_le hu.1] at hr
            simp only [(hb r ⟨hr.1, hr.2.trans hu.2⟩).1]
          change a.V .right i u.toNNReal - dReal x (s, σ) u = _
          rw [h1, h2]
          ring
        · have h1 : IntervalIntegrable (fun r : ℝ =>
              (a.W r.toNNReal - a.V .right i r.toNNReal)⁻¹) volume 0 m :=
            hF.integrable_gapR hml i
          refine (h1.const_mul (-2)).congr fun r hr => ?_
          rw [uIoc_of_le hm0] at hr
          change -2 * (a.W r.toNNReal - a.V .right i r.toNNReal)⁻¹ =
            2 / (a.V .right i r.toNNReal - dReal x (s, σ) r)
          rw [(hb r ⟨hr.1.le, hr.2⟩).1, ← neg_sub (a.V .right i r.toNNReal), inv_neg,
            div_eq_mul_inv]
          ring
        · refine measure_mono_null (fun r hr => ?_) (hF.volume_collisionR i)
          obtain ⟨hr1, hr2⟩ := hr
          refine ⟨hr1.1, (hb r hr1).2, ?_⟩
          change a.V .right i r.toNNReal - dReal x (s, σ) r = 0 at hr2
          rw [(hb r hr1).1] at hr2
          exact (sub_eq_zero.1 hr2).symm
      rw [markPos_eq hcont h00 m.coe_nonneg hmark, Real.toNNReal_coe]
      ring
    simp only [e]
    rw [hlim _ (hf.2.1 _ _) t, hV]
  have hL (i : Fin w.left.length) (t : ℝ≥0) :
      liminf (fun n => dReal x (s, σ) (min t (below σ n)) +
        markPosL (dReal x (s, σ)) (min t (below σ n)) (w.xL i)) atTop = z.V .left i t := by
    have hx : w.xL i ≤ 0 := hw.1.2.1 i
    have e (n : ℕ) : dReal x (s, σ) (min t (below σ n)) +
        markPosL (dReal x (s, σ)) (min t (below σ n)) (w.xL i) =
          a.V .left i (min t (below σ n)) := by
      rw [← NNReal.coe_min]
      by_cases h : σ = 0
      · have hm : min t (below σ n) = 0 := by simp [below, h]
        rw [hm, NNReal.coe_zero, h00, markPosL_time_zero hcont h00 hx, zero_add]
        exact (hF.vL_zero i).symm
      set m := min t (below σ n)
      have hmark : IsMark (fun u => -dReal x (s, σ) u) m (-w.xL i)
          (fun u => -(a.V .left i u.toNNReal - dReal x (s, σ) u)) := by
        have hm0 : (0 : ℝ) ≤ m := m.coe_nonneg
        have hml : (m : ℝ≥0∞) < a.life := hbelow h t n
        have hb := hbefore h t n
        refine ⟨fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
        · change 0 ≤ -(a.V .left i u.toNNReal - dReal x (s, σ) u)
          rw [(hb u hu).1, neg_sub]
          exact sub_nonneg.2 (hF.vL_le_w (hb u hu).2 i)
        · have h1 : a.V .left i u.toNNReal = w.xL i + ∫ r in (0 : ℝ)..(u.toNNReal : ℝ),
              2 / (a.V .left i r.toNNReal - a.W r.toNNReal) := hF.vL_eq (hb u hu).2 i
          rw [Real.coe_toNNReal u hu.1] at h1
          have h2 : (∫ r in (0 : ℝ)..u, 2 / -(a.V .left i r.toNNReal - dReal x (s, σ) r)) =
              -∫ r in (0 : ℝ)..u, 2 / (a.V .left i r.toNNReal - a.W r.toNNReal) := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun r hr => ?_
            rw [uIcc_of_le hu.1] at hr
            simp only [(hb r ⟨hr.1, hr.2.trans hu.2⟩).1, div_neg]
          change -(a.V .left i u.toNNReal - dReal x (s, σ) u) = _
          rw [h2, h1]
          ring
        · have h1 : IntervalIntegrable (fun r : ℝ =>
              (a.W r.toNNReal - a.V .left i r.toNNReal)⁻¹) volume 0 m :=
            hF.integrable_gapL hml i
          refine (h1.const_mul 2).congr fun r hr => ?_
          rw [uIoc_of_le hm0] at hr
          change 2 * (a.W r.toNNReal - a.V .left i r.toNNReal)⁻¹ =
            2 / -(a.V .left i r.toNNReal - dReal x (s, σ) r)
          rw [(hb r ⟨hr.1.le, hr.2⟩).1, neg_sub, div_eq_mul_inv]
        · refine measure_mono_null (fun r hr => ?_) (hF.volume_collisionL i)
          obtain ⟨hr1, hr2⟩ := hr
          refine ⟨hr1.1, (hb r hr1).2, ?_⟩
          change -(a.V .left i r.toNNReal - dReal x (s, σ) r) = 0 at hr2
          rw [(hb r hr1).1, neg_eq_zero] at hr2
          exact (sub_eq_zero.1 hr2).symm
      rw [markPosL_eq hcont h00 m.coe_nonneg hmark, Real.toNNReal_coe]
      ring
    simp only [e]
    rw [hlim _ (hf.2.1 _ _) t, hV]
  have hv : vRaw w x (s, σ) = z.V := by
    funext side i t
    have h0 : (w.atSide side).length ≤ i → z.V side i t = 0 := fun h => by
      rw [hV, hf.2.2.1 side i h]
    cases side
    · change dite (i < w.left.length) _ _ = _
      split_ifs with h
      · exact hL ⟨i, h⟩ t
      · exact (h0 (not_lt.1 h)).symm
    · change dite (i < w.right.length) _ _ = _
      split_ifs with h
      · exact hR ⟨i, h⟩ t
      · exact (h0 (not_lt.1 h)).symm
  refine Lib.N2_3.stage_ext (Lib.N2_3.drive_ext ?_ ?_ hl.symm) ?_
  · change StageLaw.reg (dRaw x (s, σ)) = z.W
    rw [hraw, StageLaw.reg_eq hzW]
  · funext side i
    change StageLaw.reg (vRaw w x (s, σ) side i) = z.V side i
    rw [hv, StageLaw.reg_eq (hzV _ _)]
  · change StageLaw.creg (fun t => s t - (x : ℂ)) = z.η
    rw [hsη, StageLaw.creg_eq hzη]

end IGBlueprint.PrintedIV.Segment
