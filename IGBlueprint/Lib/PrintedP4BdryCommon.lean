import IGBlueprint.Lib.PrintedP4BdryTipRead
import IGBlueprint.Lib.PrintedP4LastSentenceH
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N27_4_CutCongr
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N11_1FinFinA

/-!
# Two generated lines with the same past and the same germ at a tip

If two lines on the boundary have the same driving function up to the time `s` and satisfy the germ at
their tip with the same conditional field, then they begin with the same curve after `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

theorem isClosed_outerCircle' (r : ℝ) : IsClosed (outerCircle r) :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl

theorem mem_outerCircle_pt {r : ℝ} {z : ℂ} : pt z ∈ outerCircle r ↔ r ≤ ‖z‖ := by
  have h : pt z ∈ pt '' Metric.ball (0 : ℂ) r ↔ z ∈ Metric.ball (0 : ℂ) r :=
    OnePoint.coe_injective.mem_set_image
  show pt z ∉ pt '' Metric.ball (0 : ℂ) r ↔ r ≤ ‖z‖
  rw [h, mem_ball_zero_iff, not_lt]

/-- The first exit of the lifted future from a small half disk, read on the line itself. -/
theorem first_exit {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {s : ℝ≥0} (hs0 : 0 < s) (hs : (s : ℝ≥0∞) < a.life) {R : ℝ} (hR : 0 < R)
    (far : ∃ u : ℝ≥0, R ≤ ‖(Lib.N62_4.futureStage a s).η u‖) :
    ∃ τ : ℝ≥0, 0 < τ ∧ ((s + τ : ℝ≥0) : ℝ≥0∞) ≤ a.life ∧
      ((a.liftedFuture s).through (outerCircle R)).map (a.zipChart s) =
        Curve.ofFun (fun v => pt (a.η (s + τ * v.toNNReal))) := by
  have hb : (Lib.N62_4.futureStage a s).generated := BdryTip.futureStage_generated hg hW h0 hs
  have hbW : (Lib.N62_4.futureStage a s).W = fun u => a.W (s + u) - a.W s := by
    simp only [Lib.N62_4.futureStage, Lib.N62_4.futureDrive, Lib.StageLaw.reg_eq hW]
  have hbc : Continuous (Lib.N62_4.futureStage a s).W := by
    rw [hbW]; exact (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hb0 : (Lib.N62_4.futureStage a s).W 0 = 0 := by rw [hbW]; simp
  have hbl : (Lib.N62_4.futureStage a s).life = a.life - s := rfl
  have hshift : ∀ u : ℝ≥0, (u : ℝ≥0∞) < (Lib.N62_4.futureStage a s).life →
      (Lib.N62_4.futureStage a s).W u = a.W (s + u) - a.W s := fun u _ => congrFun hbW u
  rw [BdryTip.liftedFuture_eq_path hg hW h0 hs0 hs]
  set b := Lib.N62_4.futureStage a s with hbdef
  have hF : ContinuousOn b.fromTime unitInterval :=
    Lib.PathMeasurable.fromTime_continuousOn_good (Lib.PathMeasurable.good_of_generated hb)
  obtain ⟨x, hx, h1, h2, h3⟩ := Lib.N11_1FinFin.through_spec hF (isClosed_outerCircle' R)
  have ft : ∀ u : ℝ, u < 1 → b.fromTime u = pt (b.η (u / (1 - u)).toNNReal) := fun u hu => by
    simp only [Stage.fromTime, if_pos hu]
  have back : ∀ u : ℝ≥0, (u : ℝ) / (1 + u) < 1 ∧ 0 ≤ (u : ℝ) / (1 + u) ∧
      b.fromTime ((u : ℝ) / (1 + u)) = pt (b.η u) := fun u => by
    have hu : (0 : ℝ) ≤ u := u.2
    have h1u : (0 : ℝ) < 1 + u := by linarith
    have hlt : (u : ℝ) / (1 + u) < 1 := by rw [div_lt_one h1u]; linarith
    refine ⟨hlt, div_nonneg hu h1u.le, ?_⟩
    rw [ft _ hlt]
    have e : (u : ℝ) / (1 + u) / (1 - (u : ℝ) / (1 + u)) = u := by
      have : (1 : ℝ) - u / (1 + u) = 1 / (1 + u) := by field_simp; ring
      rw [this]; field_simp
    rw [e, Real.toNNReal_coe]
  obtain ⟨u₁, hu₁⟩ := far
  obtain ⟨y1, y0, ye⟩ := back u₁
  have hxy : x ≤ (u₁ : ℝ) / (1 + u₁) := by
    by_contra h
    refine h1 _ ⟨y0, y1.le⟩ (not_le.1 h) ?_
    rw [ye]; exact mem_outerCircle_pt.2 hu₁
  have hx1 : x < 1 := hxy.trans_lt y1
  have hFx : b.fromTime x ∈ outerCircle R := h2 hx1
  have hx0 : 0 < x := by
    rcases lt_or_eq_of_le hx.1 with h | h
    · exact h
    exfalso
    rw [← h, ft 0 one_pos, mem_outerCircle_pt] at hFx
    rw [zero_div, Real.toNNReal_zero, Lib.N4_1.eta_zero hb, norm_zero] at hFx
    exact absurd hR (not_lt.2 hFx)
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have hT : (0 : ℝ) < x / (1 - x) := div_pos hx0 h1x
  set τ : ℝ≥0 := (x / (1 - x)).toNNReal with hτ
  have hτ0 : 0 < τ := Real.toNNReal_pos.2 hT
  have hτc : (τ : ℝ) = x / (1 - x) := Real.coe_toNNReal _ hT.le
  have hlife : ((s + τ : ℝ≥0) : ℝ≥0∞) ≤ a.life := by
    by_contra h
    rw [not_le] at h
    have htop : a.life ≠ ⊤ := ne_top_of_lt h
    set L : ℝ≥0 := a.life.toNNReal with hL
    have hLc : (L : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal htop
    have hbm : b.life = ((L - s : ℝ≥0) : ℝ≥0∞) := by rw [hbl, ← hLc, ENNReal.coe_sub]
    have hsL : s < L := by rw [← ENNReal.coe_lt_coe, hLc]; exact hs
    have hLτ : L - s < τ := by
      have : L < s + τ := by rw [← ENNReal.coe_lt_coe, hLc]; exact h
      exact (tsub_lt_iff_left hsL.le).2 this
    obtain ⟨z1, z0, ze⟩ := back (L - s)
    have hzx : ((L - s : ℝ≥0) : ℝ) / (1 + ((L - s : ℝ≥0) : ℝ)) < x := by
      have hm : (0 : ℝ) ≤ ((L - s : ℝ≥0) : ℝ) := (L - s).2
      have hlt : ((L - s : ℝ≥0) : ℝ) < x / (1 - x) := by rw [← hτc]; exact_mod_cast hLτ
      rw [lt_div_iff₀ h1x] at hlt
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    refine h1 _ ⟨z0, z1.le⟩ hzx ?_
    have e : b.η (L - s) = b.η τ := by
      have h3' := hb.2.2.1 τ (by rw [hbm]; exact_mod_cast hLτ.le)
      rw [h3', hbm, ENNReal.toNNReal_coe]
    rw [ze, e]
    rwa [ft x hx1, ← hτ] at hFx
  refine ⟨τ, hτ0, hlife, ?_⟩
  change ((Curve.ofFun b.fromTime).through (outerCircle R)).map (a.zipChart s) = _
  rw [h3]
  have hmul : ∀ v ∈ Icc (0 : ℝ) 1, x * v ∈ Icc (0 : ℝ) 1 ∧ x * v < 1 := fun v hv => by
    have h0' : 0 ≤ x * v := mul_nonneg hx0.le hv.1
    have h1' : x * v ≤ x := mul_le_of_le_one_right hx0.le hv.2
    exact ⟨⟨h0', by linarith [hx.2]⟩, by linarith⟩
  have hG : ContinuousOn (fun v => b.fromTime (x * v)) (Icc 0 1) :=
    hF.comp (continuous_const.mul continuous_id).continuousOn fun v hv => (hmul v hv).1
  have key : ∀ v ∈ Icc (0 : ℝ) 1, a.zipChart s (b.fromTime (x * v)) =
      pt (a.η (s + (x * v / (1 - x * v)).toNNReal)) := fun v hv => by
    rw [ft _ (hmul v hv).2]
    exact Lib.N4_6PathTip.tip_eq_all hg hb hW hbc h0 hb0 hs0 hs hbl hshift _
  have hden : ∀ v ∈ Icc (0 : ℝ) 1, (0 : ℝ) < 1 - x * v := fun v hv => by
    linarith [(hmul v hv).2]
  have hη : Continuous a.η := Lib.N4_3Start.eta_continuous hg
  have hg' : ContinuousOn (fun v : ℝ => pt (a.η (s + τ * v.toNNReal))) (Icc 0 1) :=
    (OnePoint.continuous_coe.comp (hη.comp (continuous_const.add
      (continuous_const.mul continuous_real_toNNReal)))).continuousOn
  have hPG : ContinuousOn (fun v => a.zipChart s (b.fromTime (x * v))) (Icc 0 1) := by
    refine ContinuousOn.congr ?_ key
    refine OnePoint.continuous_coe.comp_continuousOn (hη.comp_continuousOn
      (continuousOn_const.add (continuous_real_toNNReal.comp_continuousOn ?_)))
    exact (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun v hv => (hden v hv).ne'
  show (Curve.ofFun fun v => b.fromTime (x * v)).map (a.zipChart s) = _
  rw [Lib.N62_7Fin.map_ofFun hG hPG]
  set φ : ℝ → ℝ := fun v => v * (1 - x) / (1 - x * v) with hφ
  have φ0 : φ 0 = 0 := by simp [hφ]
  have φ1 : φ 1 = 1 := by simp [hφ, h1x.ne']
  have φc : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_id.mul continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun v hv => (hden v hv).ne'
  have φm : MonotoneOn φ (Icc 0 1) := fun u hu v hv huv => by
    simp only [hφ]
    rw [div_le_div_iff₀ (hden u hu) (hden v hv)]
    nlinarith [mul_le_mul_of_nonneg_right huv h1x.le]
  have φmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun v hv => by
    have a0 := φm (left_mem_Icc.2 zero_le_one) hv hv.1
    have a1 := φm hv (right_mem_Icc.2 zero_le_one) hv.2
    rw [φ0] at a0; rw [φ1] at a1
    exact ⟨a0, a1⟩
  have φsurj : SurjOn φ (Icc 0 1) (Icc 0 1) := by
    have h := intermediate_value_Icc (zero_le_one' ℝ) φc
    rw [φ0, φ1] at h
    exact h
  refine Lib.N62_7Fin.ofFun_reparam hg' (φ := φ) ?_ fun v hv => ?_
  · constructor <;> first | exact φm | exact φmaps | exact φsurj | exact φ0 | exact φ1 | exact φc
  · rw [key v hv]
    have e : τ * (φ v).toNNReal = (x * v / (1 - x * v)).toNNReal := by
      rw [hτ, ← Real.toNNReal_mul hT.le]
      congr 1
      have := (hden v hv).ne'
      have := h1x.ne'
      simp only [hφ]
      field_simp
    rw [e]

/-- **Two lines with the same past and the germ of the same field begin with the same curve.** -/
theorem bdry_common {k x : ℝ} {h' : HField} {Z Z' : Set ℂ} {a b : Stage}
    (ha : a.generated) (hb : b.generated) (haW : Continuous a.W) (hbW : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) {s : ℝ≥0} (hs0 : 0 < s)
    (hsa : (s : ℝ≥0∞) < a.life) (hsb : (s : ℝ≥0∞) < b.life) (hW : ∀ u ≤ s, a.W u = b.W u)
    (g : bdryTipGerm k a x h' Z s) (g' : bdryTipGerm k b x h' Z' s)
    (ma : ∃ u : ℝ≥0, a.η (s + u) ≠ a.η s) (mb : ∃ u : ℝ≥0, b.η (s + u) ≠ b.η s) :
    ∃ τ τ' : ℝ≥0, 0 < τ ∧ 0 < τ' ∧ ((s + τ : ℝ≥0) : ℝ≥0∞) ≤ a.life ∧
      ((s + τ' : ℝ≥0) : ℝ≥0∞) ≤ b.life ∧
      Curve.ofFun (fun v => pt (a.η (s + τ * v.toNNReal))) =
        Curve.ofFun (fun v => pt (b.η (s + τ' * v.toNNReal))) := by
  have hz : a.zipChart s = b.zipChart s := Lib.N27_4.zipChart_congr haW hbW hW
  have hr : EqOn a.toDrive.realDriver b.toDrive.realDriver (Icc (0 : ℝ) s) := fun t ht => by
    show a.W t.toNNReal = b.W t.toNNReal
    exact hW _ (Real.toNNReal_le_iff_le_coe.2 ht.2)
  have hact : a.active k h' s = b.active k h' s := by
    have e1 : QuantumZipper.fwdMapInv a.toDrive.realDriver s =
        QuantumZipper.fwdMapInv b.toDrive.realDriver s :=
      Lib.N27_4.fwdMapInv_congr_Icc (haW.comp continuous_real_toNNReal)
        (hbW.comp continuous_real_toNNReal) s.2 hr
    have e2 : QuantumZipper.logDerivFwd a.toDrive.realDriver s =
        QuantumZipper.logDerivFwd b.toDrive.realDriver s :=
      QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn s.2 hr
    simp only [Stage.active, Stage.unzip, e1, e2]
  have nz : ∀ {c : Stage}, c.generated → Continuous c.W → c.W 0 = 0 → (s : ℝ≥0∞) < c.life →
      (∃ u : ℝ≥0, c.η (s + u) ≠ c.η s) →
      ∃ u : ℝ≥0, 0 < ‖(Lib.N62_4.futureStage c s).η u‖ := by
    intro c hc hcW hc0 hsc ⟨u, hu⟩
    have hf : (Lib.N62_4.futureStage c s).generated :=
      BdryTip.futureStage_generated hc hcW hc0 hsc
    have hfW : (Lib.N62_4.futureStage c s).W = fun u => c.W (s + u) - c.W s := by
      simp only [Lib.N62_4.futureStage, Lib.N62_4.futureDrive, Lib.StageLaw.reg_eq hcW]
    have hfc : Continuous (Lib.N62_4.futureStage c s).W := by
      rw [hfW]; exact (hcW.comp (continuous_const.add continuous_id)).sub continuous_const
    have hf0 : (Lib.N62_4.futureStage c s).W 0 = 0 := by rw [hfW]; simp
    have t : ∀ v : ℝ≥0, c.zipChart s (pt ((Lib.N62_4.futureStage c s).η v)) = pt (c.η (s + v)) :=
      fun v => Lib.N4_6PathTip.tip_eq_all hc hf hcW hfc hc0 hf0 hs0 hsc rfl
        (fun w _ => congrFun hfW w) v
    refine ⟨u, norm_pos_iff.2 fun h => hu ?_⟩
    have e := t u
    rw [h, ← Lib.N4_1.eta_zero hf, t 0, add_zero] at e
    exact (OnePoint.coe_injective e).symm
  obtain ⟨u, hu⟩ := nz ha haW ha0 hsa ma
  obtain ⟨u', hu'⟩ := nz hb hbW hb0 hsb mb
  have small : ∀ r : ℝ, 0 < r → ∀ᶠ j : ℕ in atTop, (1/2 : ℝ)^j ≤ r := fun r hr' =>
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).eventually
      (gt_mem_nhds hr')).mono fun j hj => hj.le
  obtain ⟨j, hj, hj', hju, hju'⟩ := (g.and (g'.and ((small _ hu).and (small _ hu')))).exists
  have hR : (0 : ℝ) < (1/2 : ℝ)^j := by positivity
  obtain ⟨τ, τ0, τl, τe⟩ := first_exit ha haW ha0 hs0 hsa hR ⟨u, hju⟩
  obtain ⟨τ', τ0', τl', τe'⟩ := first_exit hb hbW hb0 hs0 hsb hR ⟨u', hju'⟩
  refine ⟨τ, τ', τ0, τ0', τl, τl', ?_⟩
  have eL : (a.liftedFuture s).through (outerCircle ((1/2 : ℝ)^j)) =
      (b.liftedFuture s).through (outerCircle ((1/2 : ℝ)^j)) := by
    refine hj.2.trans (Eq.trans ?_ hj'.2.symm)
    rw [hact]
  rw [← τe, ← τe', eL, hz]

end IGBlueprint.PrintedIV
