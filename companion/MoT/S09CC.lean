import IGBlueprint.Lib.N29_7FinSlit
import IGBlueprint.S76WeldingData
import MoT.S04L5
import MoT.S04L6

/-!
# 9c, part C: the areas of the ball

`area_rescale`: the area of `|z| ≤ e^{-T}` for `h¹ - b` in the chart `z ↦ e^T z` is `e^{-γb}` times the area of the unit disk for `h¹`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09C

open Anc

variable {γ : ℝ}

theorem points_del : points deletedPlane = ({0} : Set ℂ)ᶜ := isOpen_compl_singleton.interior_eq

theorem del_le : deletedPlane ≤ (⊤ : Window) := le_top

theorem cont_log : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) := fun z hz =>
  (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 (by rw [points_del] at hz; exact hz))).continuousWithinAt

/-- The constant passes to the punctured plane. -/
theorem rest_shift (h : PlaneField) (c : ℝ) :
    restrictField deletedPlane (shift h c) = restrictField deletedPlane h + regular deletedPlane fun _ => c := by
  unfold shift
  rw [S03S2.rest_add del_le, S03S2.rest_reg del_le (S03S2.loc_cont continuousOn_const)]

/-- `h¹ + c` on the punctured plane lies in the class of Section 3. -/
theorem loc_model (θ c : ℝ) : LocGFF deletedPlane ((modelC θ).map fun h => restrictField deletedPlane (shift h c)) := by
  have hl : LocallyIntegrable fun z : ℂ => -θ * Real.log ‖z‖ := QuantumZipper.K3.locallyIntegrable_log_norm.smul (-θ)
  have h0 := (S03S2.fields (γ := 1) ⟨one_pos, one_lt_two⟩).1 ⊤ S03F1.kerC S03F1.circ .plane S03F1.circ_pin.1
  have h1 := S03S2.loc_rest del_le h0
  have mR : Measurable (restrictField deletedPlane : PlaneField → Fld deletedPlane) := Lib.N2_3R.measurable_restrictField del_le
  have h2 := ((S03S2.closed 1 (U := deletedPlane) (V := deletedPlane) (μ := 0)).1 PlaneField inferInstance
    (gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)) (restrictField deletedPlane) (fun _ z => -θ * Real.log ‖z‖ + c) inferInstance
    mR.aemeasurable fun _ => measurable_const).1 (fun _ => (continuousOn_const.mul cont_log).add continuousOn_const) h1
  have mA : Measurable fun G : PlaneField => G + regular ⊤ fun z => -θ * Real.log ‖z‖ := S03S2.meas_add measurable_id measurable_const
  have mS : Measurable fun h : PlaneField => restrictField deletedPlane (shift h c) :=
    mR.comp (S03S2.meas_add measurable_id measurable_const)
  unfold modelC
  rw [Measure.map_map mS mA]
  convert h2 using 2
  funext G
  show restrictField deletedPlane (shift (G + regular ⊤ fun z => -θ * Real.log ‖z‖) c) = _
  rw [rest_shift, S03S2.rest_add del_le, S03S2.rest_reg del_le (hl.locallyIntegrableOn _), add_assoc,
    ← S03S2.reg_add (hl.locallyIntegrableOn _) (S03S2.loc_cont continuousOn_const)]

theorem conf_del (T : ℝ) : Conf (mulChart (Real.exp T)) deletedPlane deletedPlane := by
  have h := conf_mul_plane (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne')
  refine ⟨h.diff.mono (subset_univ _), h.inj.mono (subset_univ _), fun z hz => ?_⟩
  rw [points_del] at hz ⊢
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne') hz

/-- The dilation carries the small punctured ball onto the punctured unit ball. -/
theorem image_ball (T : ℝ) : mulChart (Real.exp T) '' (Metric.closedBall 0 (Real.exp (-T)) \ {0}) = Metric.closedBall 0 1 \ {0} := by
  have hn : ∀ z : ℂ, ‖((Real.exp T : ℝ) : ℂ) * z‖ = Real.exp T * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos T)]
  have hne : ((Real.exp T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne'
  have hiff : ∀ z : ℂ, Real.exp T * ‖z‖ ≤ 1 ↔ ‖z‖ ≤ Real.exp (-T) := fun z => by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀' (Real.exp_pos T)]
  ext u
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨mem_closedBall_zero_iff.2 ?_, mul_ne_zero hne h2⟩
    show ‖((Real.exp T : ℝ) : ℂ) * z‖ ≤ 1
    rw [hn]; exact (hiff z).2 (mem_closedBall_zero_iff.1 h1)
  · rintro ⟨h1, h2⟩
    have e : ((Real.exp T : ℝ) : ℂ) * (((Real.exp T : ℝ) : ℂ)⁻¹ * u) = u := mul_inv_cancel_left₀ hne u
    refine ⟨((Real.exp T : ℝ) : ℂ)⁻¹ * u, ⟨mem_closedBall_zero_iff.2 ((hiff _).1 ?_), mul_ne_zero (inv_ne_zero hne) h2⟩, e⟩
    rw [← hn, e]; exact mem_closedBall_zero_iff.1 h1

/-- **The area of the ball under the chart.** -/
theorem area_rescale (hγ : γ ∈ Ioo 0 2) (θ b : ℝ) : ∀ᵐ h ∂modelC θ, ∀ T : ℝ,
    planeArea γ (rescale γ (Real.exp T) (-b) h) (Metric.closedBall 0 (Real.exp (-T))) =
      ENNReal.ofReal (Real.exp (-(γ * b))) * planeArea γ h (Metric.closedBall 0 1) := by
  have mS : ∀ c : ℝ, Measurable fun h : PlaneField => restrictField deletedPlane (shift h c) := fun c =>
    (Lib.N2_3R.measurable_restrictField del_le).comp (S03S2.meas_add measurable_id measurable_const)
  filter_upwards [ae_of_ae_map (mS (-b)).aemeasurable (MoT.Sk03.A2a_of hγ (loc_model θ (-b))),
    ae_of_ae_map (mS 0).aemeasurable (S03A2.area_class hγ _ _ (loc_model θ 0))] with h h1 h2 T
  have hz : restrictField deletedPlane (shift h 0) = restrictField deletedPlane h := by
    rw [rest_shift]
    refine S03S2.fext fun φ => ?_
    rw [S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]; simp
  rw [hz] at h2
  have hC := conf_mul_plane (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne')
  have e1 : restrictField deletedPlane (rescale γ (Real.exp T) (-b) h) =
      chg γ deletedPlane (mulChart (Real.exp T)) (restrictField deletedPlane (shift h (-b))) := by
    rw [S03S2.chg_rest γ (conf_del T) del_le, ← S03S2.rest_chg γ hC del_le]
    congr 1
    exact (S03S2.chg_add γ hC h continuousOn_const).symm
  obtain ⟨g1, g2⟩ := S03A4.area_chart hγ h1.1 (conf_del T)
  have hdel : ∀ {k : Fld deletedPlane}, QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ k) (qArea γ k) → ∀ r : ℝ,
      qArea γ k (Metric.closedBall 0 r) = qArea γ k (Metric.closedBall 0 r \ {0}) := fun {k} hk r => by
    have h0 : qArea γ k {0} = 0 := by have := hk.1; rwa [points_del, compl_compl] at this
    exact (measure_sdiff_null h0).symm
  have hmB : ∀ r : ℝ, MeasurableSet (Metric.closedBall (0 : ℂ) r \ {0}) := fun r =>
    Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton 0)
  unfold planeArea
  rw [e1, hdel g1.lim, g2 _ (by rw [points_del]; exact fun z hz => hz.2) (hmB _), image_ball, rest_shift, h2.weyl _ continuousOn_const,
    withDensity_const, Measure.smul_apply, smul_eq_mul, hdel h2.self.lim, mul_neg]

/-! ## Limits in probability -/

/-- Measurable events which almost surely stop happening have probability tending to zero. -/
theorem tend_zero {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {S : ℝ → Set X} (mS : ∀ b, MeasurableSet (S b))
    (h : ∀ᵐ x ∂μ, ∀ᶠ b in atTop, x ∉ S b) : Tendsto (fun b => μ (S b)) atTop (𝓝 0) := by
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) (A := ∅) atTop MeasurableSet.empty mS
    (h.mono fun x hx => hx.mono fun b hb => iff_of_false hb (notMem_empty x))
  rwa [measure_empty] at this

theorem measurable_ball (γ r : ℝ) : Measurable fun h : PlaneField => planeArea γ h (Metric.closedBall 0 r) :=
  (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
    (((S03A2M.area_borel γ deletedPlane).1).comp (Lib.N2_3R.measurable_restrictField del_le))

local instance (θ : ℝ) : IsProbabilityMeasure (modelC θ) := by unfold modelC; infer_instance

/-- The unit disk for `h¹`: finite area, so `e^{-γb}` times it tends to zero in probability. -/
theorem small_model (hγ : γ ∈ Ioo 0 2) {θ : ℝ} (hθ : θ < Q γ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun b : ℝ => modelC θ {h | ENNReal.ofReal ε ≤ ENNReal.ofReal (Real.exp (-(γ * b))) * planeArea γ h (Metric.closedBall 0 1)})
      atTop (𝓝 0) := by
  refine tend_zero (fun b => measurableSet_le measurable_const ((measurable_ball γ 1).const_mul _)) ?_
  filter_upwards [(S04L6.insertion hγ hθ).2.2.2.2.1] with h hh
  have hA : planeArea γ h (Metric.closedBall 0 1) ≠ ∞ :=
    ((measure_mono (Metric.closedBall_subset_ball one_lt_two)).trans_lt (hh 2)).ne
  have h1 : Tendsto (fun b : ℝ => Real.exp (-(γ * b))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ.1)
  have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hA)
  rw [ENNReal.ofReal_zero, zero_mul] at h2
  exact (h2.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).mono fun b hb => not_le.2 hb

/-- The cone near `0`: the area of a fixed small ball tends to zero in probability. -/
theorem small_cone (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M : ℝ => coneField γ w {h | ENNReal.ofReal ε ≤ planeArea γ h (Metric.closedBall 0 (Real.exp (-M)))}) atTop (𝓝 0) := by
  refine tend_zero (fun b => measurableSet_le measurable_const (measurable_ball γ _)) ?_
  filter_upwards [(S04L5.two_ends hγ).2 w hw] with h hh
  have h1 : Tendsto (fun M : ℝ => 2 * Real.exp (-M)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun M => mul_pos two_pos (Real.exp_pos _)⟩
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2
  refine ((hh.zero.comp h1).eventually_lt_const (ENNReal.ofReal_pos.2 hε)).mono fun M hM => not_le.2 (lt_of_le_of_lt (measure_mono ?_) hM)
  exact Metric.closedBall_subset_ball (by linarith [Real.exp_pos (-M)])

end MoT.S09C
