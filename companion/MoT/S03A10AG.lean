import MoT.S03A10AA
import MoT.S03A10AF
import MoT.S03A1A
import MoT.S03A9A
import MoT.S03S2AMain

/-!
# A10a, part G: the unit disk

`good_zb`: a zero boundary field on a disk is almost surely good. `unit_mom`: the logarithm of the central mass of the unit disk is in `L²`; the
text: "Both have finite second moment by the positive and negative mass estimates".
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03S2 MoT.Sk03

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem loc_zb {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) : LocGFF (ballW z r) (P.map Z) := by
  have h0 : ∀ ω, Z ω + regular (ballW z r) (fun _ => (0 : ℝ)) = Z ω := fun ω => by rw [Lib.N25_2.regular_zero, add_zero]
  have hd : DomGFF (ballW z r) (P.map Z) := by
    refine ⟨Ω, inferInstance, P, Z, fun _ _ => 0, hZ, fun _ => continuousOn_const, ?_, ?_⟩
    · simp only [h0]; exact hZ.2.1.aemeasurable
    · simp only [h0]; exact Measure.AbsolutelyContinuous.rfl
  refine locGFF_of fun x hx => ?_
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball z r from hx))
  exact ⟨ε, hε, h, S03S2A.n3_S2a.1 z r _ hd x ε hε h⟩

theorem good_zb (hγ : γ ∈ Ioo 0 2) {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) : ∀ᵐ ω ∂P, AreaGood γ (Z ω) := by
  have hL := loc_zb hZ
  have h : ∀ᵐ h ∂(P.map Z), AreaGood γ h := by
    filter_upwards [S03A2.area_class hγ _ _ hL, S03A2M.class_test.1 _ _ hL] with h H ht
    exact ⟨H.self.lim, H.self.bands, ht⟩
  exact ae_of_ae_map hZ.2.1.aemeasurable h

theorem log_sq_le {x : ℝ} (hx : 0 < x) : Real.log x ^ 2 ≤ 4 * (x + x⁻¹) := by
  have key : ∀ y : ℝ, 1 ≤ y → Real.log y ^ 2 ≤ 4 * y := fun y hy => by
    have h0 : 0 < √y := Real.sqrt_pos.2 (by linarith)
    have h1 := Real.log_le_sub_one_of_pos h0
    rw [Real.log_sqrt (by linarith)] at h1
    have h2 := Real.log_nonneg hy
    have h3 := Real.sq_sqrt (show 0 ≤ y by linarith)
    nlinarith
  have hi : 0 < x⁻¹ := inv_pos.2 hx
  rcases le_total 1 x with h | h
  · linarith [key x h]
  · have := key x⁻¹ ((one_le_inv₀ hx).2 h)
    rw [Real.log_inv, neg_sq] at this
    linarith

theorem mean_fin (hγ : γ ∈ Ioo 0 2) {Z : Ω → Fld (ballW 0 1)} (hZ : GFF P Z fun _ => 0) :
    ∫⁻ ω, qArea γ (Z ω) (Metric.ball 0 (1 / 2)) ∂P < ⊤ := by
  obtain ⟨β, -, H⟩ := S03A1A.area_exists hγ
  have hA : S03A1A.AreaConv γ β P Z := (H Ω inferInstance P).1 0 1 Z (gff_iff_zb.1 hZ).2
  obtain ⟨f, hf1, hf0, hfr⟩ := exists_continuous_zero_one_of_isClosed (X := ℂ) (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 3 / 4)).isClosed_compl
    (Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := 1 / 2)) (Set.disjoint_left.2 fun x hx hx' =>
      hx (Metric.closedBall_subset_ball (by norm_num) hx'))
  have hs : tsupport f ⊆ Metric.closedBall (0 : ℂ) (3 / 4) := closure_minimal (fun x hx => by
    by_contra h
    exact hx (hf1 fun h' => h (Metric.ball_subset_closedBall h'))) Metric.isClosed_closedBall
  have hsU : tsupport f ⊆ points (ballW 0 1) := hs.trans (Metric.closedBall_subset_ball (by norm_num))
  have hc : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have hI := (hA.2 f f.continuous hc hsU).1
  have hlt : ∫⁻ ω, ENNReal.ofReal (∫ x, f x ∂qArea γ (Z ω)) ∂P < ⊤ :=
    (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
      (by simpa [hasFiniteIntegral_iff_norm] using hI.2)
  refine (lintegral_mono_ae ?_).trans_lt hlt
  filter_upwards [good_zb hγ hZ] with ω G
  have hi := S03A2.integrable_cc f.continuous hc subset_rfl (G.lim.2.1 _ hc.isCompact hsU)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hfr x).1),
    ← lintegral_indicator_one Metric.isOpen_ball.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Metric.ball (0 : ℂ) (1 / 2)
  · rw [indicator_of_mem hx, hf0 (Metric.ball_subset_closedBall hx)]; simp
  · rw [indicator_of_notMem hx]; exact zero_le

theorem meas_lg (γ ε : ℝ) {U : Window} (w : ℂ) : Measurable fun h : Fld U => lg γ ε h w :=
  ((((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp (S03A2M.area_borel γ U).1).ennreal_toReal).log).const_mul _

/-- The central mass is positive. -/
theorem pos_zb (hγ : γ ∈ Ioo 0 2) {w : ℂ} {R : ℝ} (hR : 0 < R) {Z : Ω → Fld (ballW w R)} (hZ : GFF P Z fun _ => 0) :
    ∀ᵐ ω ∂P, qArea γ (Z ω) (Metric.ball w (R / 2)) ≠ 0 := by
  have h := (S03A9A.central_mass hγ one_pos Ω inferInstance P).1 w R Z hR hZ
  have hm : Measurable fun ω => qArea γ (Z ω) (Metric.ball w (R / 2)) ^ (-1 : ℝ) :=
    (((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp (S03A2M.area_borel γ _).1).comp hZ.2.1).pow_const _
  filter_upwards [ae_lt_top hm h.ne] with ω hω h0
  rw [h0, ENNReal.zero_rpow_of_neg (by norm_num)] at hω
  exact lt_irrefl _ hω

theorem unit_mom (hγ : γ ∈ Ioo 0 2) {Z : Ω → Fld (ballW 0 1)} (hZ : GFF P Z fun _ => 0) :
    eLpNorm (fun ω => lg γ (1 / 2) (Z ω) 0) 2 P < ⊤ := by
  have h1 := mean_fin hγ hZ
  have h2 := (S03A9A.central_mass hγ one_pos Ω inferInstance P).1 0 1 Z one_pos hZ
  have hm : Measurable fun ω => qArea γ (Z ω) (Metric.ball 0 (1 / 2)) :=
    ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp (S03A2M.area_borel γ _).1).comp hZ.2.1
  have hsq : eLpNorm (fun ω => lg γ (1 / 2) (Z ω) 0) 2 P ^ 2 < ⊤ := by
    rw [sq_eLpNorm]
    have hb : ∫⁻ ω, ENNReal.ofReal (γ⁻¹ ^ 2 * 4) * (qArea γ (Z ω) (Metric.ball 0 (1 / 2)) + qArea γ (Z ω) (Metric.ball 0 (1 / 2)) ^ (-1 : ℝ)) ∂P
        < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h1, h2⟩)
    refine (lintegral_mono_ae ?_).trans_lt hb
    filter_upwards [good_zb hγ hZ, pos_zb hγ one_pos hZ] with ω G h0
    have hf := fin_ball (w := 0) (ε := 1 / 2) G (Metric.closedBall_subset_ball (by norm_num))
    set a := qArea γ (Z ω) (Metric.ball 0 (1 / 2)) with ha
    have hp := ENNReal.toReal_pos h0 hf
    have e : a + a ^ (-1 : ℝ) = ENNReal.ofReal (a.toReal + a.toReal⁻¹) := by
      rw [ENNReal.ofReal_add hp.le (inv_pos.2 hp).le, ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal hf, ENNReal.rpow_neg_one]
    rw [e, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold lg
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_sq_le hp) (sq_nonneg _)
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h] at hsq
  exact absurd hsq (by simp)

end MoT.S03A10A
