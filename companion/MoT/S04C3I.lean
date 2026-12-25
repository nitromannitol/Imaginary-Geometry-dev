import MoT.S04C3H
import MoT.S04C3E
import MoT.S04C1H

/-!
# 4.C3o, part I: the unit bands of the lateral fields, orders between `1` and `4/γ²`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C3

open MoT.SRO3 MoT.S06O2 MoT.Anc MoT.S03A5 MoT.S03A6B

variable {γ : ℝ}

theorem band_compact : IsCompact (Anc.band 0) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm)
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp (0 + 1))).subset fun z hz => by
      rw [mem_closedBall_zero_iff]; exact hz.2)

theorem band_del : Anc.band 0 ⊆ points deletedPlane := fun z hz => by
  rw [points_del]
  intro h
  have h1 : Real.exp 0 ≤ ‖z‖ := hz.1
  rw [show z = 0 from h, norm_zero] at h1
  exact absurd h1 (not_le.2 (Real.exp_pos _))

theorem ebd_compact (s : Side) : IsCompact (ebd s 0) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage (continuous_const.mul continuous_id))
    ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Real.exp (0 + 1))).subset fun t ht => by
      have := (ebd_abs ht).2
      rw [mem_closedBall_zero_iff]; rwa [Complex.norm_real] at this)

theorem ord {q : ℝ} (hγ : γ ∈ Ioo 0 2) (hq' : q < 4 / γ ^ 2) : γ ^ 2 * q < 4 := by
  have := (lt_div_iff₀ (pow_pos hγ.1 2)).1 hq'
  linarith

theorem plane_zero (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 1 ≤ q) (hq' : q < 4 / γ ^ 2) :
    ∫⁻ Y, qArea γ Y (Anc.band 0) ^ q ∂latD < ⊤ :=
  kit_high (kit_area hγ (lm_cont del_ne0) gauss_latD) dens_area_meas dens_area_nonneg hq (by linarith [ord hγ hq']) band_del band_compact
    (lim_area ((S03A2.area_class hγ _ _ loc_latD).mono fun h H => H.self)) ((S03A2M.choice_borel γ).1 deletedPlane).1.aemeasurable

theorem edge_zero (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 1 ≤ q) (hq' : q < 4 / γ ^ 2) (s : Side) :
    ∫⁻ Y, edgeLen γ {0}ᶜ Y (ebd s 0) ^ q ∂gaussField hWin latH < ⊤ :=
  have hg : Cont2 (fun z w => 2 * lm z w) (points hWin ∪ onLine {0}ᶜ) := continuousOn_const.mul (lm_cont half_ne0)
  kit_high (kit_edge hγ flat0 hg gauss_latH) dens_edge_meas dens_edge_nonneg hq
    (by linarith [ord hγ hq']) (ebd_ne s 0) (ebd_compact s)
    (lim_edge ((S03A2.edge_class hγ _ _ _ flat0 S03S2.edge_latH).mono fun h H => H.self))
    ((S03A2M.choice_borel γ).2 hWin {0}ᶜ flat0).1.aemeasurable

/-- **Area of the unit bands**, order up to `4/γ²`, uniformly in the position. -/
theorem plane_high (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 1 ≤ q) (hq' : q < 4 / γ ^ 2) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
    ∫⁻ Y, planeArea γ (latField γ Y) (Anc.band x) ^ q ∂gaussField ⊤ latC ≤ C := by
  have hq0 : 0 < q := by linarith
  have hm : Measurable fun Y : Fld deletedPlane => qArea γ Y (Anc.band 0) ^ q :=
    ((Measure.measurable_coe (measurableSet_band 0)).comp ((S03A2M.choice_borel γ).1 deletedPlane).1).pow_const q
  refine ⟨_, ENNReal.mul_lt_top (fac_rpow_lt (γ := γ) hq0 γ) (plane_zero hγ hq hq'), fun x => ?_⟩
  have ha := Real.exp_pos (-x)
  refine (inv_le (S03F3.symm_plane.1 _ (Complex.ofReal_ne_zero.2 ha.ne')) _).trans ?_
  have hG : ∀ᵐ Y ∂gaussField ⊤ latC, Sk03.AreaGood γ (restrictField deletedPlane Y) :=
    ae_of_ae_map meas_rest.aemeasurable ((MoT.Sk03.A2a_of hγ loc_latD).mono fun Y H => H.1)
  calc _ ≤ ∫⁻ Y, fac γ γ ^ q * qArea γ (restrictField deletedPlane Y) (Anc.band 0) ^ q ∂gaussField ⊤ latC := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG] with Y H
        unfold planeArea
        rw [plane_lat Y ha, ← fac_rpow hq0]
        exact ENNReal.rpow_le_rpow ((area_bound hγ del_ne0 (conf_del ha) H).trans
          (mul_le_mul' le_rfl (measure_mono inter_subset_left))) hq0.le
    _ = _ := by rw [lintegral_const_mul' _ _ (fac_rpow_lt hq0 γ).ne, latD, lintegral_map hm meas_rest]

/-- **Length of the unit bands of a bank**, order up to `4/γ²`, uniformly in the position. -/
theorem bank_high (hγ : γ ∈ Ioo 0 2) {q : ℝ} (hq : 1 ≤ q) (hq' : q < 4 / γ ^ 2) (s : Side) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
    ∫⁻ Y, bankLen γ (latField γ Y) s (Icc (Real.exp x) (Real.exp (x + 1))) ^ q ∂gaussField hWin latH ≤ C := by
  have hq0 : 0 < q := by linarith
  refine ⟨_, ENNReal.mul_lt_top (fac_rpow_lt (γ := γ) hq0 (γ / 2)) (edge_zero hγ hq hq' s), fun x => ?_⟩
  refine (inv_le (S03F3.symm_half.1 _ (Real.exp_pos (-x))) _).trans ?_
  rw [← lintegral_const_mul' _ _ (fac_rpow_lt hq0 (γ / 2)).ne]
  refine lintegral_mono_ae ?_
  filter_upwards [MoT.Sk03.A2b_of hγ flat0 S03S2.edge_latH] with Y H
  rw [← fac_rpow hq0]
  exact ENNReal.rpow_le_rpow (edge_bound hγ s x H) hq0.le

/-- Moments of the banks of the disk with maximum zero. -/
theorem bank_fin_high (hγ : γ ∈ Ioo 0 2) {c q : ℝ} (hc : 0 < c) (hq : 1 ≤ q) (hq' : q < 4 / γ ^ 2) (s : Side) :
    ∫⁻ h, bankTotal γ h s ^ q ∂maxZero γ c < ⊤ := by
  obtain ⟨C, hC, h⟩ := bank_high hγ hq hq' s
  exact bank_moment hγ hc (by linarith) s hC h

/-- Moments of the area of the sphere with maximum zero. -/
theorem sphere_fin_high (hγ : γ ∈ Ioo 0 2) {c q : ℝ} (hc : 0 < c) (hq : 1 ≤ q) (hq' : q < 4 / γ ^ 2) :
    ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂maxZeroC γ c < ⊤ := by
  obtain ⟨C, hC, h⟩ := plane_high hγ hq hq'
  exact sphere_moment (by linarith) (tot_moment hγ hc (by linarith) hC h)

/-- **4.C3o, moments of order between `1` and `4/γ²`** (text 06-levels 436-483). -/
theorem moments_aux (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 1 < q) (hq' : q < 4 / γ ^ 2) :
    (∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
    (0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
      ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
    0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ c ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ c < ⊤ := by
  have hq0 : 0 < q := by linarith
  have bf := bank_fin_high hγ hc hq.le hq'
  refine ⟨⟨∫⁻ h, bankTotal γ h .left ^ q ∂maxZero γ c, (S04C1.size_bank hγ c .left).lint_pos q hq0, bf _, fun s => ?_⟩,
    ⟨(S04C1.size_per hγ c).lint_pos q hq0, ?_⟩, mass_pos (meas_sphere γ) (sphere_pos hγ hc) q, sphere_fin_high hγ hc hq.le hq'⟩
  · cases s
    · rfl
    · exact S04C1.bank_symm γ c q
  · refine lt_of_le_of_lt (lintegral_mono fun h => add_rpow hq0 _ _) ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofNat_ne_top),
      lintegral_add_left ((meas_bank γ .left).pow_const q)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofNat_ne_top) (ENNReal.add_lt_top.2 ⟨bf _, bf _⟩)

end MoT.S04C3
