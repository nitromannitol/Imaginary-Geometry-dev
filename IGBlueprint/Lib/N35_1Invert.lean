import IGBlueprint.Lib.N24_4Marginal
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N21_2LogIntegrable
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N29_1GivenBank
import IGBlueprint.Lib.N22_1MaxGraph
import IGBlueprint.Lib.N21_2WindowMarginal
import IGBlueprint.Lib.N21_2WPZeroMass

/-! Inversion invariance of the whole-plane field modulo a period. The
inverted field of a whole-plane field has, away from zero, the law of
the field itself. The characters agree, because the covariance of two
zero-mass tests does not change under the inversion. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N21_2 N22_1

theorem points_deletedPlane : points deletedPlane = ({0} : Set ℂ)ᶜ :=
  isOpen_compl_singleton.interior_eq

/-- The logarithmic potential of a test is finite at every point. -/
theorem integrable_log_test (φ : ℂ → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (z : ℂ) :
    Integrable (fun w => -Real.log ‖z-w‖ * φ w) := by
  have h1 : HasCompactSupport (fun u => φ (u+z)) :=
    hc.comp_homeomorph (Homeomorph.addRight z)
  have h2 : Integrable (fun u : ℂ => Real.log ‖u‖ * φ (u+z)) := by
    have := QuantumZipper.K3.locallyIntegrable_log_norm.integrable_smul_right_of_hasCompactSupport
      (g := fun u => φ (u+z)) (hφ.comp (continuous_id.add continuous_const)) h1
    simpa only [smul_eq_mul] using this
  refine (h2.comp_sub_right z).neg.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [Pi.neg_apply, sub_add_cancel, neg_mul, norm_sub_rev z w]

/-- The covariance of two copies of a zero-mass test on the punctured
plane does not change when the test is pushed by the inversion. -/
theorem planeCov_invert (φ ψ : Test ⊤) (h0 : (∫ z, φ z) = 0)
    (hs : tsupport (φ : ℂ → ℝ) ⊆ ({0} : Set ℂ)ᶜ)
    (hpush : ∀ a : ℂ → ℝ, (∫ y, a y * ψ y) = ∫ z, a z⁻¹ * φ z) :
    planeCov ψ ψ = planeCov φ φ := by
  have he (α : Test ⊤) : planeCov α α = ∫ z, (∫ w, -Real.log ‖z-w‖ * α w) * α z := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_right_comm _ _ _)
  set κ : ℝ := ∫ w, Real.log ‖w‖ * φ w with hκ
  have hL : Integrable (fun w : ℂ => Real.log ‖w‖ * φ w) := by
    have := QuantumZipper.K3.locallyIntegrable_log_norm.integrable_smul_right_of_hasCompactSupport
      (g := fun u => φ u) φ.continuous φ.hasCompactSupport
    simpa only [smul_eq_mul] using this
  have hφi : Integrable (fun w => φ w) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hz0 : (0:ℂ) ∉ tsupport (φ : ℂ → ℝ) := fun h => hs h rfl
  have h00 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport hz0
  have hin : ∀ z : ℂ, z ≠ 0 → (∫ w, -Real.log ‖z⁻¹-w‖ * ψ w) =
      (∫ w, -Real.log ‖z-w‖ * φ w) + κ := by
    intro z hz
    rw [hpush]
    have hF := integrable_log_test φ φ.continuous φ.hasCompactSupport z
    have hG : Integrable (fun w => Real.log ‖z‖ * φ w + Real.log ‖w‖ * φ w) :=
      (hφi.const_mul _).add hL
    have e : (∫ w, -Real.log ‖z⁻¹-w⁻¹‖ * φ w) =
        ∫ w, -Real.log ‖z-w‖ * φ w + (Real.log ‖z‖ * φ w + Real.log ‖w‖ * φ w) := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne volume z] with w hw
      by_cases hw0 : w = 0
      · subst hw0; simp [h00]
      rw [inv_sub_inv hz hw0, norm_div, norm_mul, norm_sub_rev w z,
        Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hw.symm))
          (mul_ne_zero (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hw0)),
        Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hw0)]
      ring
    rw [e, integral_add hF hG, integral_add (hφi.const_mul _) hL, integral_const_mul, h0,
      mul_zero, zero_add]
  have hU : Integrable (fun z => (∫ w, -Real.log ‖z-w‖ * φ w) * φ z) := by
    have h := (integrable_test_log_prod φ).neg.integral_prod_left
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.neg_apply]
    ring
  rw [he, he, hpush (fun x => ∫ w, -Real.log ‖x-w‖ * ψ w)]
  have e : (∫ z, (∫ w, -Real.log ‖z⁻¹-w‖ * ψ w) * φ z) =
      ∫ z, (∫ w, -Real.log ‖z-w‖ * φ w) * φ z + κ * φ z := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0:ℂ)] with z hz
    rw [hin z hz, add_mul]
  rw [e, integral_add hU (hφi.const_mul _), integral_const_mul, h0, mul_zero, add_zero]

/-- The whole-plane field and its inversion have the same law away
from zero, for every additive constant of the inversion. -/
theorem inversion_law {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Measurable (fun h : WPField r =>
      reduceField r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => c) (-h.rep))) ∧
    (wpField r).map (fun h =>
        reduceField r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => c) (-h.rep)))
      = (wpField r).map (fun h => h.part deletedPlane) := by
  have hν : IsWPField (wpField r) := Classical.epsilon_spec (exists_isWPField hr)
  have := hν.1
  have hne : (points deletedPlane).Nonempty := ⟨1, by rw [points_deletedPlane]; simp⟩
  have htop : (points (⊤ : IGBlueprint.Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨φd, hφd⟩ := Lib.N30_2BoundaryHilbertSchmidt.exists_unit_anchor hne
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (points deletedPlane) := by
    rw [points_deletedPlane]; exact differentiableOn_inv
  have hi : InjOn (fun z : ℂ => z⁻¹) (points deletedPlane) := inv_injective.injOn
  have hm : MapsTo (fun z : ℂ => z⁻¹) (points deletedPlane) (points (⊤ : IGBlueprint.Window)) :=
    fun _ _ => by trivial
  have hb : ContinuousOn (fun _ : ℂ => c) (points deletedPlane) := continuousOn_const
  have hrep : Measurable (fun h : WPField r => h.rep) :=
    Lib.N29_1.measurable_rep_window (U := ⊤) htop hr
  have hneg : Measurable (fun g : Fld (⊤ : IGBlueprint.Window) => -g) := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    exact (N25_2.measurable_eval φ).neg
  have hred : Measurable (reduceField (U := deletedPlane) r) := fun _ h => h
  have hA : Measurable (fun h : WPField r =>
      reduceField r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => c) (-h.rep))) :=
    hred.comp ((N25_6.measurable_pullAdd_window hd hi hm hb).comp (hneg.comp hrep))
  have hB : Measurable (fun h : WPField r => h.part deletedPlane) :=
    measurable_mod_part hr le_top htop
  refine ⟨hA, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := wpField r) hA.aemeasurable).2 hν.1
  have := (Measure.isProbabilityMeasure_map_iff (μ := wpField r) hB.aemeasurable).2 hν.1
  refine modField_unique_of_characters hr hφd fun φ hφ => ?_
  obtain ⟨P, hs, happ, hint, -⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  have hmeas : Measurable (fun x : ModField deletedPlane r => x.character φ) :=
    measurable_character_window hr hφd
  rw [integral_map hA.aemeasurable hmeas.aestronglyMeasurable,
    integral_map hB.aemeasurable hmeas.aestronglyMeasurable]
  set e : Test (⊤ : IGBlueprint.Window) := asTest ⊤ φ with he
  have hev : ∀ z, e z = φ z := fun z => by
    rw [he]; exact N4_7.asTest_apply (le_top : deletedPlane ≤ ⊤) φ z
  have hme : mass e = mass φ := integral_congr_ae (Filter.Eventually.of_forall hev)
  have hmP : mass (P φ) = mass φ := by
    have := hint (fun _ => 1) φ
    simpa only [one_mul, mass] using this
  have hmN : mass (-(P φ)) = -mass φ := by
    show (∫ z, -(P φ z)) = -mass φ
    rw [integral_neg]
    exact congrArg Neg.neg hmP
  have hL : ∀ h : WPField r,
      (reduceField r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => c) (-h.rep))).character φ
        = h.character (-(P φ)) * cis (c * mass φ) := by
    intro h
    rw [character_reduce_window hr hφd hφ, happ]
    unfold ModField.character
    rw [map_neg, ← N21_2.cis_add, integral_const_mul]
    rfl
  have hR : ∀ h : WPField r, (h.part deletedPlane).character φ = h.character e := by
    intro h
    unfold ModField.part
    rw [character_reduce_window hr hφd hφ]
    unfold ModField.character
    rw [N4_7.restrictField_apply (le_top : deletedPlane ≤ ⊤), he]
  simp_rw [hL, hR]
  have hrN : resonant r (-(P φ)) := by
    obtain ⟨n, hn⟩ := hφ
    exact ⟨-n, by rw [hmN]; push_cast; linear_combination -hn⟩
  have hre : resonant r e := by simpa only [resonant, hme] using hφ
  rw [integral_mul_const, hν.2 _ hrN, hν.2 _ hre, hmN, hme]
  by_cases h0 : mass φ = 0
  · rw [if_pos (by rw [h0, neg_zero]), if_pos h0, h0, mul_zero]
    have hc1 : cis 0 = 1 := by simp [cis]
    rw [hc1, mul_one]
    have hsq : planeCov (-(P φ)) (-(P φ)) = planeCov (P φ) (P φ) := by
      have := planeCov_smul_self (P φ) (-1)
      simpa only [neg_one_smul, neg_one_sq, one_mul] using this
    rw [hsq, planeCov_invert e (P φ) (hme.trans h0)]
    · rw [show (e : ℂ → ℝ) = φ from funext hev, ← points_deletedPlane]
      exact φ.tsupport_subset
    · intro a
      rw [hint a φ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
        dsimp only; rw [hev])
  · rw [if_neg (neg_ne_zero.2 h0), if_neg h0, zero_mul]

end IGBlueprint.Lib.N35_1
