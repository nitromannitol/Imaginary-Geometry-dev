import IGBlueprint.Lib.N24_3CollarNormal
import LQGMetric.Papers.GM.S2.Bilip
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric ComplexConjugate
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N74_1Collar LQGMetric

/-- A nonvanishing analytic reflection of an interior circle
transition has inversion symmetry on any complete doubled
annulus on which it is defined. -/
theorem circle_reflection_symmetry {r : ℝ} (hr : 0< r) (hr1 : r<1)
    {F : ℂ→ℂ}
    (hd : DifferentiableOn ℂ F {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hne : ∀ z∈{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},F z≠0)
    (hunit : ∀ z,‖z‖=1→‖F z‖=1) :
    ∀ z∈{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},F z=rf (F (rf z)) := by
  let A : Set ℂ := {z|r<‖z‖ ∧ ‖z‖< r⁻¹}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have heA : A=(LQGMetric.Blueprint.annulus (0:ℂ) r r⁻¹ : Set ℂ) := by
    ext z
    change (r<‖z‖ ∧ ‖z‖< r⁻¹)↔_
    simp [LQGMetric.Blueprint.annulus,sub_zero]
  have hAc : IsPreconnected A := heA.symm ▸ GM.Bilip.isPreconnected_annulus_zero hr.le
  have hrf : MapsTo rf A A := by
    intro z hz
    have hz0 := hr.trans hz.1
    change r<‖rf z‖ ∧ ‖rf z‖< r⁻¹
    rw [norm_rf]
    refine ⟨?_,(inv_lt_inv₀ hz0 hr).2 hz.1⟩
    have h := (inv_lt_inv₀ (inv_pos.2 hr) hz0).2 hz.2
    simpa only [inv_inv] using h
  let G : ℂ→ℂ := fun z=>rf (F (rf z))
  have hGd : DifferentiableOn ℂ G A := by
    intro z hz
    exact (differentiableAt_rf_comp (norm_pos_iff.1 (hr.trans hz.1))
      (hd.differentiableAt (hA.mem_nhds (hrf hz))) (hne _ (hrf hz))).differentiableWithinAt
  have h1 : (1:ℂ)∈A := by
    change r<‖(1:ℂ)‖ ∧ ‖(1:ℂ)‖< r⁻¹
    rw [norm_one]
    exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
  apply (hd.analyticOnNhd hA).eqOn_of_preconnected_of_frequently_eq
    (hGd.analyticOnNhd hA) hAc h1
  have hrot := tendsto_rot (show ‖(1:ℂ)‖=1 by simp)
  refine hrot.frequently (Frequently.of_forall fun t=>?_)
  have hnorm := norm_mul_cis (show ‖(1:ℂ)‖=1 by simp) t
  change F ((1:ℂ)*cis t)=rf (F (rf ((1:ℂ)*cis t)))
  rw [rf_of_norm_one hnorm,rf_of_norm_one (hunit _ hnorm)]

/-- A uniform positive lower bound for the inner transition yields
a uniform upper bound for its analytic reflection. This protects
all spatial derivatives on smaller doubled collars. -/
theorem circle_reflection_bound {r m : ℝ} (hr : 0< r) (hr1 : r<1) (hm : 0< m) (hm1 : m≤1)
    {F : ℂ→ℂ}
    (hd : DifferentiableOn ℂ F {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹})
    (hunit : ∀ z,‖z‖=1→‖F z‖=1)
    (hinner : ∀ z : ℂ,r<‖z‖→‖z‖<1→ m≤‖F z‖ ∧ ‖F z‖<1)
    (houter : ∀ z : ℂ,1<‖z‖→‖z‖< r⁻¹→1<‖F z‖) :
    ∀ z∈{z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹},‖F z‖≤ m⁻¹ := by
  have hn (z : ℂ) (hz : r<‖z‖ ∧ ‖z‖< r⁻¹) : F z≠0 := by
    apply norm_pos_iff.1
    rcases lt_trichotomy ‖z‖ 1 with h|h|h
    · exact hm.trans_le (hinner z hz.1 h).1
    · rw [hunit z h];norm_num
    · exact (show (0:ℝ)<1 by norm_num).trans (houter z h hz.2)
  have href := circle_reflection_symmetry hr hr1 hd hn hunit
  intro z hz
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · exact (hinner z hz.1 h).2.le.trans ((one_le_inv₀ hm).2 hm1)
  · rw [hunit z h]
    exact (one_le_inv₀ hm).2 hm1
  · have hz0 : 0<‖z‖ := zero_lt_one.trans h
    have hrz : r<‖rf z‖ := by
      rw [norm_rf]
      simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.2 hr) hz0).2 hz.2
    have hz1 : ‖rf z‖<1 := by rw [norm_rf];exact inv_lt_one_of_one_lt₀ h
    have hinner' := (hinner _ hrz hz1).1
    rw [href z hz,norm_rf]
    exact (inv_le_inv₀ (hm.trans_le hinner') hm).2 hinner'

end IGBlueprint.Lib.N24_3
