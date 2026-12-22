import IGBlueprint.Lib.N31_4
import IGBlueprint.Lib.N29_12FinOne
import IGBlueprint.Lib.N24_3FinStop
import IGBlueprint.Lib.N26_1FinField

/-!
# Node 30.2, step A2: the field law is not a point mass

`law_ne_dirac`: for a good seed the law of a fitting background is not a point mass. In a proper window a nonzero test has
positive variance; in the plane a test whose mass is one resonance has character zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_2FinA2

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N24_3Fin LQGMetric

/-- A test of mass one has positive variance in an admissible window. -/
theorem cov_ne_zero {U : Window} (hU : ZBAdmissible U) (hne : (points U).Nonempty) {φ : Test U} (hφ : mass φ = 1) :
    greenCov (points U) φ φ ≠ 0 := by
  intro h
  have h1 := sq_int_le (anch_of_adm hU hne) hne (InteractingSLE.GFF.testIncl U ⊤ φ) ⟨φ, N31_4.mem_zeroSpace φ⟩
  have h2 : ((InteractingSLE.GFF.testIncl U ⊤ φ : TestC) : ℂ → ℝ) = φ := InteractingSLE.GFF.coe_testIncl le_top φ
  rw [h2] at h1
  have h3 : (∫ z, φ z * φ z) ^ 2 ≤ 0 := by
    refine h1.trans ?_
    show greenCov (points U) φ φ * _ ≤ 0
    rw [h, zero_mul]
  have h4 : 0 < ∫ z, φ z * φ z := by
    obtain ⟨z, hz⟩ : ∃ z, φ z ≠ 0 := by
      by_contra hn
      push Not at hn
      have : mass φ = 0 := by unfold mass; simp [hn]
      rw [hφ] at this; exact one_ne_zero this
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) (φ.continuous.mul φ.continuous)
      φ.hasCompactSupport.mul_left (fun z => mul_self_nonneg _) (mul_ne_zero hz hz)
  exact (pow_pos h4 2).not_ge h3

/-- **The field law is not a point mass.** -/
theorem law_ne_dirac {p : Seed} (hp : p.good) {b : Background} (hb : b.fits p) (f : Fld b.U) :
    b.law ≠ Measure.dirac f := by
  intro h
  have hd : ∀ φ : Test b.U, ∫ g, cis (g φ) ∂b.law = cis (f φ) := fun φ => by
    rw [h, integral_dirac' _ _ (N21_2Fin.measurable_cis_pair φ).stronglyMeasurable]
  have hc : ∀ t : ℝ, ‖cis t‖ = 1 := fun t => by unfold cis; exact Complex.norm_exp_ofReal_mul_I t
  rcases N25_1Fin.bg_cases hb with ⟨h1, U, m, rfl, hU, hm, hcn⟩ | ⟨-, rfl⟩
  · obtain ⟨φ, hφ⟩ := N25_2Pin.exists_mass_one hcn.nonempty
    have h2 : (Background.proper U m).law = gffLaw U m := ite_eq_right h1
    have hG := N25_2.gff_gffLaw hU.2 ((N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet)
    have h3 := N26_1Fin.gff_char hU.2 hG φ
    have h4 := hd φ
    rw [h2] at h4
    have h5 := congrArg norm (h3.symm.trans h4)
    rw [hc] at h5
    unfold charGaussian at h5
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at h5
    refine cov_ne_zero hU.2 hcn.nonempty hφ ?_
    simp at h5
    exact h5
  · have hr : 0 < p.r := N21_3Fin.r_pos hp
    obtain ⟨φ, hφ⟩ := N25_2Pin.exists_mass_one (V := ⊤) ⟨0, trivial⟩
    have hχ : mass ((2 * π / p.r) • φ) = 2 * π / p.r := by
      show ∫ z, (2 * π / p.r) * φ z = _
      rw [integral_const_mul]
      show _ * mass φ = _
      rw [hφ, mul_one]
    have h2 := N25_1Fin.planeChar_of_law (P := (Background.plane p.r).law) (h := id) hr measurable_id Measure.map_id
      ((2 * π / p.r) • φ) ⟨1, by rw [hχ]; field_simp; simp⟩
    rw [ite_eq_right (by rw [hχ]; positivity)] at h2
    have h3 := congrArg norm ((hd _).symm.trans h2)
    rw [hc, norm_zero] at h3
    exact one_ne_zero h3

end IGBlueprint.Lib.N30_2FinA2
