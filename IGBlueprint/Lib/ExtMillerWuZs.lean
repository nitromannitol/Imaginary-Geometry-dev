import IGBlueprint.Lib.ExtMillerWuZo
import IGBlueprint.Lib.ExtMillerWuLoc

/-!
# Miller–Wu, intersection dimension: shifts by compactly supported functions
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory Metric
open InteractingSLE LQGMetric LQGMetric.MarkovZB
open scoped NNReal ENNReal ComplexConjugate Laplacian

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1Fin IGBlueprint.Lib.N22_1Fin
open InteractingSLE.Restart InteractingSLE.Restart.FlowStopIdentCM InteractingSLE.Restart.FlowStopIdentCMI
open SupercriticalConformalCovariance.GM24 (smoothDist)

/-- Test functions of the half-plane. -/
abbrev HZ := zsSub (hWin : Set ℂ)

theorem hz_out (θ : HZ) {z : ℂ} (hz : z.im ≤ 0) : θ.1 z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => absurd (show 0 < z.im from θ.2.2.2 h) (not_lt.2 hz)

/-- The odd reflection, with the sign of the shift. -/
def oddCut (θ : HZ) : CMCut where
  f := fun z => -(θ.1 z - θ.1 (conj z))
  smooth := (θ.2.1.sub (θ.2.1.comp Complex.conjCLE.contDiff)).neg
  compact := (θ.2.2.1.sub (θ.2.2.1.comp_homeomorph Complex.conjCLE.toHomeomorph)).neg
  odd := fun z => by simp

theorem oddCut_eq (θ : HZ) {z : ℂ} (hz : z ∈ QuantumZipper.H) : (oddCut θ).f z = -θ.1 z := by
  show -(θ.1 z - θ.1 (conj z)) = _
  rw [hz_out θ (z := conj z) (by rw [Complex.conj_im]; exact neg_nonpos.2 (le_of_lt hz)), sub_zero]

theorem oddCut_src (θ : HZ) (z : ℂ) : (oddCut θ).src z = lapU θ z := by
  by_cases hz : z ∈ QuantumZipper.H
  · rw [CMCut.src_of_mem _ hz]
    have h1 : (oddCut θ).f =ᶠ[𝓝 z] fun y => -θ.1 y := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with y hy using oddCut_eq θ hy
    show -(-(2 * Real.pi)⁻¹ * Δ (oddCut θ).f z) = -(2 * Real.pi)⁻¹ * Δ θ.1 z
    rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds, LocalExt.laplacian_neg_apply]
    ring
  · rw [CMCut.src_of_notMem _ hz]
    exact (image_eq_zero_of_notMem_tsupport fun h => hz ((lapU θ).tsupport_subset h)).symm

/-- The shift as a field. -/
def tl (θ : HZ) : HField := smoothDist hWin θ.1

theorem meas_tl (θ : HZ) : Measurable fun g : HField => g + tl θ := N25_2.measurable_add_fld (tl θ)

theorem tl_eq (θ : HZ) : (smoothDist hWin fun z => (0 : ℝ) - (oddCut θ).f z) = tl θ := DFunLike.ext _ _ fun φ => by
  have h1 : ContinuousOn (fun z => (0 : ℝ) - (oddCut θ).f z) QuantumZipper.H :=
    (continuous_const.sub (oddCut θ).smooth.continuous).continuousOn
  rw [tl, SupercriticalConformalCovariance.GM24.smoothDist_apply (B := hWin) h1,
    SupercriticalConformalCovariance.GM24.smoothDist_apply (B := hWin) θ.2.1.continuous.continuousOn]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ QuantumZipper.H
  · show φ z * (0 - (oddCut θ).f z) = φ z * θ.1 z
    rw [oddCut_eq θ hz]; ring
  · show φ z * _ = φ z * _
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), zero_mul, zero_mul]

variable {k : ℝ} {b : Steps}

/-- The change of measure of the shift. -/
def tilt (b : Steps) (θ : HZ) : Measure HField := b.law.withDensity fun g =>
  ENNReal.ofReal ((∫ g, Real.exp (-g (lapU θ)) ∂b.law)⁻¹ * Real.exp (-g (lapU θ)))

theorem meas_lap (θ : HZ) : Measurable fun g : HField => g (lapU θ) := LQGMetric.measurable_distOn_apply _

theorem tilt_spec (hk : flowing k) (hb : b.valid) (θ : HZ) : Integrable (fun g : HField => Real.exp (-g (lapU θ))) b.law ∧
    0 < ∫ g, Real.exp (-g (lapU θ)) ∂b.law ∧ IsProbabilityMeasure (tilt b θ) := by
  have := N42_1Fin.prob_law hk hb
  have hint := integrable_exp_neg_of_isGFF hb (N27_4Fin.gff_law hb) (oddCut θ) (s := fun _ => lapU θ)
    (fun _ z => by rw [oddCut_src]) (meas_lap θ) (Eventually.of_forall fun g => tendsto_const_nhds)
  have hE := integral_exp_pos hint
  refine ⟨hint, hE, ⟨?_⟩⟩
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (ae_of_all _ fun x => (mul_pos (inv_pos.2 hE) (Real.exp_pos _)).le),
    integral_const_mul, inv_mul_cancel₀ hE.ne', ENNReal.ofReal_one]

/-- **The shifted field under the tilted law is the original field.** -/
theorem tilt_gff (hk : flowing k) (hb : b.valid) (θ : HZ) :
    IsGFFWithBoundaryData (tilt b θ) (fun g => g + tl θ) b.value b.changes := by
  have := N42_1Fin.prob_law hk hb
  obtain ⟨hint, hE, hp⟩ := tilt_spec hk hb θ
  have h := isGFFWithBoundaryData_shift hb (oddCut θ) (bR := b.value) (Ĵ := b.changes) (q := fun _ => 0)
    (FlowLocalityGen.isBoundedHarmonicExtension_sub_self _ _) (N27_4Fin.gff_law hb) (s := fun _ => lapU θ)
    (fun _ z => by rw [oddCut_src]) (fun z => by rw [oddCut_src]; exact tendsto_const_nhds)
    (meas_lap θ) (Eventually.of_forall fun g => tendsto_const_nhds) hint (inv_pos.2 hE) hp
  rw [tl_eq θ] at h
  exact h

theorem tilt_map (hk : flowing k) (hb : b.valid) (θ : HZ) : (tilt b θ).map (fun g => g + tl θ) = b.law := by
  have := (tilt_spec hk hb θ).2.2
  exact map_field hk hb (tilt_gff hk hb θ)

theorem tilt_ac (hk : flowing k) (hb : b.valid) (θ : HZ) : tilt b θ ≪ b.law ∧ b.law ≪ tilt b θ :=
  ⟨withDensity_absolutelyContinuous _ _, absolutelyContinuous_withDensity_exp (meas_lap θ) (inv_pos.2 (tilt_spec hk hb θ).2.1)⟩

/-- **Zero-one law for events invariant under compactly supported shifts.** -/
theorem zero_one_of_shift (hk : flowing k) (hb : b.valid) {A : Set HField} (hA : MeasurableSet A)
    (hinv : ∀ θ : HZ, ∀ᵐ g ∂b.law, (g ∈ A ↔ g + tl θ ∈ A)) : b.law A = 0 ∨ b.law A = 1 := by
  have := N42_1Fin.prob_law hk hb
  have hs := N25_6Fin.mean_spec hb
  have h2 : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hs.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have key : ∀ θ : HZ, ∫ g in A, Real.exp (-g (lapU θ)) ∂b.law = (b.law A).toReal * ∫ g, Real.exp (-g (lapU θ)) ∂b.law := fun θ => by
    obtain ⟨hint, hE, hp⟩ := tilt_spec hk hb θ
    have h1 : b.law A = tilt b θ A := by
      conv_lhs => rw [← tilt_map hk hb θ]
      rw [Measure.map_apply (meas_tl θ) hA]
      have h5 : ∀ᵐ g ∂tilt b θ, (g ∈ A ↔ g + tl θ ∈ A) := (tilt_ac hk hb θ).1.ae_le (hinv θ)
      exact measure_congr (h5.mono fun g hg => propext hg.symm)
    have h3 : tilt b θ A = ENNReal.ofReal ((∫ g, Real.exp (-g (lapU θ)) ∂b.law)⁻¹ * ∫ g in A, Real.exp (-g (lapU θ)) ∂b.law) := by
      rw [tilt, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _).restrict
        (ae_of_all _ fun x => (mul_pos (inv_pos.2 hE) (Real.exp_pos _)).le), integral_const_mul]
    have h4 : 0 ≤ ∫ g in A, Real.exp (-g (lapU θ)) ∂b.law := integral_nonneg fun _ => (Real.exp_pos _).le
    rw [h1, h3, ENNReal.toReal_ofReal (mul_nonneg (inv_pos.2 hE).le h4)]
    field_simp
  refine zero_one_of_lap N37_3.hWin_adm ⟨Complex.I, by show 0 < Complex.I.im; simp⟩ h2 (N25_2.gff_gffLaw N37_3.hWin_adm h2) hA
    fun θ => ?_
  have hlin : ∀ (t : ℝ) (g : HField), -g (lapU ((-t) • θ)) = t * g (lapU θ) := fun t g => by
    have : lapU ((-t) • θ) = (-t) • lapU θ := DFunLike.ext _ _ fun z => DFunLike.congr_fun (lapT_smul (-t) θ) z
    rw [this, map_smul, smul_eq_mul]; ring
  have hc := char_of_exp (μ := b.law) (S := A) (Λ := fun g => g (lapU θ)) (meas_lap θ)
    (fun t => by simpa only [hlin] using (tilt_spec hk hb ((-t) • θ)).1) (fun t => by simpa only [hlin] using key ((-t) • θ))
  have h1 : ∀ g : HField, cis (ctr b.mean (lapU θ) g) = cis (-∫ z, b.mean z * lapU θ z) * cis (g (lapU θ)) := fun g => by
    simp only [N26_1Fin.cis_eq_exp, ctr]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : ∫ h, A.indicator (fun _ => (1 : ℂ)) h ∂b.law = ((b.law A).toReal : ℂ) := by
    rw [integral_indicator hA, integral_const, measureReal_restrict_apply_univ, Complex.real_smul, mul_one]; rfl
  have h4 : ∫ h, A.indicator (fun _ => (1 : ℂ)) h * cis (ctr b.mean (lapU θ) h) ∂b.law = ∫ h in A, cis (ctr b.mean (lapU θ) h) ∂b.law := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    by_cases hh : h ∈ A <;> simp [indicator, hh]
  change ∫ h, A.indicator (fun _ => (1 : ℂ)) h * cis (ctr b.mean (lapU θ) h) ∂b.law =
    (∫ h, A.indicator (fun _ => (1 : ℂ)) h ∂b.law) * ∫ h, cis (ctr b.mean (lapU θ) h) ∂b.law
  rw [h4, h3]
  simp only [h1]
  rw [integral_const_mul, integral_const_mul, hc]
  ring

end IGBlueprint.Lib.ExtMillerWu
