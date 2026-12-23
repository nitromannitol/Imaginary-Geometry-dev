import IGBlueprint.Lib.ExtYuGen
import IGBlueprint.Lib.ExtYuHolder
import InteractingSLE.Spec.Exist.Param12Kernel

/-!
# Two flow lines of one field form a pair of arms
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (chiC)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint
open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Sec7.PocketStopWallsFin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem test_zero (φ : TestOn upperHalfPlaneOpens) {z : ℂ} (hz : z ∉ QuantumZipper.H) : φ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)

omit [IsProbabilityMeasure P] in
/-- A mean may be shifted together with the centring. -/
theorem IsMeanGiven.shift {X : Ω → DistOn upperHalfPlaneOpens} {Λ : Ω → Set ℂ} {u u' : ℂ → ℝ} {m : Ω → ℂ → ℝ} {a : ℝ}
    (h : IsMeanGiven P X Λ u m) (hu : ∀ z ∈ QuantumZipper.H, u' z = u z + a) :
    IsMeanGiven P X Λ u' (fun ω z => m ω z + a) := by
  obtain ⟨g, hg, hm⟩ := h
  refine ⟨g, hg, hm.mono fun ω ⟨h1, h2⟩ => ⟨fun z hz => (h1 z hz).add (InnerProductSpace.harmonicAt_const _),
    fun φ hφ => ?_⟩⟩
  rw [h2 φ hφ]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ QuantumZipper.H
  · simp only [hu z hz]; ring
  · simp only [test_zero φ hz, mul_zero]

omit mΩ in
theorem centred_shift {h h' : Ω → HField} {u u' : ℂ → ℝ} {a : ℝ} (hu : InnerProductSpace.HarmonicOnNhd u QuantumZipper.H)
    (hu' : InnerProductSpace.HarmonicOnNhd u' QuantumZipper.H) (he : ∀ z ∈ QuantumZipper.H, u' z = u z + a)
    (hh : ∀ ω φ, h' ω φ = h ω φ + a * ∫ z, φ z) : centredField h' u' = centredField h u := by
  funext ω
  ext φ
  rw [centredField_apply h' hu', centredField_apply h hu, hh]
  have e : ∫ z, u' z * φ z = (∫ z, u z * φ z) + a * ∫ z, φ z := by
    have i1 : Integrable fun z => u z * φ z := (continuous_mul_testOn hu φ).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.mul_left)
    have i2 : Integrable fun z => a * φ z :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    rw [← integral_const_mul, ← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ QuantumZipper.H
    · simp only [he z hz]; ring
    · simp only [test_zero φ hz, mul_zero, add_zero]
  rw [e]; ring

/-- **The pair of lines.** -/
theorem lines_arms {κ ρ θ₁ θ₂ : ℝ} {b : Steps} {h : Ω → HField} {ηR ηL : Ω → ℝ≥0 → ℂ} {ζR ζL : Ω → ℝ≥0∞}
    (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid) (hρ : -2 < ρ) (hθ : (θ₂ - θ₁) * chiC κ = lam κ * (ρ + 2))
    (hlegR : (b.word κ 0 θ₁).legal) (hlegL : (b.word κ 0 θ₂).legal)
    (hh : IsGFFWithBoundaryData P h b.value b.changes) (hR : IsFlowLine κ b.value b.changes 0 θ₁ P h ηR ζR)
    (hL : IsFlowLine κ b.value b.changes 0 θ₂ P h ηL ζL) :
    ∃ (h' : Ω → HField) (u : ℂ → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : _ → ℝ≥0 → Ω → ℝ)
      (VR : _ → ℝ≥0 → Ω → ℝ) (Bm : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (L R : Ω → ℝ≥0 → ℂ) (M : Curve → ℂ → ℝ),
      Arms P κ ρ (b.word κ 0 θ₂) h' u (flowLineXL b.value b.changes 0) (flowLineRhoL κ b.value b.changes 0 θ₁)
        (flowLineXR b.value b.changes 0) (flowLineRhoR κ b.value b.changes 0 θ₁) 𝓕 W VL VR Bm ζ L R M ∧
      ∀ᵐ ω ∂P, codeCurve (L ω) = completedTrace (ηL ω) (ζL ω) ∧ codeCurve (R ω) = completedTrace (ηR ω) (ζR ω) := by
  have hχ : 0 < chiC κ := Sec4.chiC_pos hκ hκ4
  have hlam : 0 < lam κ := Sec4.sleLambda_pos hκ
  have hθ' : θ₁ < θ₂ := by
    have h1 : 0 < (θ₂ - θ₁) * chiC κ := by rw [hθ]; exact mul_pos hlam (by linarith)
    linarith [pos_of_mul_pos_left h1 hχ.le]
  have hordi : ordinary κ := ⟨hκ, hκ4.le⟩
  obtain ⟨u₀, hu₀, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  obtain ⟨L, M, Lc, Lm, gL, mL, iL, pL, lL⟩ := exists_arm hκ hκ4 hb hlegL hh hL hu₀
  obtain ⟨_, _, _, _, gR, _⟩ := exists_arm hκ hκ4 hb hlegR hh hR hu₀
  have hord := ae_ordered hκ hκ4 hb hθ' hlegR hlegL hh hR hL hu₀
  have hlife := N5_2.ae_life_top hκ hlegR hR
  obtain ⟨h', 𝓕, W, VL, VR, Bm, htr, hC, hgt⟩ := hR
  have hF := Theorem15.isOrderedForceWord_flowLine b.value b.changes 0
  obtain ⟨u, hu, -⟩ := Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData (κ := κ)
    (ρL := flowLineRhoL κ b.value b.changes 0 θ₁) (ρR := flowLineRhoR κ b.value b.changes 0 θ₁)
    (vL := flowLineXL b.value b.changes 0) (vR := flowLineXR b.value b.changes 0)
  have heq : ∀ z ∈ QuantumZipper.H, u z = u₀ z + θ₁ * chiC κ := fun z hz => by
    have := Exist.eqOn_flowLine_harmonicExtension hκ hb 0 θ₁ hu₀ hu hz
    simpa using this
  have hX : centredField h' u = centredField h u₀ := centred_shift hu₀.1 hu.1 heq fun ω φ =>
    htr ω φ φ fun z => by simp
  obtain ⟨hdrv, -⟩ := hC.2.2.2
  set R : Ω → ℝ≥0 → ℂ := fun ω t => LP.traceAt t (regDrv W ζR ω) with hRdef
  have hpath : ∀ᵐ ω ∂P, R ω = ηR ω ∧ IsGeneratingTrace (fun t => W t ω) ⊤ (ηR ω) := by
    filter_upwards [hC.1.2.2.2.2, hlife, hgt] with ω hp hζ h1
    have huniv : {s : ℝ≥0 | (s : ℝ≥0∞) < ζR ω} = univ := by
      ext s; simp only [hζ, ENNReal.coe_lt_top, mem_ofPred_eq, mem_univ]
    have hc : Continuous fun t => W t ω := by
      have := hp.2.2.2.1; rw [huniv] at this; exact continuousOn_univ.1 this
    have e : (fun t => ηR ω t - ((0 : ℝ) : ℂ)) = ηR ω := by funext t; simp
    rw [e, hζ] at h1
    refine ⟨funext fun t => ?_, h1⟩
    show LP.traceAt t (regDrv W ζR ω) = ηR ω t
    rw [regDrv_eq hc hζ]
    exact LP.traceAt_eq_of_isGeneratingTrace h1 hc.continuousOn hp.1 ENNReal.coe_lt_top
  have hdet := Exist.Param12.hasFieldDeterminedHistories N2_3.theorem12 N2_3.theorem13 hκ hF P 𝓕 W VL VR Bm ζR h' hC
  refine ⟨h', u, 𝓕, W, VL, VR, Bm, ζR, L, R, M,
    { coup := hC, mean := hu, drv := hdrv, life := hlife, det := ?_, Lc := Lc, Lm := Lm, marked := ?_, given := ?_,
      point := ?_, lawL := lL, pair := ?_, trace := ?_, Rm := ?_, adapt := ?_ }, ?_⟩
  · obtain ⟨Ψ, hΨ, hΨe⟩ := hdet
    refine ⟨fun g => Ψ (g + SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens u),
      hΨ.comp (measurable_add_dist _), hΨe.mono fun ω hω => ?_⟩
    simp only [centredField, sub_add_cancel]
    exact hω
  · rw [hX]; exact mL
  · rw [hX]
    have := iL.shift heq
    have e : (fun (ω : Ω) z => M (codeCurve (L ω)) z - θ₂ * chiC κ + θ₁ * chiC κ) =
        fun ω z => M (codeCurve (L ω)) z - lam κ * (ρ + 2) := by
      funext ω z; rw [← hθ]; ring
    rwa [e] at this
  · exact ae_of_ae_map lL.1 (by rw [lL.2]; exact pL)
  · have q₃ := ae_of_ae_map lL.1 (by rw [lL.2]; exact N5_3Fin.legal_good hordi hlegL)
    have q₄ := ae_of_ae_map lL.1 (by rw [lL.2]; exact (n4_5 κ _ hordi (N5_2.ready_of_legal hlegL)).2.2 hlegL)
    filter_upwards [gL, gR, hord, hpath, q₃, q₄] with ω ⟨t1, e1, k1, z1, w1⟩ ⟨t2, _, k2, z2, _⟩ ⟨o1, o2⟩ ⟨r1, _⟩ r₃ r₄
    rw [r1, e1]
    rw [e1] at w1 r₃ r₄
    exact ⟨r₃, r₄, by rw [w1, t1, finiteTrace_ct k1], k1, z1, k2, z2, o1, o2⟩
  · filter_upwards [hpath] with ω ⟨h1, h2⟩
    rw [h1]
    exact isLoewnerTrace_of_isGeneratingTrace h2
  · exact fun t => (LP.measurable_traceAt t).comp (measurable_pi_iff.2 fun s => measurable_regDrv_apply hdrv s)
  · exact fun ω ω' t hs s hst => LP.traceAt_congr fun r hr => hs r (hr.trans hst)
  · filter_upwards [gL, gR, hpath] with ω ⟨t1, e1, k1, z1, w1⟩ ⟨t2, _, k2, z2, _⟩ ⟨r1, _⟩
    refine ⟨w1, ?_⟩
    rw [r1, codeCurve_eq k2.1 k2.2.2.2, t2]

end IGBlueprint.Lib.ExtYu
