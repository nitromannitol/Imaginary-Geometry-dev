import IGBlueprint.Lib.ExtYuMean
import IGBlueprint.Lib.ExtYuPocket
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.N5_3FinChar
import IGBlueprint.Lib.N5_2U
import IGBlueprint.Lib.N15_1Same
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N15_6
import InteractingSLE.Spec.Theorem15Inputs
import InteractingSLE.Spec.Sec4.Aux25Term

/-!
# The outer curve as a marked local set with its mean

For a legal flow line of a Gaussian free field from `0` with infinite lifetime, the completed curve is the chord
`chordOf` of a proper curve, measurable from the coordinates of the version of `ExtYuLeft`, and the mean of the field
given the curve is that of the pocket decomposition (`exists_arm`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open QuantumZipper (H Hbar chiC zeroGFFTestCov)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField

/-- The completed trace of a proper curve is its chord. -/
theorem ct_eq_chordOf {γ : ℝ≥0 → ℂ} (hγ : Supp9B.IsProperCurve γ) :
    completedTrace γ ⊤ = N15_1.chordOf hγ := by
  have e : N5_2.ctFun γ ⊤ = N15_1.chordF γ := by
    funext u
    simp only [N5_2.ctFun, N15_1.chordF, min_eq_right le_top, ENNReal.toNNReal_coe, ↓reduceIte]
  rw [N5_2.completedTrace_eq, e]
  show Curve.ofRaw _ = Curve.ofRaw _
  congr 1
  ext1 u
  exact N1_2.ofFun_spec (N15_1.chordF_continuousOn hγ) u

/-- The stage carrying a path. -/
def pathStage (γ : ℝ≥0 → ℂ) : Stage := { W := 0, V := 0, life := ⊤, η := γ }

theorem pathStage_good {γ : ℝ≥0 → ℂ} (hc : Continuous γ) (h : Tendsto (fun t => ‖γ t‖) atTop atTop) :
    pathStage γ ∈ PathMeasurable.good := by
  refine ⟨hc, fun m => ?_⟩
  let _ := CurveBorel.sphMetric
  have h1 : Tendsto (fun t => pt (γ t)) atTop (𝓝 pole) := StrongMarkov.pole_of_norm h
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 h1 (1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨⌈(N0 : ℝ)⌉₊, fun q hq => ?_⟩
  have hq0 : (0 : ℝ) ≤ q := le_trans (Nat.cast_nonneg _) hq
  have h2 := hN0 (q : ℝ).toNNReal (by
    rw [ge_iff_le, Real.le_toNNReal_iff_coe_le hq0]; exact (Nat.le_ceil _).trans hq)
  have e : PathMeasurable.endPt (pathStage γ) = pole := by simp [PathMeasurable.endPt, pathStage]
  rw [e]; exact h2.le

/-- The completed curve of a path read from its coordinates. -/
def codeCurve (γ : ℝ≥0 → ℂ) : Curve := Curve.ofRaw (PathMeasurable.raw (pathStage γ))

theorem codeCurve_eq {γ : ℝ≥0 → ℂ} (hc : Continuous γ) (h : Tendsto (fun t => ‖γ t‖) atTop atTop) :
    codeCurve γ = completedTrace γ ⊤ := by
  rw [codeCurve, ← PathMeasurable.path_eq_raw (pathStage_good hc h)]
  exact N5_2.path_eq_completedTrace rfl

theorem measurable_codeCurve {Ω : Type} {m : MeasurableSpace Ω} {η : Ω → ℝ≥0 → ℂ} (hc : ∀ ω, Continuous (η ω))
    (hm : ∀ t, Measurable[m] fun ω => η ω t) : Measurable[m] fun ω => codeCurve (η ω) := by
  refine PathMeasurable.measurable_path'.comp ?_
  have h1 : Measurable[m] fun ω => ((pathStage (η ω)).toDrive, (pathStage (η ω)).η,
      decide (Continuous (pathStage (η ω)).η)) := by
    have e : (fun ω => ((pathStage (η ω)).toDrive, (pathStage (η ω)).η, decide (Continuous (pathStage (η ω)).η))) =
        fun ω => ((pathStage 0).toDrive, η ω, true) := by
      funext ω
      exact Prod.ext rfl (Prod.ext rfl (decide_eq_true (hc ω)))
    rw [e]
    exact measurable_const.prodMk ((Measurable.of_eval hm).prodMk measurable_const)
  exact measurable_comap_iff.2 h1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem finiteTrace_ct {γ : ℝ≥0 → ℂ} (hγ : Supp9B.IsProperCurve γ) : (completedTrace γ ⊤).finiteTrace = range γ := by
  rw [ct_eq_chordOf hγ, N15_1.chordOf_finiteTrace]

theorem continuous_mul_testOn {u : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u H) (φ : TestOn upperHalfPlaneOpens) :
    Continuous fun z => u z * φ z := by
  have h1 : ContinuousOn (fun z => u z * φ z) H :=
    ContinuousOn.mul (fun z hz => (hu z hz).1.continuousAt.continuousWithinAt) φ.continuous.continuousOn
  exact h1.continuous_of_tsupport_subset QuantumZipper.isOpen_H
    ((closure_mono (Function.support_mul_subset_right _ _)).trans (TestFunction.tsupport_subset φ))

/-- **The outer curve is a determined marked local set, and the mean given it is the pocket mean.** -/
theorem exists_arm {κ θ : ℝ} {b : Steps} {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid) (hleg : (b.word κ 0 θ).legal)
    (hh : IsGFFWithBoundaryData P h b.value b.changes) (hη : IsFlowLine κ b.value b.changes 0 θ P h η ζ)
    {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension b.value b.changes u₀) :
    ∃ (η' : Ω → ℝ≥0 → ℂ) (M : Curve → ℂ → ℝ), (∀ ω, Continuous (η' ω)) ∧ (∀ t, Measurable fun ω => η' ω t) ∧
      (∀ᵐ ω ∂P, ζ ω = ⊤ ∧ η' ω = η ω ∧ Supp9B.IsProperCurve (η ω) ∧ η ω 0 = 0 ∧
        codeCurve (η' ω) = completedTrace (η ω) (ζ ω)) ∧
      MarkedSet (coordSigma η') P (centredField h u₀) (traceH η') ∧
      IsMeanGiven P (centredField h u₀) (traceH η') u₀ (fun ω z => M (codeCurve (η' ω)) z - θ * chiC κ) ∧
      (∀ᵐ c ∂chordal κ (b.word κ 0 θ), ∀ p : Pocket, p.ofChord c → N4_5J.PointMean κ (b.word κ 0 θ) p (M c)) ∧
      HasLawOn P (fun ω => codeCurve (η' ω)) (chordal κ (b.word κ 0 θ)) := by
  obtain ⟨η', hη', htr, hae⟩ := exists_curve_version hκ hκ4 hb hleg hh hη hu₀
  have hX0 := Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  have hMS := markedSet_of_curve hX0.measurable hη' htr
  obtain ⟨hc, h0, him, hm, -, -, htend⟩ := hη'
  set w := b.word κ 0 θ with hw
  have hord : ordinary κ := ⟨hκ, hκ4.le⟩
  -- the completed curve and its law
  have hinj := Theorem15.ae_injOn_of_isFlowLine Theorem15.aux25Statement hκ hκ4 hη
  have hgood : ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ η' ω = η ω ∧ Supp9B.IsProperCurve (η ω) ∧ η ω 0 = 0 ∧
      codeCurve (η' ω) = completedTrace (η ω) (ζ ω) := by
    filter_upwards [hae, hinj, htend] with ω h1 h2 h3
    have e : η' ω = η ω := funext h1.2
    have h4 : Tendsto (fun t => ‖η' ω t‖) atTop atTop := tendsto_norm_atTop_iff_cobounded.2 h3
    refine ⟨h1.1, e, ?_, by rw [← e]; exact h0 ω, by rw [codeCurve_eq (hc ω) h4, e, h1.1]⟩
    rw [← e]
    refine ⟨hc ω, fun s t hst => ?_, him ω, h4⟩
    rw [e] at hst
    exact h2 (by simp [h1.1]) (by simp [h1.1]) hst
  set L : Ω → Curve := fun ω => codeCurve (η' ω) with hL
  have hLm : Measurable[coordSigma η'] L := measurable_codeCurve hc (measurable_coordSigma hc)
  have hLm' : Measurable L := hLm.mono (coordSigma_le hm) le_rfl
  have hAE : (fun ω => completedTrace (η ω) (ζ ω)) =ᵐ[P] L := hgood.mono fun ω hω => hω.2.2.2.2.symm
  obtain ⟨h', hh', hpath⟩ := N5_2.pathOf_boundary' hκ hleg
    (A := fun ω => completedTrace (η ω) (ζ ω)) ⟨hLm'.aemeasurable.congr hAE.symm, η, ζ, hη, Eventually.of_forall fun _ => rfl⟩
  have hpair : HasLawOn P (fun ω => (L ω, h' ω)) (paired κ w) := by
    have e : (fun ω => ((completedTrace (η ω) (ζ ω)).map (translate (-((0 : ℝ) : ℂ))), h' ω)) =ᵐ[P]
        fun ω => (L ω, h' ω) := by
      filter_upwards [hAE] with ω hω
      rw [N7_1L.map_translate_zero]
      exact Prod.ext hω rfl
    exact ⟨hpath.1.congr e, by rw [← Measure.map_congr e]; exact hpath.2⟩
  have hh'm : AEMeasurable h' P := measurable_snd.comp_aemeasurable hpair.1
  have hprob : IsProbabilityMeasure (paired κ w) := by
    rw [← hpair.2]; exact (Measure.isProbabilityMeasure_map_iff hpair.1).2 inferInstance
  have hLlaw : HasLawOn P L (chordal κ w) := by
    refine ⟨hLm'.aemeasurable, ?_⟩
    rw [← N15_6.paired_fst hκ hleg.1, ← hpair.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair.1]
    rfl
  obtain ⟨M, hMm, hM⟩ := N5_3Fin.single_char hord hleg
  have hMω : ∀ᵐ ω ∂P, _ := ae_of_ae_map hLm'.aemeasurable (by rw [hLlaw.2]; exact hM)
  have hTr : ∀ᵐ ω ∂P, traceH η' ω = (L ω).finiteTrace ∩ H := by
    filter_upwards [hgood] with ω ⟨h1, h2, h3, h4, h5⟩
    show range (η' ω) ∩ H = (codeCurve (η' ω)).finiteTrace ∩ H
    rw [h5, h1, finiteTrace_ct h3, h2]
  refine ⟨η', M, hc, hm, hgood, hMS, ?_, hM.mono fun c hc => hc.2.1, hLlaw⟩
  refine isMeanGiven_of_char (N := fun c z => M c z - θ * chiC κ) hLm hX0 hMS hu₀.1 (fun φ => ?_) ?_
    (T := fun z r => {c : Curve | Disjoint c.finiteTrace (closedBall z r)})
    (fun z r => N4_1.measurableSet_disjoint_finiteTrace isClosed_closedBall) ?_ fun φ => ?_
  · have h1 : StronglyMeasurable fun x : Curve × ℂ => (M x.1 x.2 - θ * chiC κ - u₀ x.2) * φ x.2 := by
      have h2 : Measurable fun x : Curve × ℂ => M x.1 x.2 := hMm.comp measurable_swap
      have h3 : (fun x : Curve × ℂ => (M x.1 x.2 - θ * chiC κ - u₀ x.2) * φ x.2) = fun x =>
          (M x.1 x.2 - θ * chiC κ) * φ x.2 - u₀ x.2 * φ x.2 := by funext x; ring
      rw [h3]
      exact (((h2.sub_const _).mul (φ.continuous.measurable.comp measurable_snd)).sub
        ((continuous_mul_testOn hu₀.1 φ).measurable.comp measurable_snd)).stronglyMeasurable
    exact h1.integral_prod_right.measurable
  · have hcomp : ∀ᵐ ω ∂P, ∀ A, IsComp (H \ (L ω).finiteTrace) A → ∃ p : Pocket, p.ofChord (L ω) ∧ A = points p.dom :=
      ae_of_ae_map hLm'.aemeasurable (by rw [hLlaw.2]; exact (n4_5 κ w hord (N5_2.ready_of_legal hleg)).2.2 hleg)
    filter_upwards [hMω, hTr, hcomp] with ω h1 h2 h3 z hz
    have hz' : z ∈ H \ (L ω).finiteTrace := ⟨hz.1, fun h4 => hz.2 (by rw [h2]; exact ⟨h4, hz.1⟩)⟩
    obtain ⟨p, hp, hpA⟩ := h3 _ ⟨z, hz', rfl⟩
    have hzp : z ∈ points p.dom := by rw [← hpA]; exact mem_connectedComponentIn hz'
    exact (harmonic_pointMean hp (h1.2.1 p hp) z hzp).sub (InnerProductSpace.harmonicAt_const _)
  · filter_upwards [hTr] with ω h1 z r hz
    show Disjoint (L ω).finiteTrace (closedBall z r) ↔ closedBall z r ⊆ H \ traceH η' ω
    rw [h1]
    constructor
    · exact fun h2 y hy => ⟨hz hy, fun h3 => disjoint_left.1 h2 h3.1 hy⟩
    · exact fun h2 => disjoint_left.2 fun y hy hy' => (h2 hy').2 ⟨hy, (h2 hy').1⟩
  · have hf : StronglyMeasurable fun u : HField => Complex.exp (Complex.I * (u φ : ℂ)) :=
      (N4_5K.measurable_cexp φ).stronglyMeasurable
    have hfm : Measurable fun u : HField => u φ := LQGMetric.measurable_distOn_apply φ
    have hfi : Integrable (fun ω => Complex.exp (Complex.I * (h' ω φ : ℂ))) P :=
      Integrable.of_bound (hf.measurable.comp_aemeasurable hh'm).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => (Complex.norm_exp_I_mul_ofReal _).le)
    have hce := condExp_ae_eq_integral_condDistrib (μ := P) hLm' hh'm hf hfi
    have hker : condDistrib h' L P = (paired κ w).condKernel := by
      rw [condDistrib]; congr 1; exact hpair.2
    rw [hker] at hce
    set a : ℝ := θ * chiC κ * (∫ z, φ z) + ∫ z, u₀ z * φ z with ha
    have hsplit : (fun ω' => Complex.exp (Complex.I * (centredField h u₀ ω' φ : ℂ))) =
        Complex.exp (Complex.I * ((-a : ℝ) : ℂ)) • fun ω' => Complex.exp (Complex.I * (h' ω' φ : ℂ)) := by
      funext ω'
      simp only [Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
      have e1 : h' ω' φ = h ω' φ + θ * chiC κ * ∫ z, φ z := hh' ω' φ φ fun z => by simp
      rw [centredField_apply h hu₀.1, e1, ha]
      congr 1; push_cast; ring
    rw [hsplit]
    filter_upwards [hce, condExp_smul (μ := P) (Complex.exp (Complex.I * ((-a : ℝ) : ℂ)))
      (fun ω' => Complex.exp (Complex.I * (h' ω' φ : ℂ))) (MeasurableSpace.comap L inferInstance), hMω, hTr,
      hMS.reg |> fun h => Eventually.of_forall h] with ω h1 h2 h3 h4 h5 z₀ hz₀ hφ
    have hoff : H \ traceH η' ω = (N4_5K.offTr (L ω) : Set ℂ) := by
      rw [h4, N4_5K.coe_offTr]
      ext y
      exact ⟨fun hy => ⟨hy.1, fun h6 => hy.2 ⟨h6, hy.1⟩⟩, fun hy => ⟨hy.1, fun h6 => hy.2 h6.1⟩⟩
    have hφ' : tsupport φ ⊆ N4_5K.offTr (L ω) := by
      rw [← hoff]; exact hφ.trans (connectedComponentIn_subset _ _)
    rw [h2, Pi.smul_apply, h1, h3.2.2.2 φ hφ', N4_5K.gCF]
    have hCo : IsOpen (connectedComponentIn (H \ traceH η' ω) z₀) := h5.2.connectedComponentIn
    have hCc : ∀ z ∈ connectedComponentIn (H \ traceH η' ω) z₀,
        connectedComponentIn (H \ traceH η' ω) z ⊆ connectedComponentIn (H \ traceH η' ω) z₀ := fun z hz => by
      rw [connectedComponentIn_eq hz]
    have hcov : zeroGFFTestCov (N4_5K.offTr (L ω) : Set ℂ) φ φ =
        zeroGFFTestCov (connectedComponentIn (H \ traceH η' ω) z₀) φ φ := by
      rw [← hoff]
      exact zeroGFFTestCov_eq_of_isClopen h5.2 sdiff_subset hCo (connectedComponentIn_subset _ _)
        (isOpen_diff_of_forall_connectedComponentIn_subset h5.2 hCc) φ hφ
    rw [hcov]
    have hint : ∫ z, (M (L ω) z - θ * chiC κ - u₀ z) * φ z = (∫ z, M (L ω) z * φ z) - a := by
      have i1 : Integrable fun z => M (L ω) z * φ z := by
        have h6 := h3.1.integrableOn_compact_subset hφ' φ.hasCompactSupport
        refine (h6.mul_continuousOn φ.continuous.continuousOn φ.hasCompactSupport).integrable_of_forall_notMem_eq_zero
          fun z hz => ?_
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      have i2 : Integrable fun z => θ * chiC κ * φ z := (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
      have i3 : Integrable fun z => u₀ z * φ z := (continuous_mul_testOn hu₀.1 φ).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.mul_left)
      rw [ha, ← integral_const_mul, ← integral_add i2 i3]
      refine Eq.trans ?_ (integral_sub i1 (i2.add i3))
      congr 1; funext z; ring
    rw [hint, smul_eq_mul, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring

end IGBlueprint.Lib.ExtYu
