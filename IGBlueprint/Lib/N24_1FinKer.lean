import IGBlueprint.Lib.N24_1FinMem
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_1DiskSewResidual
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N35_2FinCls
import IGBlueprint.Lib.N21_1Final

/-!
# Node 24.1: the disk kernels survive

`surv_of_kernels`: at a legal word the kernel of node 21.1 has the data `Surv` used by the converse.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H dirichletEnergyOn zeroSpace)
open QuantumZipper.K3 (gradFeat)
open QuantumZipper.Thm11Asm (covVec)
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.LocalSets (lapTest covVec_lapTest)
open InteractingSLE.Coupling
open IGBlueprint.Lib.N21_1Pair (diskWin_admissible)

/-! ### The Green form of the residual -/

theorem cov_quad {A : Window} (hA : A ≤ dWin) {u : DiskTest} (hu : tsupport u ⊆ A) (φ : DiskTest) :
    greenCov (points A) (φ + dirTest u : DiskTest) (φ + dirTest u : DiskTest) =
      greenCov (points A) φ φ + 2 * (∫ z, u z * φ z) + ∫ z, u z * dirTest u z := by
  have hd : ∀ φ : DiskTest, greenCov (points A) (dirTest u) φ = ∫ z, u z * φ z := fun φ => by
    rw [show (dirTest u : ℂ → ℝ) = negLap u from funext (N21_1Pair.disk_dirTest_spec u).1]
    exact N26_1Fin.greenCov_lap diskWin_admissible hA ⟨u.contDiff, u.hasCompactSupport, hu⟩ φ
  have h := N26_1Fin.greenCov_quad diskWin_admissible hA 1 (dirTest u) φ
  rw [one_smul, add_comm (dirTest u) φ, hd, hd] at h
  rw [h]; ring

theorem isOpen_diff_comp {V : Set ℂ} (hV : IsOpen V) (x : ℂ) :
    IsOpen (V \ connectedComponentIn V x) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hzV, hzC⟩
  refine mem_of_superset ((hV.connectedComponentIn (x := z)).mem_nhds (mem_connectedComponentIn hzV))
    fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hyC => hzC ?_⟩
  rw [connectedComponentIn_eq hyC, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hzV

/-- A distribution harmonic on `A` does not see the Dirichlet directions of `A`. -/
theorem harmonic_dir {M : DiskField} {A : Set ℂ} (hA : IsOpen A) (hM : HarmonicDist M A)
    {u : DiskTest} (hu : tsupport u ⊆ A) : M (dirTest u) = 0 := by
  obtain ⟨f, hf, hr⟩ := hM
  have hu' : (u : ℂ → ℝ) ∈ zeroSpace A := ⟨u.contDiff, u.hasCompactSupport, hu⟩
  have h := LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic hA hf (LQGMetric.MarkovZB.zsTest hu') hu
  rw [hr _ ((N21_1Pair.disk_dirTest_spec u).2.trans hu)]
  simp_rw [(N21_1Pair.disk_dirTest_spec u).1, N2_2Integrand.negLap_eq (u.contDiff.of_le (by simp))]
  exact h

variable {o : Opening}

theorem energy_int (hz : 0 < o.z.im) {V : Window} (hV : (V : Set ℂ) ⊆ H) (f : zsSub (V : Set ℂ))
    (hf : f.1 ∈ zeroSpace H) :
    ∫ z, upD hz hf z * dirTest (upD hz hf) z = dirichletEnergyOn H f.1 := by
  rw [dirTest_upD hz hV f hf, integral_upD, ← inner_grad_cov hV f (lapTest V f),
    ← norm_grad hV f, show covVec (V : Set ℂ) (lapTest V f) = gradFeat (V : Set ℂ) f.1 from
      covVec_lapTest (show V ≤ upperHalfPlaneOpens from hV) V.isOpen hV subset_rfl f,
    real_inner_self_eq_norm_sq]

/-- Characters of the chart field and of the disk field. -/
theorem exp_F0 (g : Geo o) (q C : ℝ) (h : DiskField) (ψ : HTest) :
    Complex.exp (Complex.I * (F0 g q C h ψ : ℂ)) = cis (h (pushD g.z_pos ψ)) *
      Complex.exp (Complex.I * ((-regular dWin (o.a.harmonic q C) (pushD g.z_pos ψ) : ℝ) : ℂ)) := by
  rw [← cis_shift]
  congr 3

theorem measurable_cisf (φ : DiskTest) : Measurable fun x : DiskPair => cis (x.2 φ) := by
  unfold cis
  exact Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp
    ((N25_2.measurable_eval φ).comp measurable_snd)).mul_const _)

theorem integrable_cisf {J : Measure DiskPair} [IsProbabilityMeasure J] (φ : DiskTest) :
    Integrable (fun x : DiskPair => cis (x.2 φ)) J :=
  Integrable.of_bound (measurable_cisf φ).aestronglyMeasurable 1 (ae_of_all _ fun x => by
    unfold cis; rw [Complex.norm_exp_ofReal_mul_I])

/-- **The projection identity from the Green conditional law.** -/
theorem projIndep_of_green (g : Geo o) {J : Measure DiskPair} [IsProbabilityMeasure J] {q C : ℝ}
    (τ : Radial → ℝ≥0) {M : DiskPair → DiskField} {A : DiskPair → Set ℂ}
    (hG : GreenGiven J (readSigma J fun x : DiskPair => x.1.record o.a (τ x.1)) Prod.snd M A)
    (hA : ∀ᵐ x ∂J, IsOpen (A x) ∧ A x ⊆ D ∧ HarmonicDist (M x) (A x))
    {V : Window} (hV : (V : Set ℂ) ⊆ H) {E : Set DiskPair}
    (hE : MeasurableSet[readSigma J fun x : DiskPair => x.1.record o.a (τ x.1)] E)
    (hES : ∀ᵐ x ∂J, x ∈ E → o.f '' (V : Set ℂ) ⊆ A x) :
    IsProjIndepMeasure V ((J.restrict E).map fun x => F0 g q C x.2) := by
  intro f Ξ
  have hz := g.z_pos
  have hf : f.1 ∈ zeroSpace H := ⟨f.2.1, f.2.2.1, f.2.2.2.trans hV⟩
  have hle := N42_1Fin.readSigma_le (P := J) fun x : DiskPair => x.1.record o.a (τ x.1)
  have hFm : Measurable fun x : DiskPair => F0 g q C x.2 :=
    ((SupercriticalConformalCovariance.ZBConformal.measurable_distPullback (fbij hz)).comp
      (N25_2.measurable_sub_fld _)).comp measurable_snd
  have hev : ∀ φ : HTest, Measurable fun T : HField => Complex.exp (Complex.I * (T φ : ℂ)) :=
    fun φ => measurable_expI (N25_2.measurable_eval φ)
  rw [integral_map hFm.aemeasurable (hev _).aestronglyMeasurable,
    integral_map hFm.aemeasurable (hev _).aestronglyMeasurable]
  unfold projFactor
  rw [norm_grad hV f, inner_grad_cov hV f Ξ]
  set u := upD hz hf with hu
  set φ := pushD hz Ξ with hφ
  have e0 : pushD hz (lapTest V f + Ξ) = φ + dirTest u := by
    rw [map_add, ← dirTest_upD hz hV f hf, add_comm]
  have hreg : regular dWin (o.a.harmonic q C) (φ + dirTest u) =
      regular dWin (o.a.harmonic q C) φ := by
    have h1 := (N21_1.harmonic_harmonic o.a q C).continuousOn.locallyIntegrableOn
      (μ := volume) RadGen.isOpen_D.measurableSet
    rw [map_add, N25_2.regular_apply (φ := dirTest u) (by rw [N21_1Pair.points_diskWin]; exact h1)]
    have := N21_1Sealed.against_dirTest_zero (N21_1.harmonic_harmonic o.a q C) u
    unfold against at this
    rw [this, add_zero]
  simp only [exp_F0, e0, hreg]
  rw [integral_mul_const, integral_mul_const, ← mul_assoc]
  congr 1
  rw [← setIntegral_condExp hle (integrable_cisf _) hE, ← setIntegral_condExp hle (integrable_cisf _) hE,
    ← integral_const_mul]
  refine setIntegral_congr_ae (hle _ hE) ?_
  filter_upwards [hG.2.2 (φ + dirTest u), hG.2.2 φ, hA, hES] with x h1 h2 h3 h4 hx
  have hsub : tsupport (u : ℂ → ℝ) ⊆ A x :=
    (tsupport_upD hz hf).trans ((image_mono f.2.2.2).trans (h4 hx))
  have hAD : (⟨A x, h3.1⟩ : Window) ≤ dWin := fun z hz' => by
    show z ∈ points dWin
    rw [N21_1Pair.points_diskWin]; exact h3.2.1 hz'
  have h5 := cov_quad hAD hsub φ
  change greenCov (A x) _ _ = greenCov (A x) _ _ + _ + _ at h5
  rw [energy_int hz hV f hf, integral_upD] at h5
  rw [h1, h2, h5, map_add, harmonic_dir h3.1 h3.2.2 hsub, add_zero]
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **The kernels of node 21.1 survive at every legal word.** -/
theorem surv_of_kernels {q b C : ℝ} (hq : 0 < q) (g : Geo o) (ha : o.a.legal)
    {L : CircleWord → Measure DiskPair} (hL : DiskKernels q b C L) : Surv g q b C (L o.a) := by
  have hP : IsProbabilityMeasure (L o.a) := hL.1.2 _ ha.1
  obtain ⟨hcp, -, M, hM, hK⟩ := hL.2 _ ha.1
  obtain ⟨ε, hε, hcls⟩ := N35_2Fin.exists_cls ha
  have hrad : ∀ {p : Radial → Prop}, (∀ᵐ r ∂radial q (b / Real.sqrt q) o.a, p r) →
      ∀ᵐ x ∂L o.a, p x.1 := fun h => by
    rw [← hcp.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hgood := hrad (N35_2Fin.ae_good (μ := b / Real.sqrt q) hq hε hcls)
  have hlife : ∀ᵐ x ∂L o.a, x.1.life = ⊤ := hgood.mono fun x h => h.1.life
  have hseal := hrad hM
  have hres : ∀ τ : Radial → ℝ≥0,
      (L o.a).restrict {x : DiskPair | (τ x.1 : ℝ≥0∞) < x.1.life} = L o.a := fun τ =>
    Measure.restrict_eq_self_of_ae_mem (hlife.mono fun x hx => by
      show _ < x.1.life; rw [hx]; exact ENNReal.coe_lt_top)
  have hgreen : ∀ τ : Radial → ℝ≥0, RecordStop ((L o.a).map Prod.fst) Radial.past τ →
      GreenGiven (L o.a) (readSigma (L o.a) fun x : DiskPair => x.1.record o.a (τ x.1)) Prod.snd
        (fun x => M x.1 (τ x.1)) (fun x => x.1.residual (τ x.1)) := fun τ hτ => by
    rw [hcp.1] at hτ
    have h := (hK τ hτ).1
    rwa [hres τ] at h
  have hsub : ∀ (τ : Radial → ℝ≥0), ∀ᵐ x ∂L o.a, IsOpen (x.1.residual (τ x.1)) ∧
      x.1.residual (τ x.1) ⊆ D ∧ HarmonicDist (M x.1 (τ x.1)) (x.1.residual (τ x.1)) ∧
      x.1.dom (τ x.1) = connectedComponentIn (x.1.residual (τ x.1)) 0 ∧
      Represents (M x.1 (τ x.1)) (x.1.dom (τ x.1)) (x.1.survivorMean o.a q b C (τ x.1)) := fun τ => by
    filter_upwards [hgood, hlife, hseal] with x h1 h2 h3
    have ht : (τ x.1 : ℝ≥0∞) < x.1.life := by rw [h2]; exact ENNReal.coe_lt_top
    have h4 := h3 _ ht
    exact ⟨(N21_1Pair.radial_residual_open h1.1.valid ht).1, sdiff_subset, h4.2.1,
      (h1.1.valid.2 _ ht).2.2.2.2.2, h4.1⟩
  refine ⟨hP, hcp.1, hcp.2, hlife, fun τ hτ V hV E hE hES => ?_, fun τ hτ φ => ?_⟩
  · refine projIndep_of_green g τ (hgreen τ hτ) ((hsub τ).mono fun x h => ⟨h.1, h.2.1, h.2.2.1⟩) hV hE ?_
    filter_upwards [hES, hsub τ] with x h1 h2 hx
    refine (h1 hx).trans ?_
    rw [h2.2.2.2.1]
    exact connectedComponentIn_subset _ _
  · filter_upwards [(hgreen τ hτ).2.2 φ, hsub τ] with x h1 h2 hx
    rw [h1, h2.2.2.2.2 φ hx]
    have h3 : greenCov (x.1.residual (τ x.1)) φ φ = greenCov (x.1.dom (τ x.1)) φ φ := by
      rw [h2.2.2.2.1] at hx ⊢
      exact N21_3.zeroGFFTestCov_eq_of_isClopen_general h2.1.connectedComponentIn
        (connectedComponentIn_subset _ _) (isOpen_diff_comp h2.1 0)
        fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hx h)
    rw [h3]
    rfl

/-- The chosen kernel of node 21.1. -/
theorem diskKernels_diskK {q b C : ℝ} (hq : 0 < q) : DiskKernels q b C (diskK q b C) :=
  Classical.epsilon_spec (p := DiskKernels q b C) (N21_1Final.n21_1 q b C hq).2

end IGBlueprint.Lib.N24_1Fin
