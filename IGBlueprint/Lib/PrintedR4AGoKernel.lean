import IGBlueprint.Lib.PrintedR4AGoAsm
import IGBlueprint.Lib.PrintedR4AGoCut
import IGBlueprint.Lib.PrintedR4AWindow
import IGBlueprint.Lib.PrintedR4AExist

/-!
# The tilted ordinary coupling has the kernel of the singular field

The field is moved by the mirror term less the cutoff.  At a stopping time, on the event that the
hull lies in the window, its conditional characteristic function under the tilted law is that of the
singular line.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology Complex
open scoped NNReal ENNReal ContDiff ComplexConjugate
open QuantumZipper InteractingSLE IGBlueprint.PrintedIV LQGMetric
open InteractingSLE.Ito InteractingSLE.Coupling

namespace IGBlueprint.PrintedIV.R4A

variable {α β : ℝ} {z : ℂ} {l : List (ℚ × ℚ)} {m : ℕ} {K : ℂ → ℝ} {v : ℝ → ℝ} {t : ℝ}

/-- The two tests of the hypotheses of the tilt, on the event that the hull lies in the window. -/
theorem flow_hyps_of_window (hK : CutWindow α β z (polyV z l) l.length K (winC z l m))
    (hv : Continuous v) (hull : fwdHull v t ⊆ winC z l m) :
    (∃ M R, FlowTest v t (testOf K) M R) ∧ Disjoint (tsupport (testOf K)) (fwdHull v t) := by
  refine ⟨?_, ?_⟩
  · exact exists_flowTest_testOf α β hK.pos hK.disj
      (fun y hy hn => hull (by_contra fun h => hn ⟨hy, h⟩)) hK.smooth hK.supp hK.eq
  · exact hK.disjoint_tsupport_testOf hull fun y hy => hy.1

/-- The mean of the tilted coupling, moved by the mirror term less the cutoff, is the singular
mean. -/
theorem integral_singularMean_eq (κ : ℝ) (hK : CutWindow α β z (polyV z l) l.length K (winC z l m))
    (hv : Continuous v) (hv0 : v 0 = 0) (ht : 0 ≤ t) {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u QuantumZipper.H)
    (hull : fwdHull v t ⊆ winC z l m) (hz : z ∈ QuantumZipper.H \ fwdHull v t)
    (φ : TestOn upperHalfPlaneOpens) (hdis : Disjoint (tsupport φ) (fwdHull v t)) :
    ∫ y, singularMean κ α β v t u z y * φ y
      = (∫ y, couplingMean κ v t u y * φ y) + flowPair v t φ (testOf K)
        + ∫ y, (mirrorPart α β z y - K y) * φ y := by
  have hHm : MeasurableSet QuantumZipper.H :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hφ0 : ∀ y ∉ QuantumZipper.H, φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (φ.tsupport_subset h)
  have hpt : ∀ y, φ y ≠ 0 → y ∈ QuantumZipper.H \ fwdHull v t := fun y hy =>
    ⟨by_contra fun h => hy (hφ0 y h),
      disjoint_left.1 hdis (subset_tsupport _ hy)⟩
  have hflow : ∀ y, φ y ≠ 0 → flowPot v t (testOf K) y = K y + flowShift α β v t z y := by
    intro y hy
    have h := flowPot_testOf (p := polyV z l) (n := l.length) (C := winC z l m) α β hv hv0 ht
      hK.pos hK.disj (fun y hy hn => hull (by_contra fun h => hn ⟨hy, h⟩)) hK.smooth hK.supp
      hK.odd hK.eq (hpt y hy)
    rwa [hK.start] at h
  have i1 := integrable_couplingMean_mul_cont (κ := κ) hv ht hu φ hdis
  have hφc : Integrable fun y => φ y :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  -- the mirror term less the cutoff is continuous on the support
  have i2 : Integrable fun y => (mirrorPart α β z y - K y) * φ y := by
    have hsub : tsupport (φ : ℂ → ℝ) ⊆ QuantumZipper.H := φ.tsupport_subset
    have hc : ContinuousOn (fun y => (mirrorPart α β z y - K y) * φ y)
        (tsupport (φ : ℂ → ℝ)) := by
      refine ((ContinuousOn.sub ?_ hK.smooth.continuous.continuousOn)).mul
        φ.contDiff.continuous.continuousOn
      exact (continuousOn_mirrorPart α β hz.1).mono hsub
    refine (integrableOn_iff_integrable_of_support_subset ?_).1
      (hc.integrableOn_compact φ.hasCompactSupport)
    intro y hy
    refine subset_tsupport _ fun h0 => hy ?_
    simp only [h0, mul_zero]
  have i3 : Integrable fun y => flowShift α β v t z y * φ y := by
    have hsub : tsupport (φ : ℂ → ℝ) ⊆ QuantumZipper.H \ fwdHull v t := fun y hy =>
      ⟨φ.tsupport_subset hy, disjoint_left.1 hdis hy⟩
    have hc : ContinuousOn (fun y => flowShift α β v t z y * φ y) (tsupport (φ : ℂ → ℝ)) := by
      refine ContinuousOn.mul (fun y hy => ?_) φ.contDiff.continuous.continuousOn
      exact ((harmonicOnNhd_flowShift (α := α) (β := β) hv hv0 ht hz) y
        (hsub hy)).1.continuousAt.continuousWithinAt
    refine (integrableOn_iff_integrable_of_support_subset ?_).1
      (hc.integrableOn_compact φ.hasCompactSupport)
    intro y hy
    refine subset_tsupport _ fun h0 => hy ?_
    simp only [h0, mul_zero]
  have hKφ : Integrable fun y => K y * φ y :=
    (hK.smooth.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have hP : flowPair v t φ (testOf K) = (∫ y, K y * φ y) + ∫ y, flowShift α β v t z y * φ y := by
    rw [← integral_add hKφ i3, flowPair]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hφ0 y hy, zero_mul])]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show φ y * flowPot v t (testOf K) y = K y * φ y + flowShift α β v t z y * φ y
    rcases eq_or_ne (φ y) 0 with h0 | h0
    · simp [h0]
    · rw [hflow y h0]; ring
  have hL : ∫ y, singularMean κ α β v t u z y * φ y
      = (∫ y, couplingMean κ v t u y * φ y)
        + ((∫ y, (mirrorPart α β z y - K y) * φ y)
          + ((∫ y, K y * φ y) + ∫ y, flowShift α β v t z y * φ y)) := by
    rw [← integral_add hKφ i3, ← integral_add (f := fun y => (mirrorPart α β z y - K y) * φ y) i2
      (hKφ.add i3 : Integrable fun y => K y * φ y + flowShift α β v t z y * φ y),
      ← integral_add (f := fun y => couplingMean κ v t u y * φ y) i1
      (i2.add (hKφ.add i3) : Integrable fun y => (mirrorPart α β z y - K y) * φ y
        + (K y * φ y + flowShift α β v t z y * φ y))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show singularMean κ α β v t u z y * φ y = _
    rw [singularMean_eq_flowShift]
    ring
  rw [hL, hP]
  ring

/-- **The singular kernel under the tilted law.** -/
theorem condExp_tilted_singular {Ω : Type*} {G m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ m0) {κ : ℝ} {h : Ω → DistOn upperHalfPlaneOpens}
    {u0 : ℂ → ℝ} {C : ℝ} (hu0 : ContinuousOn u0 QuantumZipper.H)
    (hu0b : ∀ y ∈ QuantumZipper.H, |u0 y| ≤ C)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    (hK : CutWindow α β z (polyV z l) l.length K (winC z l m))
    {Y : Ω → ℝ} {ns : ℕ → ℕ} (hYm : Measurable Y) (hns : StrictMono ns)
    (hψ : ContDiff ℝ ∞ (testOf K)) (hψc : HasCompactSupport (testOf K))
    (hYl : ∀ᵐ o ∂P, Tendsto (fun k => h o (cutTest (ns k) (testOf K) hψ hψc)
      - ∫ y, u0 y * cutUp (ns k) (testOf K) y) atTop (𝓝 (Y o)))
    {w0 : ℝ≥0}
    (hw0 : Tendsto (fun k => (loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0)
      (cutTest (ns k) (testOf K) hψ hψc))) atTop (𝓝 (w0 : ℝ)))
    {v : Ω → ℝ → ℝ} {r : Ω → ℝ} {u : Ω → ℂ → ℝ} {E : Set Ω} (hE : MeasurableSet[G] E)
    (hv : ∀ o, Continuous (v o)) (hv0 : ∀ o, v o 0 = 0) (hr : ∀ o, 0 ≤ r o)
    (hu : ∀ o, InnerProductSpace.HarmonicOnNhd (u o) QuantumZipper.H)
    (φ : TestOn upperHalfPlaneOpens) (hdis : ∀ o ∈ E, Disjoint (tsupport φ) (fwdHull (v o) (r o)))
    (hull : ∀ o ∈ E, fwdHull (v o) (r o) ⊆ winC z l m)
    (hz : ∀ o ∈ E, z ∈ QuantumZipper.H \ fwdHull (v o) (r o))
    (hc : ∀ χ : TestOn upperHalfPlaneOpens, ∀ᵐ o ∂P, o ∈ E →
      Disjoint (tsupport χ) (fwdHull (v o) (r o)) →
      (P[fun o' => cexp (I * (h o' χ : ℂ)) | G]) o
        = cexp (I * ((∫ y, couplingMean κ (v o) (r o) (u o) y * χ y : ℝ) : ℂ)
          - (((1 / 2 : ℝ) * loewnerGreenEnergy (v o) (r o) χ : ℝ) : ℂ))) :
    ∀ᵐ o ∂(P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - w0 / 2))), o ∈ E →
      ((P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - w0 / 2)))[fun o' =>
          cexp (I * ((h o' φ + ∫ y, (mirrorPart α β z y - K y) * φ y : ℝ) : ℂ)) | G]) o
        = cexp (I * ((∫ y, singularMean κ α β (v o) (r o) (u o) z y * φ y : ℝ) : ℂ)
            - (loewnerGreenEnergy (v o) (r o) φ : ℂ) / 2) := by
  set Q := P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - w0 / 2)) with hQ
  set b : ℝ := ∫ y, (mirrorPart α β z y - K y) * φ y with hb
  have h1 := condExp_tilted_coupling (κ := κ) hG hu0 hu0b hX hψ hψc hYm hns hYl hw0 hE hv hv0 hr
    hu φ hdis (fun o ho => (flow_hyps_of_window hK (hv o) (hull o ho)).1)
    (fun o ho => (flow_hyps_of_window hK (hv o) (hull o ho)).2) hc
  have hm : Measurable fun o => h o φ := by
    have := (hX.measurable φ).add_const (∫ y, u0 y * φ y)
    simpa using this
  have e : (fun o' => cexp (I * ((h o' φ + b : ℝ) : ℂ)))
      = cexp (I * b) • fun o' => cexp (I * (h o' φ : ℂ)) := by
    funext o
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  filter_upwards [h1, condExp_smul (μ := Q) (cexp (I * b))
    (fun o' => cexp (I * (h o' φ : ℂ))) G] with o h2 h3 ho
  rw [h3, Pi.smul_apply, h2 ho, smul_eq_mul, ← Complex.exp_add,
    integral_singularMean_eq κ hK (hv o) (hv0 o) (hr o) (hu o) (hull o ho) (hz o ho) φ
      (hdis o ho)]
  congr 1
  push_cast
  ring

end IGBlueprint.PrintedIV.R4A
