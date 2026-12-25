import IGBlueprint.Lib.PrintedR4AGoWindow
import IGBlueprint.Lib.PrintedR4AGoStop
import IGBlueprint.Lib.PrintedR4AGoOrd
import IGBlueprint.Lib.PrintedR4AOrdDrive
import IGBlueprint.Lib.PrintedR4AThinTrace
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-!
# From the ordinary line to the singular line

The singular coupling and the ordinary coupling with their drives stopped at a sequence of times.
Every statement about the field and the stopped drive which holds almost surely for the ordinary
coupling, with the field corrected by the window function, holds almost surely for the singular one
on the event that the hull lies in the window.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Complex Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate
open QuantumZipper (H fwdHull)
open InteractingSLE InteractingSLE.Coupling InteractingSLE.StoppedPath InteractingSLE.Sec7.RandRestart LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

variable {nL nR : ℕ}

/-- The hull of the drive at a time before the lifetime is that of the path stopped there. -/
theorem fwdHull_eq_drvC_of_stopped {w : ℝ≥0 → ℝ} {f : C(ℝ≥0, DState nL nR)} {r : ℝ≥0}
    {ζ : ℝ≥0∞} (hf : ∀ t ≤ r, (f t).1 = w t) (h0 : w 0 = 0)
    (hc : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) (hr : (r : ℝ≥0∞) < ζ) :
    fwdHull (fun s : ℝ => w s.toNNReal) r = fwdHull (drvC f r) r := by
  obtain ⟨t', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have h1' : r < t' := ENNReal.coe_lt_coe.1 h1
  set g : ℝ → ℝ := fun s => w (min s.toNNReal t') with hg
  have hgc : Continuous g := by
    refine hc.comp_continuous (continuous_real_toNNReal.min continuous_const) fun s => ?_
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) h2
  have e1 : fwdHull (fun s : ℝ => w s.toNNReal) r = fwdHull g r := by
    refine InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt r.coe_nonneg
      (t' := (t' : ℝ)) (by exact_mod_cast h1') fun s hs => ?_
    have : s.toNNReal ≤ t' := by simpa using Real.toNNReal_le_toNNReal hs.2
    simp only [hg, min_eq_left this]
  rw [e1]
  refine QuantumZipper.CharFunRhs.fwdHull_eq_of_eqOn hgc (continuous_drvC f r) r.coe_nonneg fun s hs => ?_
  have h3 : s.toNNReal ≤ r := by simpa using Real.toNNReal_le_toNNReal hs.2
  simp only [hg, drvC, min_eq_left h3, hf _ h3, hf 0 zero_le, min_eq_left (h3.trans h1'.le),
    h0, sub_zero]

/-- **The transfer from the ordinary coupling to the singular coupling.** -/
theorem exists_singular_transfer {κ α β : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {z : ℂ} (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hz : 0 < z.im)
    (hF : IsOrderedForceWord xL xR)
    (hadm : Sec4.HasAdmissiblePartialSums κ ρL ρR xL xR)
    (hseed : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {Br : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → DistOn upperHalfPlaneOpens}
    (hC : IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 X VL VR Br ζ h) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (_ : IsProbabilityMeasure μ)
      (h' : Ω' → DistOn upperHalfPlaneOpens) (W : ℝ≥0 → Ω' → ℝ) (WL : Fin nL → ℝ≥0 → Ω' → ℝ)
      (WR : Fin nR → ℝ≥0 → Ω' → ℝ) (ζ' : Ω' → ℝ≥0∞)
      (Z : ℕ → Ω' → C(ℝ≥0, DState nL nR)) (c : ℕ → Ω' → ℝ≥0)
      (Y : ℕ → Ω → C(ℝ≥0, DState nL nR)) (σ : ℕ → Ω → ℝ≥0),
      Measurable h' ∧
      IsZeroBoundaryGFF upperHalfPlaneOpens
        (fun ω => h' ω - smoothDist upperHalfPlaneOpens (qU₀ κ α β ρL ρR z xL xR)) μ ∧
      DriveAC P X VL VR ζ μ W WL WR ζ' Z c Y σ ∧
      (∀ᵐ ω ∂μ, SingularPath xL xR ρL ρR z (fun t => W t ω) (fun i t => WL i t ω)
          (fun i t => WR i t ω) (ζ' ω) ∧
        traceFn (fun t => W t ω) 0 = 0 ∧
        ContinuousOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' ω →
          IsFilling (fwdHull (fun s : ℝ => W s.toNNReal ω) t)
            (traceFn (fun t => W t ω) '' Icc 0 t)) ∧
      ∀ (n : ℕ) (l : List (ℚ × ℚ)) (m : ℕ) (K : ℂ → ℝ),
        CutWindow α β z (polyV z l) l.length K (winC z l m) →
        ∀ A : Set (DistOn upperHalfPlaneOpens × (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))),
          MeasurableSet A →
          (∀ᵐ o ∂P, stHull n (Y n o, fun k => σ (min k n) o) ⊆ winC z l m →
            z ∉ stHull n (Y n o, fun k => σ (min k n) o) →
            (h o + smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y),
              (Y n o, fun k => σ (min k n) o)) ∈ A) →
          ∀ᵐ p ∂μ, stHull n (Z n p, fun k => c (min k n) p) ⊆ winC z l m →
            z ∉ stHull n (Z n p, fun k => c (min k n) p) →
            (h' p, (Z n p, fun k => c (min k n) p)) ∈ A := by
  obtain ⟨hE, hm, hzb, hX, hk⟩ := hC
  have hP : IsProbabilityMeasure P := hE.1.isProbabilityMeasure'
  obtain ⟨a, T, hO⟩ := ordinaryDrive_of_evolution z hE hκ hF hseed
  -- times which announce the lifetime for the driving filtration
  set 𝓗 := killedDrivingFiltration hX with h𝓗
  have hrc : (usualAugmentation 𝓗 P).IsRightContinuous :=
    InteractingSLE.Ito.isRightContinuous_usualAugmentation _ _
  obtain ⟨T', hT', -⟩ := InteractingSLE.WholeField.exists_isAnnouncingSeq_of_adapted
    (𝓖 := usualAugmentation 𝓗 P) (B := Br) (κ := κ) (xL := xL) (xR := xR)
    (fun s hs h0 => InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hs h0 0)
    (InteractingSLE.Ito.adaptedBefore_mono (InteractingSLE.Ito.le_usualAugmentation _ _)
      (adaptedBefore_killedDriving_W hX))
    (fun i => InteractingSLE.Ito.adaptedBefore_mono
      (InteractingSLE.Ito.le_usualAugmentation _ _) (adaptedBefore_killedDriving_VL hX i))
    (fun i => InteractingSLE.Ito.adaptedBefore_mono
      (InteractingSLE.Ito.le_usualAugmentation _ _) (adaptedBefore_killedDriving_VR hX i))
    hE.2.2.2.2 (hE.ae_tendsto_threshold hκ) hseed
  have hle : usualAugmentation 𝓗 P ≤ usualAugmentation 𝓕 P := hO.drive.filtration_le hX
  have hT'F : IsAnnouncingSeq (usualAugmentation 𝓕 P) P ζ T' :=
    ⟨fun n t => hle t _ (hT'.1 n t), hT'.2⟩
  have hO' : OrdinaryDrive κ ρL ρR xL xR z P 𝓕 X VL VR Br ζ a T' (boundU κ ρL ρR) :=
    ⟨hO.drive, hO.facts, hO.ext, ⟨hT'F, hO.seq.startL, hO.seq.startR, hO.seq.gauge⟩, hO.norm_le,
      hO.path, hO.noise, hO.trace⟩
  obtain ⟨Ω', mΩ', μ, hμ, h', W, WL, WR, ζ', Z, c, Y, σ, hh', hgff, hD, hgood, ⟨e, he⟩, hk1⟩ :=
    exists_line_with_kernel (α := α) (β := β) hO' hκ hz
  refine ⟨Ω', mΩ', μ, hμ, h', W, WL, WR, ζ', Z, c, Y, σ, hh', hgff, hD, hgood, ?_⟩
  intro n l m K hK A hA hQA
  have hseqH : SeqData P 𝓗 VL VR ζ xL xR a T' :=
    ⟨hT', hO.seq.startL, hO.seq.startR, hO.seq.gauge⟩
  obtain ⟨𝒢, hS𝒢, hopt⟩ := exists_sigma_stopped_field (κ := κ) (ρL := ρL) (ρR := ρR) (h := h) (Br := Br)
    hO.drive hX (fun τ hτ hlt u hu φ => (hk τ hτ hlt).2 u hu φ) hseqH e he hD.mσ hD.mY
    hD.stopped hD.before n
  -- the zero boundary part of the ordinary field
  have hu₀ : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR xL xR) (forceJumpSet xL xR)
      (stU₀ κ ρL ρR xL xR) := hO.ext.2
  have hu0c : ContinuousOn (stU₀ κ ρL ρR xL xR) H := fun w hw =>
    (hu₀.1 w hw).1.continuousAt.continuousWithinAt
  obtain ⟨C0, hC0⟩ := hu₀.2.1
  have hX0 := hzb _ hu₀
  have hhm : ∀ φ : TestOn upperHalfPlaneOpens, Measurable fun o => h o φ :=
    measurable_distOn_iff.1 hm
  obtain ⟨Q, hQ, hQP, hPQ, hk2⟩ := exists_tilt_kernel_window hu0c hC0 hX0 hhm hD.mY hD.mσ n hK
    𝒢 hS𝒢 hopt
  -- facts of the ordinary drive
  have hfacts : ∀ᵐ o ∂P, X 0 o = 0 ∧ ContinuousOn (fun t => X t o) {t | (t : ℝ≥0∞) < ζ o} := by
    filter_upwards [hO.drive.path] with o ho using ⟨ho.1, ho.2.1⟩
  have h0Y : ∀ᵐ o ∂P, (Y n o 0).1 = 0 := by
    filter_upwards [hD.stopped n, hfacts] with o h1 h2
    rw [h1 0, min_eq_left zero_le]
    exact h2.1
  have h0Z : ∀ᵐ p ∂μ, (Z n p 0).1 = 0 := by
    have hm : MeasurableSet {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | (s.1 0).1 = 0} :=
      measurableSet_eq_fun (measurable_fst.comp
        ((continuous_eval_const (0 : ℝ≥0)).measurable.comp measurable_fst)) measurable_const
    have hg : Measurable fun p => (Z n p, fun k => c (min k n) p) :=
      (hD.mZ n).prodMk (measurable_pi_iff.2 fun k => hD.mc _)
    have hg' : Measurable fun o => (Y n o, fun k => σ (min k n) o) :=
      (hD.mY n).prodMk (measurable_pi_iff.2 fun k => hD.mσ _)
    have h1 : ∀ᵐ s ∂P.map (fun o => (Y n o, fun k => σ (min k n) o)), (s.1 0).1 = 0 :=
      (ae_map_iff hg'.aemeasurable hm).2 h0Y
    exact ae_of_ae_map (p := fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) => (s.1 0).1 = 0)
      hg.aemeasurable ((hD.ac n).ae_le h1)
  have hvol : ∀ᵐ o ∂P, ∀ V : Set ℂ, IsCompact V → V ⊆ H →
      Tendsto (fun k : ℕ => (k + 1) * volume.real
        (V ∩ cthickening (5 * (2 ^ k)⁻¹) (fwdHull (drvC (Y n o) (σ n o)) (σ n o)))) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_volume_near_fwdHull hκ hκ4 hF hadm hE, hD.stopped n, hD.before,
      hfacts] with o hv h1 h2 h3 V hV hVH
    have e1 := fwdHull_eq_drvC_of_stopped (w := fun t => X t o) (f := Y n o) (r := σ n o)
      (ζ := ζ o) (fun t ht => by rw [h1 t, min_eq_left ht]) h3.1 h3.2 (h2 n)
    rw [← e1]
    exact hv (σ n o) V hV hVH
  have hq0 : ContinuousOn (qU₀ κ α β ρL ρR z xL xR) H := fun w hw =>
    (harmonicOnNhd_qU₀ hz w hw).1.continuousAt.continuousWithinAt
  have hX' : IsZBGFFProcess upperHalfPlaneOpens
      (fun φ p => h' p φ - ∫ y, qU₀ κ α β ρL ρR z xL xR y * φ y) μ := by
    convert hgff.process using 1
    funext φ p
    change _ = h' p φ - smoothDist upperHalfPlaneOpens _ φ
    rw [SupercriticalConformalCovariance.GM24.smoothDist_apply (B := upperHalfPlaneOpens) hq0]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _))
  have hmK : ContinuousOn (fun y => mirrorPart α β z y - K y) H :=
    (continuousOn_mirrorPart α β hz).sub hK.smooth.continuous.continuousOn
  exact window_transfer (κ := κ) (α := α) (β := β) (ρL := ρL) (ρR := ρR) hz hPQ hQP hhm hh'
    hu0c hX0 hq0 hX' hmK n (hD.mZ n) hD.mc (hD.mY n) hD.mσ (hD.ac n) hvol h0Z h0Y
    (fun φ G hG hGs => hk1 n φ G hG hGs) hK.compact.isClosed hk2 hA (hQP.ae_le hQA)

end IGBlueprint.PrintedIV.R4A
