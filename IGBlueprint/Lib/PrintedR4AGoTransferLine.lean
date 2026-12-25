import IGBlueprint.Lib.PrintedR4AGoTransfer
import IGBlueprint.Lib.PrintedR4AGoWireCapLine
import IGBlueprint.Lib.PrintedR4AGoStopCap
import IGBlueprint.Lib.PrintedR4AGoWindowOn
import IGBlueprint.Lib.PrintedR4AThinLocal

/-!
# The local transfer from the ordinary coupling to the singular coupling

Without any condition on the weights beyond the one needed for the coupling: after a fixed time, up to the next time
at which the line touches the real line, and away from the hull at the fixed time, the field of the singular line on
an open set is absolutely continuous to the ordinary field. This is the form of the transfer for lines which touch
the real line.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Complex Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate
open QuantumZipper (H fwdHull)
open InteractingSLE InteractingSLE.Coupling InteractingSLE.StoppedPath InteractingSLE.Sec7.RandRestart LQGMetric
open InteractingSLE.Dimension
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

namespace Before

variable {nL nR : ℕ}

/-- The drives which have left the fixed set alone at the time `q₀` and whose force points stay away from the driving
point between `q₀` and the `n`-th time. -/
def localD (q₀ : ℝ≥0) (O : Set ℂ) (δ : ℝ) (n : ℕ) :
    Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) :=
  {s | q₀ ≤ s.2 n ∧ Disjoint (closure O) (fwdHull (drvC s.1 q₀) q₀) ∧
    ∀ u, q₀ ≤ u → u ≤ s.2 n → GapsGE δ (s.1 u).1 (s.1 u).2.1 (s.1 u).2.2}

theorem measurableSet_localD (q₀ : ℝ≥0) {O : Set ℂ} (hO : IsCompact (closure O)) (δ : ℝ) (n : ℕ) :
    MeasurableSet (localD (nL := nL) (nR := nR) q₀ O δ n) := by
  have h1 : MeasurableSet {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | q₀ ≤ s.2 n} :=
    measurableSet_le measurable_const ((measurable_pi_apply n).comp measurable_snd)
  have h2 : MeasurableSet {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) |
      Disjoint (closure O) (fwdHull (drvC s.1 q₀) q₀)} := by
    have h := measurableSet_disjoint_stHull (nL := nL) (nR := nR) hO 0
    have hg : Measurable fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) =>
        (s.1, fun _ : ℕ => q₀) := measurable_fst.prodMk measurable_const
    exact hg h
  have hG : IsClosed {x : DState nL nR | GapsGE δ x.1 x.2.1 x.2.2} := by
    have e : {x : DState nL nR | GapsGE δ x.1 x.2.1 x.2.2}
        = (⋂ i, {x | δ ≤ |x.1 - x.2.1 i|}) ∩ ⋂ i, {x | δ ≤ |x.1 - x.2.2 i|} := by
      ext x
      simp only [GapsGE, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [e]
    refine (isClosed_iInter fun i => ?_).inter (isClosed_iInter fun i => ?_)
    · exact isClosed_le continuous_const (by
        show Continuous fun x : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) => |x.1 - x.2.1 i|
        fun_prop)
    · exact isClosed_le continuous_const (by
        show Continuous fun x : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) => |x.1 - x.2.2 i|
        fun_prop)
  set clamp : ℕ → C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) → ℝ≥0 :=
    fun j s => max q₀ (min (denseSeq ℝ≥0 j) (s.2 n)) with hclamp
  have h3 : MeasurableSet (⋂ j, {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) |
      GapsGE δ (s.1 (clamp j s)).1 (s.1 (clamp j s)).2.1 (s.1 (clamp j s)).2.2}) := by
    refine MeasurableSet.iInter fun j => ?_
    have hc : Measurable (clamp j) :=
      measurable_const.max (measurable_const.min ((measurable_pi_apply n).comp measurable_snd))
    have he : Measurable fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) => s.1 (clamp j s) := by
      have h : Continuous fun p : C(ℝ≥0, DState nL nR) × ℝ≥0 => p.1 p.2 := continuous_eval
      exact h.measurable.comp (measurable_fst.prodMk hc)
    exact he hG.measurableSet
  have e : localD (nL := nL) (nR := nR) q₀ O δ n
      = {s | q₀ ≤ s.2 n} ∩ {s | Disjoint (closure O) (fwdHull (drvC s.1 q₀) q₀)}
        ∩ ⋂ j, {s | GapsGE δ (s.1 (clamp j s)).1 (s.1 (clamp j s)).2.1 (s.1 (clamp j s)).2.2} := by
    ext s
    simp only [localD, mem_setOf_eq, mem_inter_iff, mem_iInter, and_assoc]
    refine and_congr_right fun hq => and_congr_right fun _ => ⟨fun h j => ?_, fun h u hu1 hu2 => ?_⟩
    · exact h _ (le_max_left _ _) (max_le hq (min_le_right _ _))
    · set F : ℝ≥0 → ℝ≥0 := fun v => max q₀ (min v (s.2 n)) with hF
      have hFc : Continuous F := continuous_const.max (continuous_id.min continuous_const)
      have hcl : IsClosed {v : ℝ≥0 | GapsGE δ (s.1 (F v)).1 (s.1 (F v)).2.1 (s.1 (F v)).2.2} :=
        hG.preimage (s.1.continuous.comp hFc)
      have hall : ∀ v, v ∈ {v : ℝ≥0 | GapsGE δ (s.1 (F v)).1 (s.1 (F v)).2.1 (s.1 (F v)).2.2} :=
        fun v => (denseRange_denseSeq ℝ≥0).induction_on v hcl h
      have hFu : F u = u := by
        simp only [hF, min_eq_left hu2, max_eq_right hu1]
      have := hall u
      rwa [mem_setOf_eq, hFu] at this
  rw [e]
  exact (h1.inter h2).inter h3

/-- **The local transfer from the ordinary coupling to the singular coupling.** -/
theorem exists_singular_transfer_local {κ α β : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {z : ℂ} (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hz : 0 < z.im)
    (hF : IsOrderedForceWord xL xR)
    (hseed : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {Br : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → DistOn upperHalfPlaneOpens}
    (hC : IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 X VL VR Br ζ h) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (_ : IsProbabilityMeasure μ) (_ : StandardBorelSpace Ω')
      (h' : Ω' → DistOn upperHalfPlaneOpens) (W : ℝ≥0 → Ω' → ℝ) (WL : Fin nL → ℝ≥0 → Ω' → ℝ)
      (WR : Fin nR → ℝ≥0 → Ω' → ℝ) (ζ' : Ω' → ℝ≥0∞)
      (Z : ℕ → Ω' → C(ℝ≥0, DState nL nR)) (c : ℕ → Ω' → ℝ≥0)
      (Y : ℕ → Ω → C(ℝ≥0, DState nL nR)) (σ : ℕ → Ω → ℝ≥0),
      Measurable h' ∧
      IsZeroBoundaryGFF upperHalfPlaneOpens
        (fun ω => h' ω - smoothDist upperHalfPlaneOpens (qU₀ κ α β ρL ρR z xL xR)) μ ∧
      LineLocal κ α β ρL ρR z μ h' W WL WR ζ' ∧
      DriveAC P X VL VR ζ μ W WL WR ζ' Z c Y σ ∧
      (∀ᵐ ω ∂μ, SingularPath xL xR ρL ρR z (fun t => W t ω) (fun i t => WL i t ω)
          (fun i t => WR i t ω) (ζ' ω) ∧
        traceFn (fun t => W t ω) 0 = 0 ∧
        ContinuousOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' ω →
          IsFilling (fwdHull (fun s : ℝ => W s.toNNReal ω) t)
            (traceFn (fun t => W t ω) '' Icc 0 t)) ∧
      ∀ (q : ℚ) (q' : ℝ≥0) (k : ℕ), q' ≤ (k : ℝ≥0) → ∀ (O : Opens ℂ),
        O ≤ upperHalfPlaneOpens → IsCompact (closure (O : Set ℂ)) →
        ∀ (n : ℕ) (l : List (ℚ × ℚ)) (m : ℕ) (K : ℂ → ℝ),
        CutWindow α β z (polyV z l) l.length K (winC z l m) →
        ∀ A : Set (DistOn O × (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0))),
          MeasurableSet A →
          (∀ᵐ o ∂P, (capC (Y n o) q', fun j => min (σ (min j n) o) q')
              ∈ localD (q : ℝ).toNNReal O (1 / ((k : ℝ) + 1)) n →
            stHull n (capC (Y n o) q', fun j => min (σ (min j n) o) q') ⊆ winC z l m →
            z ∉ stHull n (capC (Y n o) q', fun j => min (σ (min j n) o) q') →
            (restrictField O (h o + smoothDist upperHalfPlaneOpens (fun y => mirrorPart α β z y - K y)),
              (capC (Y n o) q', fun j => min (σ (min j n) o) q')) ∈ A) →
          ∀ᵐ p ∂μ, (capC (Z n p) q', fun j => min (c (min j n) p) q')
              ∈ localD (q : ℝ).toNNReal O (1 / ((k : ℝ) + 1)) n →
            stHull n (capC (Z n p) q', fun j => min (c (min j n) p) q') ⊆ winC z l m →
            z ∉ stHull n (capC (Z n p) q', fun j => min (c (min j n) p) q') →
            (restrictField O (h' p), (capC (Z n p) q', fun j => min (c (min j n) p) q')) ∈ A := by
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
  obtain ⟨Ω', mΩ', μ, hμ, hsb, h', W, WL, WR, ζ', Z, c, Y, σ, hh', hgff, hline, hD, hgood, ⟨e, he⟩, hk1⟩ :=
    exists_line_with_kernels (α := α) (β := β) hO' hκ hz
  refine ⟨Ω', mΩ', μ, hμ, hsb, h', W, WL, WR, ζ', Z, c, Y, σ, hh', hgff, hline, hD, hgood, ?_⟩
  intro q q' k hq' O hOH hOc n l m K hK A hA hQA
  set q₀ : ℝ≥0 := (q : ℝ).toNNReal with hq₀
  have hseqH : SeqData P 𝓗 VL VR ζ xL xR a T' :=
    ⟨hT', hO.seq.startL, hO.seq.startR, hO.seq.gauge⟩
  obtain ⟨𝒢, hS𝒢, hopt⟩ := exists_sigma_stopped_field_cap (κ := κ) (ρL := ρL) (ρR := ρR) (h := h)
    (Br := Br) hO.drive hX (fun τ hτ hlt u hu φ => (hk τ hτ hlt).2 u hu φ) hseqH e he hD.mσ hD.mY
    hD.stopped hD.before q' n
  -- the zero boundary part of the ordinary field
  have hu₀ : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR xL xR) (forceJumpSet xL xR)
      (stU₀ κ ρL ρR xL xR) := hO.ext.2
  have hu0c : ContinuousOn (stU₀ κ ρL ρR xL xR) H := fun w hw =>
    (hu₀.1 w hw).1.continuousAt.continuousWithinAt
  obtain ⟨C0, hC0⟩ := hu₀.2.1
  have hX0 := hzb _ hu₀
  have hhm : ∀ φ : TestOn upperHalfPlaneOpens, Measurable fun o => h o φ :=
    measurable_distOn_iff.1 hm
  have mYc : ∀ j, Measurable fun o => capC (Y j o) q' := fun j => (measurable_capC q').comp (hD.mY j)
  have mσc : ∀ j, Measurable fun o => min (σ j o) q' := fun j => (hD.mσ j).min measurable_const
  obtain ⟨Q, hQ, hQP, hPQ, hk2⟩ := exists_tilt_kernel_window (Y := fun j o => capC (Y j o) q')
    (σ := fun j o => min (σ j o) q') hu0c hC0 hX0 hhm mYc mσc n hK 𝒢 hS𝒢 hopt
  -- facts of the ordinary drive
  have hfacts : ∀ᵐ o ∂P, X 0 o = 0 ∧ ContinuousOn (fun t => X t o) {t | (t : ℝ≥0∞) < ζ o} := by
    filter_upwards [hO.drive.path] with o ho using ⟨ho.1, ho.2.1⟩
  have h0Y : ∀ᵐ o ∂P, (capC (Y n o) q' 0).1 = 0 := by
    filter_upwards [hD.stopped n, hfacts] with o h1 h2
    rw [capC_apply, min_eq_left (zero_le : (0 : ℝ≥0) ≤ q'), h1 0, min_eq_left zero_le]
    exact h2.1
  have hg : Measurable fun p => (Z n p, fun j => c (min j n) p) :=
    (hD.mZ n).prodMk (measurable_pi_iff.2 fun j => hD.mc _)
  have hg' : Measurable fun o => (Y n o, fun j => σ (min j n) o) :=
    (hD.mY n).prodMk (measurable_pi_iff.2 fun j => hD.mσ _)
  have h0Z : ∀ᵐ p ∂μ, (capC (Z n p) q' 0).1 = 0 := by
    have hm : MeasurableSet {s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | (s.1 0).1 = 0} :=
      measurableSet_eq_fun (measurable_fst.comp
        ((continuous_eval_const (0 : ℝ≥0)).measurable.comp measurable_fst)) measurable_const
    have h0Y' : ∀ᵐ o ∂P, (Y n o 0).1 = 0 := by
      filter_upwards [h0Y] with o ho
      rwa [capC_apply, min_eq_left (zero_le : (0 : ℝ≥0) ≤ q')] at ho
    have h1 : ∀ᵐ s ∂P.map (fun o => (Y n o, fun j => σ (min j n) o)), (s.1 0).1 = 0 :=
      (ae_map_iff hg'.aemeasurable hm).2 h0Y'
    have h2 : ∀ᵐ p ∂μ, (Z n p 0).1 = 0 :=
      ae_of_ae_map (p := fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) => (s.1 0).1 = 0)
        hg.aemeasurable ((hD.ac n).ae_le h1)
    filter_upwards [h2] with p hp
    rwa [capC_apply, min_eq_left (zero_le : (0 : ℝ≥0) ≤ q')]
  have hac : μ.map (fun p => (capC (Z n p) q', fun j => min (c (min j n) p) q'))
      ≪ P.map (fun o => (capC (Y n o) q', fun j => min (σ (min j n) o) q')) := by
    have hcap : Measurable fun s : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) =>
        (capC s.1 q', fun j => min (s.2 j) q') :=
      ((measurable_capC q').comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun j =>
          ((measurable_pi_apply j).comp measurable_snd).min measurable_const)
    have h1 := (hD.ac n).map hcap
    rwa [Measure.map_map hcap hg, Measure.map_map hcap hg'] at h1
  have hOs : (O : Set ℂ) ⊆ closure (O : Set ℂ) := subset_closure
  have hvol : ∀ᵐ o ∂P, (capC (Y n o) q', fun j => min (σ (min j n) o) q')
        ∈ localD q₀ O (1 / ((k : ℝ) + 1)) n →
      ∀ V : Set ℂ, IsCompact V → V ⊆ (O : Set ℂ) → Tendsto (fun j : ℕ => (j + 1) * volume.real
        (V ∩ cthickening (5 * (2 ^ j)⁻¹)
          (fwdHull (drvC (capC (Y n o) q') (min (σ n o) q')) (min (σ n o) q')))) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_volume_near_fwdHull_off hκ hκ4 hE, hD.stopped n, hD.before, hfacts]
      with o hv h1 h2 h3 hDo V hV hVO
    obtain ⟨hqs, hdis, hgap⟩ := hDo
    simp only [min_self] at hqs hgap
    set s : ℝ≥0 := min (σ n o) q' with hs
    have hsq : s ≤ q' := min_le_right _ _
    have hsσ : s ≤ σ n o := min_le_left _ _
    have hsζ : (s : ℝ≥0∞) < ζ o := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsσ) (h2 n)
    have hfu : ∀ u ≤ s, capC (Y n o) q' u
        = (X u o, fun i => VL i u o, fun i => VR i u o) := fun u hu => by
      rw [capC_apply, min_eq_left (hu.trans hsq), h1 u, min_eq_left (hu.trans hsσ)]
    have hhull : ∀ r ≤ s, fwdHull (fun v : ℝ => X v.toNNReal o) r
        = fwdHull (drvC (capC (Y n o) q') r) r := fun r hr =>
      fwdHull_eq_drvC_of_stopped (w := fun t => X t o) (ζ := ζ o)
        (fun t ht => by rw [hfu t (ht.trans hr)]) h3.1 h3.2
        (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) hsζ)
    have hadd : q₀ + (s - q₀) = s := add_tsub_cancel_of_le hqs
    have h4 := hv q k (s - q₀) (tsub_le_self.trans (hsq.trans hq'))
    rw [← hq₀, hadd] at h4
    have h5 := h4 hsζ (fun u hu1 hu2 => by
      have := hgap u hu1 hu2
      rwa [hfu u hu2] at this) V hV (hVO.trans fun y hy => hOH hy)
      (by
        rw [hhull q₀ hqs]
        exact hdis.mono_left (hVO.trans hOs))
    rwa [hhull s le_rfl] at h5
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
  exact window_transfer_on (κ := κ) (α := α) (β := β) (ρL := ρL) (ρR := ρR) hz hPQ hQP hhm hh' hOH
    (measurableSet_localD q₀ hOc _ n) hu0c hX0 hq0 hX' hmK n
    (Z := fun p => capC (Z n p) q') (c := fun j p => min (c j p) q')
    (Y := fun o => capC (Y n o) q') (σ := fun j o => min (σ j o) q')
    ((measurable_capC q').comp (hD.mZ n)) (fun j => (hD.mc j).min measurable_const) (mYc n) mσc
    hac hvol h0Z h0Y (fun φ G hG hGs => hk1 q' n φ G hG hGs) hK.compact.isClosed hk2 hA
    (hQP.ae_le hQA)

end Before

end IGBlueprint.PrintedIV.R4A
