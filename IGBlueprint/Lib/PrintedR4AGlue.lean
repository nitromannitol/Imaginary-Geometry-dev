import IGBlueprint.Lib.PrintedR4ADriveStmt
import IGBlueprint.Lib.PrintedR4AAnnounce
import IGBlueprint.Lib.PrintedR4AMeanMart
import IGBlueprint.Lib.PrintedR4AExtend
import IGBlueprint.Lib.PrintedR4AGlueLp
import IGBlueprint.Lib.PrintedR4AGlueStep
import IGBlueprint.Lib.PrintedR4AGlueParts
import InteractingSLE.Spec.Coupling.Assembly11Drv
import InteractingSLE.Spec.Coupling.WholeField5Ext
import InteractingSLE.Spec.Ito.FiltrationBasic
import InteractingSLE.Spec.Ito.Gm2Local
import InteractingSLE.Spec.Sec7.CounterflowHullBound

/-!
# The equation of the driving function of a singular line, in every coupling
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open QuantumZipper (fwdHull fwdMap)
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling InteractingSLE.Ito.Gm2

/-- Countably many continuous local martingales have adapted versions on one set of full
measure known at time zero. -/
theorem exists_common_version {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓖 : Filtration ℝ≥0 mΩ} {ι : Type*} [Countable ι] [IsProbabilityMeasure P]
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[𝓖 0] s) (X : ι → ℝ≥0 → Ω → ℝ)
    (hXc : ∀ i ω, Continuous fun t => X i t ω)
    (hX : ∀ i, IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) (X i)) :
    ∃ H : Set Ω, MeasurableSet[𝓖 0] H ∧ (∀ᵐ ω ∂P, ω ∈ H) ∧
      ∀ i, StronglyAdapted 𝓖 (fun t => H.indicator (X i t)) ∧
        IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) (fun t => H.indicator (X i t)) := by
  choose _hc σ hσ hσ0 hσex hM using hX
  set Q : Ω → Prop := fun ω => ∀ i, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) < ⊤ →
    ∀ᶠ n in atTop, (r : WithTop ℝ≥0) < σ i n ω with hQdef
  have hQ : ∀ᵐ ω ∂P, Q ω := ae_all_iff.2 hσex
  set H : Set Ω := (toMeasurable P {ω | ¬ Q ω})ᶜ with hHdef
  have hnul : P (toMeasurable P {ω | ¬ Q ω}) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hQ
  have hH0 : MeasurableSet[𝓖 0] H := (hnull _ (measurableSet_toMeasurable _ _) hnul).compl
  have hHQ : ∀ ω ∈ H, Q ω := fun ω h => by_contra fun hn => h (subset_toMeasurable _ _ hn)
  have hHae : ∀ᵐ ω ∂P, ω ∈ H := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnul] with ω h using h
  refine ⟨H, hH0, hHae, fun i => ⟨fun t => ?_, ae_of_all _ fun ω => ?_, σ i, hσ i, hσ0 i,
    hσex i, fun n => ?_⟩⟩
  · refine stronglyMeasurable_of_tendsto atTop
      (f := fun n => H.indicator (stoppedProcess
        (fun t => {ω | 0 < σ i n ω}.indicator (X i t)) (σ i n) t))
      (fun n => ((hM i n).stronglyAdapted t).indicator (𝓖.mono bot_le _ hH0))
      (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases h : ω ∈ H
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hHQ ω h i t (WithTop.coe_lt_top t)] with n hn
      have e : (min (t : WithTop ℝ≥0) (σ i n ω)).untopA = t := by
        rw [min_eq_left hn.le]
        rfl
      have h0 : ω ∈ {ω | 0 < σ i n ω} :=
        lt_of_le_of_lt (show (0 : WithTop ℝ≥0) ≤ t from bot_le) hn
      rw [indicator_of_mem h, indicator_of_mem h]
      show X i t ω = {ω | 0 < σ i n ω}.indicator
        (X i ((min (t : WithTop ℝ≥0) (σ i n ω)).untopA)) ω
      rw [indicator_of_mem h0, e]
    · simp only [indicator_of_notMem h]
      exact tendsto_const_nhds
  · by_cases h : ω ∈ H
    · simp only [indicator_of_mem h]
      exact (hXc i ω).continuousOn
    · simp only [indicator_of_notMem h]
      exact continuousOn_const
  · have e : stoppedProcess (fun t => {ω | 0 < σ i n ω}.indicator (H.indicator (X i t)))
        (σ i n) = fun t => H.indicator (stoppedProcess
          (fun t => {ω | 0 < σ i n ω}.indicator (X i t)) (σ i n) t) := by
      funext t ω
      simp only [stoppedProcess]
      by_cases h : ω ∈ H <;> by_cases h' : ω ∈ {ω | 0 < σ i n ω} <;> simp [h, h', stoppedProcess]
    rw [e]
    exact martingale_indicator_zero (hM i n) hH0

/-- A process adapted before `ζ` stays so on the product with an independent space. -/
theorem adaptedBefore_prod_fst {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀}
    {𝓖 : Filtration ℝ≥0 mΩ} (𝓦 : Filtration ℝ≥0 m₀) {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (hX : AdaptedBefore 𝓖 ζ X) :
    AdaptedBefore (WholeField.prodFiltration 𝓖 𝓦) (fun p => ζ p.1) (fun t p => X t p.1) := by
  intro t A hA
  rw [WholeField.prodFiltration_apply]
  exact (le_sup_left : (𝓖 t).comap Prod.fst ≤ (𝓖 t).comap Prod.fst ⊔ (𝓦 t).comap Prod.snd) _
    ⟨_, hX t A hA, rfl⟩

variable {nL nR : ℕ}

/-- The compensated driving function of a singular line, stopped before its lifetime, is a
continuous martingale with clock `κt`. -/
theorem exists_singular_martingale {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ α β : ℝ} (hκ : 0 < κ) {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {zs : ℂ} (hzs : 0 < zs.im)
    {h : Ω → HField} (hm : Measurable h) {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    (hX : IsMeasurableKilledDriving W VL VR ζ)
    (hpath : ∀ᵐ ω ∂P, SingularPath xL xR ρL ρR zs (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (ζ ω))
    (hcf : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime (drivingFiltration P hX) τ),
      (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) → ∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P,
        Disjoint (tsupport φ) (fwdHull (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0)) →
          condExp hτ.measurableSpace P (fun ω' => cexp (I * (h ω' φ : ℂ))) ω =
            cexp (I * ((∫ w, singularMean κ α β (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0)
                (meanAt κ ρL ρR W VL VR ω ((τ ω).untopD 0)) zs w * φ w : ℝ) : ℂ) -
              (((1 / 2 : ℝ) * loewnerGreenEnergy (rpath (W · ω)) ((τ ω).untopD 0 : ℝ≥0) φ : ℝ)
                : ℂ))) :
    ∃ (M : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0), (∀ ω, Continuous fun t => M t ω) ∧
      StronglyAdapted (drivingFiltration P hX) M ∧ (∀ ω, M 0 ω = 0) ∧
      (∀ n, IsStoppingTime (drivingFiltration P hX) (fun ω => (S n ω : WithTop ℝ≥0))) ∧
      (∀ ω, Monotone fun n => S n ω) ∧
      (∀ n, Martingale (fun t ω => M (min t (S n ω)) ω) (drivingFiltration P hX) P) ∧
      (∀ n, Martingale (fun t ω => M (min t (S n ω)) ω ^ 2 -
        κ * ((min t (S n ω) : ℝ≥0) : ℝ)) (drivingFiltration P hX) P) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → (∃ n, t ≤ S n ω) ∧
        IntervalIntegrable (fun s : ℝ => singularDrift κ α β (rpath (W · ω)) s zs) volume 0 t ∧
        M t ω = MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) t ω -
          ∫ s in (0 : ℝ)..t, singularDrift κ α β (rpath (W · ω)) s zs := by
  by_cases hthr : InteractingSLE.ForceWord.ThresholdCondition ρL ρR 0 xL xR
  · have hz0 : ∀ᵐ ω ∂P, ζ ω = 0 := by
      filter_upwards [hpath] with ω hp
      obtain ⟨hW0, hL0, hR0, -, -, -, -, -, -, -, halv, -⟩ := hp
      by_contra h0
      have h1 := (halv 0 (by simpa using pos_iff_ne_zero.2 h0)).1
      have eW : W 0 ω = 0 := hW0
      have eL : (fun i => VL i 0 ω) = xL := funext hL0
      have eR : (fun i => VR i 0 ω) = xR := funext hR0
      apply h1
      show InteractingSLE.ForceWord.ThresholdCondition ρL ρR (W 0 ω) (fun i => VL i 0 ω)
        (fun i => VR i 0 ω)
      rw [eW, eL, eR]
      exact hthr
    refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ => continuous_const,
      fun _ => stronglyMeasurable_const, fun _ => rfl, fun _ => isStoppingTime_const _ 0,
      fun _ => monotone_const, fun _ => martingale_const _ P (0 : ℝ), fun n => ?_, ?_⟩
    · have e : (fun (t : ℝ≥0) (_ : Ω) => (0 : ℝ) ^ 2 - κ * ((min t 0 : ℝ≥0) : ℝ)) =
          fun _ _ => 0 := by
        funext t _
        rw [min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le)]
        simp
      rw [e]
      exact martingale_const _ P (0 : ℝ)
    · filter_upwards [hz0] with ω h t ht
      rw [h] at ht
      exact absurd ht (by simp)
  -- the line starts
  have h0ζ : ∀ᵐ ω ∂P, 0 < ζ ω := by
    filter_upwards [hpath] with ω hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hzero, -⟩ := hp
    exact pos_iff_ne_zero.2 fun h0 => hthr (hzero h0)
  have hxLR : (∀ i, xL i ≤ 0) ∧ ∀ i, 0 ≤ xR i := by
    obtain ⟨ω, hp, h0⟩ := (hpath.and h0ζ).exists
    obtain ⟨hW0, hL0, hR0, -, -, -, hord, -⟩ := hp
    have h1 := hord 0 (by simpa using h0)
    have eW : W 0 ω = 0 := hW0
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h2 : VL i 0 ω ≤ W 0 ω := h1.2.1 i
      have e : VL i 0 ω = xL i := hL0 i
      rwa [eW, e] at h2
    · have h2 : W 0 ω ≤ VR i 0 ω := h1.2.2.1 i
      have e : VR i 0 ω = xR i := hR0 i
      rwa [eW, e] at h2
  have hzsH : zs ∈ QuantumZipper.H := hzs
  set 𝓖 := drivingFiltration P hX with h𝓖
  haveI : 𝓖.IsRightContinuous :=
    isRightContinuous_usualAugmentation (killedDrivingFiltration hX) P
  have hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[𝓖 0] s := fun s hs h0 =>
    measurableSet_usualAugmentation_of_null (𝓕 := killedDrivingFiltration hX) hs h0 0
  have hle : killedDrivingFiltration hX ≤ 𝓖 := le_usualAugmentation _ P
  have hWa : AdaptedBefore 𝓖 ζ W := adaptedBefore_mono hle (adaptedBefore_killedDriving_W hX)
  have hVLa : ∀ i, AdaptedBefore 𝓖 ζ (VL i) := fun i =>
    adaptedBefore_mono hle (adaptedBefore_killedDriving_VL hX i)
  have hVRa : ∀ i, AdaptedBefore 𝓖 ζ (VR i) := fun i =>
    adaptedBefore_mono hle (adaptedBefore_killedDriving_VR hX i)
  obtain ⟨T, hT, hTm, hTae⟩ := exists_stoppingTimes_singularPath (P := P) hX hzs hpath
  -- announcing times with finite values
  set τa : ℕ → Ω → ℝ≥0 := fun m ω => (min (T m ω) ((m : ℝ≥0) : ℝ≥0∞)).toNNReal with hτadef
  have hτac : ∀ m ω, ((τa m ω : ℝ≥0) : ℝ≥0∞) = min (T m ω) ((m : ℝ≥0) : ℝ≥0∞) := fun m ω =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hτast : ∀ m, IsStoppingTime 𝓖 fun ω => (τa m ω : WithTop ℝ≥0) := by
    intro m
    have e : (fun ω => (τa m ω : WithTop ℝ≥0)) =
        fun ω => min (T m ω : WithTop ℝ≥0) ((m : ℝ≥0) : WithTop ℝ≥0) :=
      funext fun ω => hτac m ω
    rw [e]
    exact (hT m).min (isStoppingTime_const 𝓖 (m : ℝ≥0))
  have hτam : ∀ ω, Monotone fun m => τa m ω := by
    intro ω a b hab
    refine ENNReal.coe_le_coe.1 ?_
    rw [hτac, hτac]
    exact min_le_min (hTm ω hab) (ENNReal.coe_le_coe.2 (Nat.cast_le.2 hab))
  have hτalt : ∀ᵐ ω ∂P, ∀ m, (τa m ω : ℝ≥0∞) < ζ ω := by
    filter_upwards [hTae, h0ζ] with ω h h0 m
    rw [hτac]
    exact lt_of_le_of_lt (min_le_left _ _) ((h h0).1 m)
  have hτaex : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∃ m, t ≤ τa m ω := by
    filter_upwards [hTae, h0ζ] with ω h h0 t ht
    obtain ⟨m, hm'⟩ := (h h0).2 t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    refine ⟨max m n, ENNReal.coe_le_coe.1 ?_⟩
    rw [hτac]
    exact le_min (hm'.le.trans (hTm ω (le_max_left _ _)))
      (ENNReal.coe_le_coe.2 (hn.trans (Nat.cast_le.2 (le_max_right _ _))))
  have hTa : IsAnnouncingSeq 𝓖 P ζ τa :=
    ⟨hτast, hτam, fun m => hτalt.mono fun ω h => h m, hτaex⟩
  have h0ae : ∀ᵐ ω ∂P, 0 < ζ ω ∧ ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} ∧
      W 0 ω = 0 ∧ (∀ i, VL i 0 ω = xL i) ∧ ∀ i, VR i 0 ω = xR i := by
    filter_upwards [hpath, h0ζ] with ω hp h0
    obtain ⟨hW0, hL0, hR0, hWc, -⟩ := hp
    exact ⟨h0, hWc, hW0, hL0, hR0⟩
  have hL2 : ∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, MemLp (fun ω => h ω φ) 2 P := fun φ =>
    memLp_two_apply_of_singular (𝓖 := 𝓖) hzs h0ae hcf φ
      ((LQGMetric.measurable_distOn_apply φ).comp hm)
  have hpath' : ∀ᵐ ω ∂P, W 0 ω = 0 ∧ ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} ∧
      ((∀ i, ContinuousOn (fun t => VL i t ω) {t | (t : ℝ≥0∞) < ζ ω}) ∧
        ∀ i, ContinuousOn (fun t => VR i t ω) {t | (t : ℝ≥0∞) < ζ ω}) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → (∀ i, VL i t ω ≤ W t ω) ∧ ∀ i, W t ω ≤ VR i t ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → zs ∉ fwdHull (rpath (W · ω)) t := by
    filter_upwards [hpath] with ω hp
    obtain ⟨hW0, -, -, hWc, hLc, hRc, hord, -, -, -, halv, -⟩ := hp
    exact ⟨hW0, hWc, ⟨hLc, hRc⟩, fun t ht => ⟨(hord t ht).2.1, (hord t ht).2.2.1⟩,
      fun t ht => (halv t ht).2⟩
  set w₀ : ℕ → ℂ := fun m => ⟨0, 2 * (m : ℝ) + 2⟩ with hw₀def
  have hw₀ : ∀ m, 0 < (w₀ m).im := fun m => by
    show (0 : ℝ) < 2 * (m : ℝ) + 2
    positivity
  have hex' := fun m => exists_localMartingale_singMean (P := P) (𝓖 := 𝓖) hnull hWa hVLa hVRa hzs
    hpath' hTa hL2 (meanAt κ ρL ρR W VL VR)
    (fun ω t => isBoundedHarmonicExtension_meanAt ω t) hcf (hw₀ m)
  choose Gm _hGm0 hGmae σ _hσst _hσle hσ0 hσex hM using hex'
  set Q : Ω → Prop := fun ω => SingularPath xL xR ρL ρR zs (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (ζ ω) ∧ (∀ m, (τa m ω : ℝ≥0∞) < ζ ω) ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∃ m, t ≤ τa m ω) ∧
    (∀ m, ∀ r : ℝ≥0, (r : ℝ≥0∞) < min (ζ ω) (QuantumZipper.swallowTime (rpath (W · ω)) (w₀ m)) →
      ∀ᶠ n in atTop, (r : WithTop ℝ≥0) < σ m n ω) ∧ ∀ m, ω ∈ Gm m with hQdef
  have hQ : ∀ᵐ ω ∂P, Q ω := by
    filter_upwards [hpath, hτalt, hτaex, ae_all_iff.2 hσex, ae_all_iff.2 hGmae]
      with ω h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  set G : Set Ω := (toMeasurable P {ω | ¬ Q ω})ᶜ with hGdef
  have hnul : P (toMeasurable P {ω | ¬ Q ω}) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hQ
  have hG0 : MeasurableSet[𝓖 0] G := (hnull _ (measurableSet_toMeasurable _ _) hnul).compl
  have hGQ : ∀ ω ∈ G, Q ω := fun ω h => by_contra fun hn => h (subset_toMeasurable _ _ hn)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnul] with ω h using h
  set τ : ℕ → Ω → ℝ≥0 := fun m ω => if ω ∈ G then τa m ω else 0 with hτdef
  have hτon : ∀ m, ∀ ω ∈ G, τ m ω = τa m ω := fun m ω h => if_pos h
  have hτoff : ∀ m, ∀ ω ∉ G, τ m ω = 0 := fun m ω h => if_neg h
  have hτst : ∀ m, IsStoppingTime 𝓖 fun ω => (τ m ω : WithTop ℝ≥0) := by
    intro m t
    have e : {ω | (τ m ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
        (G ∩ {ω | (τa m ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) ∪ Gᶜ := by
      ext ω
      by_cases h : ω ∈ G
      · simp [hτon m ω h, h]
      · simp [hτoff m ω h, h]
        try exact bot_le
    rw [e]
    exact ((𝓖.mono bot_le _ hG0).inter (hτast m t)).union (𝓖.mono bot_le _ hG0.compl)
  have hτm : ∀ ω, Monotone fun m => τ m ω := by
    intro ω a b hab
    by_cases h : ω ∈ G
    · simp only [hτon _ ω h]
      exact hτam ω hab
    · simp only [hτoff _ ω h]
      exact le_rfl
  have hτζ : ∀ m, ∀ ω ∈ G, (τ m ω : ℝ≥0∞) < ζ ω := fun m ω h => by
    rw [hτon m ω h]
    exact (hGQ ω h).2.1 m
  have hτle : ∀ m, ∀ ω ∈ G, (τ m ω : ℝ) ≤ m := fun m ω h => by
    have h1 : (τa m ω : ℝ≥0∞) ≤ ((m : ℝ≥0) : ℝ≥0∞) := by
      rw [hτac]
      exact min_le_right _ _
    rw [hτon m ω h]
    exact_mod_cast ENNReal.coe_le_coe.1 h1
  have halive : ∀ m, ∀ ω ∈ G, w₀ m ∉ fwdHull (rpath (W · ω)) (τ m ω) := by
    intro m ω h
    have hWc : ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := (hGQ ω h).1.2.2.2.1
    have hc : Continuous fun x => W (min x (τ m ω)) ω :=
      hWc.comp_continuous (continuous_id.min continuous_const)
        fun x => lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) (hτζ m ω h)
    have h4 : 4 * (τ m ω : ℝ) < (w₀ m).im ^ 2 := by
      show 4 * (τ m ω : ℝ) < (2 * (m : ℝ) + 2) ^ 2
      nlinarith [hτle m ω h, Nat.cast_nonneg (α := ℝ) m]
    have h1 : w₀ m ∉ fwdHull (rpath fun x => W (min x (τ m ω)) ω) (τ m ω) :=
      InteractingSLE.Sec7.notMem_fwdHull_of_four_mul_lt_im_sq
        (hc.comp continuous_real_toNNReal) (hw₀ m) h4
    have e := compl_fwdHull_clamp hWc (le_refl (τ m ω)) (hτζ m ω h)
    rw [clampDrv_rpath] at e
    intro hh
    have h2 : w₀ m ∈ QuantumZipper.H \ fwdHull (rpath fun x => W (min x (τ m ω)) ω) (τ m ω) :=
      ⟨hw₀ m, h1⟩
    rw [← e] at h2
    exact h2.2 hh
  have hst := fun m => isCLMBefore_singular_stopped (P := P) (𝓖 := 𝓖) (α := α) (β := β) hκ
    hxLR.1 hxLR.2 hWa hzs (hw₀ m) hG0 hGae (Gm := Gm m) (fun ω h => (hGQ ω h).2.2.2.2 m)
    (fun ω h => (hGQ ω h).1) (hτst m) (hτoff m) (hτζ m) (halive m)
    (u := meanAt κ ρL ρR W VL VR) (fun _ _ => rfl) (hσ0 m)
    (fun ω h r hr => (hGQ ω h).2.2.2.1 m r hr) (fun n => (hM m n).1) (fun n => (hM m n).2)
  set N : ℝ≥0 → Ω → ℝ := fun t ω =>
    MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) t ω -
      ∫ s in (0 : ℝ)..t, singularDrift κ α β (rpath (W · ω)) s zs with hNdef
  set Nm : ℕ → ℝ≥0 → Ω → ℝ := fun m t ω => N (min t (τ m ω)) ω with hNmdef
  set Zm : ℕ → ℝ≥0 → Ω → ℝ := fun m t ω => Nm m t ω ^ 2 - κ * ((min t (τ m ω) : ℝ≥0) : ℝ)
    with hZmdef
  have hN0 : ∀ ω, N 0 ω = 0 := fun ω => by
    simp [hNdef, MartChar.martProc, MartChar.martValue]
  have hNc : ∀ ω ∈ G, ∀ c : ℝ≥0, (c : ℝ≥0∞) < ζ ω → ContinuousOn (fun t => N t ω) (Iic c) := by
    intro ω h c hc
    obtain ⟨-, -, -, hWc, hLc, hRc, -, -, -, -, halv, -⟩ := (hGQ ω h).1
    have hsub : Iic c ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := fun t ht =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hc
    have h1 : ContinuousOn (fun t =>
        MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) t ω) (Iic c) := by
      unfold MartChar.martProc MartChar.martValue
      refine ((hWc.mono hsub).sub continuousOn_const).add (continuousOn_const.mul
        (continuousOn_finset_sum _ fun j _ => continuousOn_const.mul
          (ContinuousOn.sub ?_ continuousOn_const)))
      cases j with
      | inl i => exact (hLc i).mono hsub
      | inr i => exact (hRc i).mono hsub
    have hd := continuousOn_singularDrift_path hWc hc hzsH (halv c hc).2 κ α β
    have h2 : ContinuousOn (fun t : ℝ≥0 =>
        ∫ s in (0 : ℝ)..t, singularDrift κ α β (rpath (W · ω)) s zs) (Iic c) := by
      have h3 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := (c : ℝ))
        (μ := volume) (f := fun s => singularDrift κ α β (rpath (W · ω)) s zs)
        (by rw [uIcc_of_le c.coe_nonneg]; exact hd.integrableOn_Icc)
      rw [uIcc_of_le c.coe_nonneg] at h3
      exact h3.comp NNReal.continuous_coe.continuousOn
        fun t ht => ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
    exact h1.sub h2
  have hNmc : ∀ m ω, Continuous fun t => Nm m t ω := by
    intro m ω
    by_cases h : ω ∈ G
    · exact (hNc ω h (τ m ω) (hτζ m ω h)).comp_continuous (continuous_id.min continuous_const)
        fun t => min_le_right t (τ m ω)
    · have e : (fun t => Nm m t ω) = fun _ => (0 : ℝ) := by
        funext t
        show N (min t (τ m ω)) ω = 0
        rw [hτoff m ω h, min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le), hN0]
      rw [e]
      exact continuous_const
  have hNm0 : ∀ m ω, Nm m 0 ω = 0 := fun m ω => by
    show N (min 0 (τ m ω)) ω = 0
    rw [min_eq_left (show (0 : ℝ≥0) ≤ τ m ω from bot_le), hN0]
  have hZmc : ∀ m ω, Continuous fun t => Zm m t ω := fun m ω =>
    ((hNmc m ω).pow 2).sub (continuous_const.mul
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  have hZm0 : ∀ m ω, Zm m 0 ω = 0 := fun m ω => by
    show Nm m 0 ω ^ 2 - κ * ((min 0 (τ m ω) : ℝ≥0) : ℝ) = 0
    rw [hNm0, min_eq_left (show (0 : ℝ≥0) ≤ τ m ω from bot_le)]
    simp
  obtain ⟨H, hH0, hHae, hH⟩ := exists_common_version (P := P) (𝓖 := 𝓖) hnull (Sum.elim Nm Zm)
    (fun i ω => by
      cases i with
      | inl m => exact hNmc m ω
      | inr m => exact hZmc m ω)
    (fun i => by
      cases i with
      | inl m => exact (hst m).1
      | inr m => exact (hst m).2)
  set X : ℕ → ℝ≥0 → Ω → ℝ := fun m t => H.indicator (Nm m t) with hXdef
  set Z : ℕ → ℝ≥0 → Ω → ℝ := fun m t => H.indicator (Zm m t) with hZdef
  have hXa : ∀ m, StronglyAdapted 𝓖 (X m) := fun m => (hH (Sum.inl m)).1
  have hZa : ∀ m, StronglyAdapted 𝓖 (Z m) := fun m => (hH (Sum.inr m)).1
  have hXon : ∀ m t, ∀ ω ∈ H, X m t ω = Nm m t ω := fun m t ω h => indicator_of_mem h _
  have hXoff : ∀ m t, ∀ ω ∉ H, X m t ω = 0 := fun m t ω h => indicator_of_notMem h _
  have hXc : ∀ m ω, Continuous fun t => X m t ω := fun m ω => by
    by_cases h : ω ∈ H
    · simp only [hXon m _ ω h]
      exact hNmc m ω
    · simp only [hXoff m _ ω h]
      exact continuous_const
  have hZc : ∀ m ω, Continuous fun t => Z m t ω := fun m ω => by
    by_cases h : ω ∈ H
    · simp only [hZdef, indicator_of_mem h]
      exact hZmc m ω
    · simp only [hZdef, indicator_of_notMem h]
      exact continuous_const
  have hX0 : ∀ m ω, X m 0 ω = 0 := fun m ω => by
    by_cases h : ω ∈ H
    · rw [hXon m 0 ω h, hNm0]
    · exact hXoff m 0 ω h
  have hZ0 : ∀ m ω, Z m 0 ω = 0 := fun m ω => by
    by_cases h : ω ∈ H
    · rw [hZdef]
      simp only [indicator_of_mem h, hZm0]
    · simp only [hZdef, indicator_of_notMem h]
  -- truncation
  set B : ℕ → ℝ≥0 → Ω → ℝ := fun m t ω => |X m t ω| - ((m : ℝ) + 1) with hBdef
  have hBm : ∀ m t, Measurable[𝓖 t] (B m t) := fun m t =>
    (continuous_abs.measurable.comp (hXa m t).measurable).sub_const _
  have hBc : ∀ m ω, Continuous (B m · ω) := fun m ω =>
    (continuous_abs.comp (hXc m ω)).sub continuous_const
  set f : ℕ → Ω → WithTop ℝ≥0 := fun m => firstNonneg (B m) with hfdef
  have hfst : ∀ m, IsStoppingTime 𝓖 (f m) := fun m => isStoppingTime_firstNonneg (hBm m) (hBc m)
  have hfpos : ∀ m ω, 0 < f m ω := by
    intro m ω
    refine lt_firstNonneg (r := 0) (hBc m) fun s hs => ?_
    have h0 : s = 0 := le_antisymm hs bot_le
    show |X m s ω| - ((m : ℝ) + 1) < 0
    rw [h0, hX0, abs_zero]
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  set S : ℕ → Ω → ℝ≥0 := fun m ω => (min (τ m ω : WithTop ℝ≥0) (f m ω)).untopD 0 with hSdef
  have hSc : ∀ m ω, (S m ω : WithTop ℝ≥0) = min (τ m ω : WithTop ℝ≥0) (f m ω) := by
    intro m ω
    have h1 : min (τ m ω : WithTop ℝ≥0) (f m ω) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h1
    simp only [hSdef, ← ha, WithTop.untopD_coe]
  have hSst : ∀ m, IsStoppingTime 𝓖 fun ω => (S m ω : WithTop ℝ≥0) := fun m => by
    rw [funext (hSc m)]
    exact (hτst m).min (hfst m)
  have hSτ : ∀ m ω, S m ω ≤ τ m ω := fun m ω =>
    WithTop.coe_le_coe.1 (by rw [hSc]; exact min_le_left _ _)
  have hSf : ∀ m ω, (S m ω : WithTop ℝ≥0) ≤ f m ω := fun m ω => by
    rw [hSc]; exact min_le_right _ _
  have hXb : ∀ m ω (s : ℝ≥0), s ≤ S m ω → |X m s ω| ≤ (m : ℝ) + 1 := by
    intro m ω s hs
    have h1 : B m s ω ≤ 0 := le_zero_of_le_firstNonneg (hBc m) (hfpos m ω)
      ((WithTop.coe_le_coe.2 hs).trans (hSf m ω))
    have h2 : |X m s ω| - ((m : ℝ) + 1) ≤ 0 := h1
    linarith
  have hXcons : ∀ a b, a ≤ b → ∀ ω (s : ℝ≥0), s ≤ τ a ω → X b s ω = X a s ω := by
    intro a b hab ω s hs
    have e : Nm b s ω = Nm a s ω := by
      show N (min s (τ b ω)) ω = N (min s (τ a ω)) ω
      rw [min_eq_left (hs.trans (hτm ω hab)), min_eq_left hs]
    by_cases h : ω ∈ H
    · rw [hXon b s ω h, hXon a s ω h, e]
    · rw [hXoff b s ω h, hXoff a s ω h]
  have hSm : ∀ ω, Monotone fun m => S m ω := by
    intro ω
    refine monotone_nat_of_le_succ fun m => WithTop.coe_le_coe.1 ?_
    rw [hSc (m + 1)]
    refine le_min (WithTop.coe_le_coe.2 ((hSτ m ω).trans (hτm ω (Nat.le_succ m)))) ?_
    refine (lt_firstNonneg (r := S m ω) (hBc (m + 1)) fun s hs => ?_).le
    have h1 := hXb m ω s hs
    show |X (m + 1) s ω| - (((m + 1 : ℕ) : ℝ) + 1) < 0
    rw [hXcons m (m + 1) (Nat.le_succ m) ω s (hs.trans (hSτ m ω)), Nat.cast_add, Nat.cast_one]
    linarith
  set N' : ℕ → ℝ≥0 → Ω → ℝ := fun m t ω => X m (min t (S m ω)) ω with hN'def
  have hXl : ∀ m, IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) (X m) := fun m =>
    (hH (Sum.inl m)).2
  have hZl : ∀ m, IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) (Z m) := fun m =>
    (hH (Sum.inr m)).2
  have hN' : ∀ m, Martingale (N' m) 𝓖 P := fun m =>
    martingale_stopped_of_localMartingale (hXc m) (hXa m) (hX0 m) (hXl m) (hSst m)
      (C := fun _ => (m : ℝ) + 1) monotone_const
      fun t ω => hXb m ω _ (min_le_right _ _)
  have hZbd : ∀ m (t : ℝ≥0) ω, |Z m (min t (S m ω)) ω| ≤ ((m : ℝ) + 1) ^ 2 + κ * t := by
    intro m t ω
    have ht0 : 0 ≤ κ * (t : ℝ) := mul_nonneg hκ.le t.coe_nonneg
    by_cases h : ω ∈ H
    · have e : Z m (min t (S m ω)) ω = X m (min t (S m ω)) ω ^ 2 -
          κ * ((min t (S m ω) : ℝ≥0) : ℝ) := by
        rw [hXon m _ ω h]
        show H.indicator (Zm m (min t (S m ω))) ω = _
        rw [indicator_of_mem h]
        show Nm m (min t (S m ω)) ω ^ 2 -
          κ * ((min (min t (S m ω)) (τ m ω) : ℝ≥0) : ℝ) = _
        rw [min_eq_left ((min_le_right _ _).trans (hSτ m ω))]
      rw [e]
      have h1 := hXb m ω _ (min_le_right t (S m ω))
      have h2 : X m (min t (S m ω)) ω ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : κ * ((min t (S m ω) : ℝ≥0) : ℝ) ≤ κ * t :=
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (min_le_left _ _)) hκ.le
      have h4 : 0 ≤ κ * ((min t (S m ω) : ℝ≥0) : ℝ) := mul_nonneg hκ.le (NNReal.coe_nonneg _)
      have h5 := sq_nonneg (X m (min t (S m ω)) ω)
      rw [abs_le]
      constructor <;> linarith [sq_nonneg ((m : ℝ) + 1)]
    · have e : Z m (min t (S m ω)) ω = 0 := indicator_of_notMem h _
      rw [e, abs_zero]
      exact add_nonneg (sq_nonneg _) ht0
  have hZ' : ∀ m, Martingale (fun t ω => Z m (min t (S m ω)) ω) 𝓖 P := fun m =>
    martingale_stopped_of_localMartingale (hZc m) (hZa m) (hZ0 m) (hZl m) (hSst m)
      (C := fun t => ((m : ℝ) + 1) ^ 2 + κ * t)
      (fun a b hab => by
        have := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hab) hκ.le
        linarith)
      (hZbd m)
  have hclock : ∀ m, StronglyAdapted 𝓖 fun t ω => ((min t (S m ω) : ℝ≥0) : ℝ) := by
    intro m
    have h0 : StronglyAdapted 𝓖 fun (t : ℝ≥0) (_ : Ω) => (t : ℝ) := fun _ =>
      stronglyMeasurable_const
    have h := (isStronglyProgressive_of_rightContinuous h0
      fun _ _ => NNReal.continuous_coe.continuousWithinAt).stronglyAdapted_stoppedProcess
        (hSst m)
    rwa [stoppedProcess_coe] at h
  have hcongr : ∀ (Y Y' : ℝ≥0 → Ω → ℝ), Martingale Y 𝓖 P → StronglyAdapted 𝓖 Y' →
      (∀ t, Y t =ᵐ[P] Y' t) → Martingale Y' 𝓖 P := fun Y Y' hY ha he =>
    ⟨ha, fun i j hij => (condExp_congr_ae (he j).symm).trans ((hY.2 i j hij).trans (he i))⟩
  have hQ' : ∀ m, Martingale (fun t ω => N' m t ω ^ 2 - κ * ((min t (S m ω) : ℝ≥0) : ℝ)) 𝓖 P := by
    intro m
    refine hcongr _ _ (hZ' m) (fun t =>
      (((hN' m).stronglyAdapted t).pow 2).sub ((hclock m t).const_mul κ)) fun t => ?_
    filter_upwards [hHae] with ω h
    show H.indicator (Zm m (min t (S m ω))) ω =
      X m (min t (S m ω)) ω ^ 2 - κ * ((min t (S m ω) : ℝ≥0) : ℝ)
    rw [indicator_of_mem h, hXon m _ ω h]
    show Nm m (min t (S m ω)) ω ^ 2 - κ * ((min (min t (S m ω)) (τ m ω) : ℝ≥0) : ℝ) = _
    rw [min_eq_left ((min_le_right _ _).trans (hSτ m ω))]
  have hN'0 : ∀ m ω, N' m 0 ω = 0 := fun m ω => by
    show X m (min 0 (S m ω)) ω = 0
    rw [min_eq_left (show (0 : ℝ≥0) ≤ S m ω from bot_le), hX0]
  have hcons : ∀ ω (n m : ℕ), n ≤ m → ∀ t ≤ S n ω, N' m t ω = N' n t ω := by
    intro ω n m hnm t ht
    show X m (min t (S m ω)) ω = X n (min t (S n ω)) ω
    rw [min_eq_left (ht.trans (hSm ω hnm)), min_eq_left ht]
    exact hXcons n m hnm ω t (ht.trans (hSτ n ω))
  obtain ⟨M, hMc, hMa, hMN⟩ := exists_continuous_limit_of_stopped (P := P) (𝓖 := 𝓖) hnull hκ.le
    (S := S) hSst hSm (N := N')
    (fun m ω => (hXc m ω).comp (continuous_id.min continuous_const))
    (C := fun m => (m : ℝ) + 1) (fun m t ω => hXb m ω _ (min_le_right _ _)) hN' hN'0
    (fun m t ω => by simp only [hN'def, min_assoc, min_self]) hQ' (ae_of_all _ hcons)
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    filter_upwards [hMN] with ω h
    rw [h 0 0 bot_le, hN'0]
  set M' : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M 0 ω with hM'def
  have hM'c : ∀ ω, Continuous fun t => M' t ω := fun ω => (hMc ω).sub continuous_const
  have hM'a : StronglyAdapted 𝓖 M' := fun t => (hMa t).sub ((hMa 0).mono (𝓖.mono bot_le))
  have hM's : ∀ m, StronglyAdapted 𝓖 fun t ω => M' (min t (S m ω)) ω := by
    intro m
    have h := (isStronglyProgressive_of_rightContinuous hM'a
      fun ω t => (hM'c ω).continuousWithinAt).stronglyAdapted_stoppedProcess (hSst m)
    rwa [stoppedProcess_coe] at h
  have hMeq : ∀ m t, ∀ᵐ ω ∂P, N' m t ω = M' (min t (S m ω)) ω := by
    intro m t
    filter_upwards [hMN, hM0] with ω h h0
    show N' m t ω = M (min t (S m ω)) ω - M 0 ω
    rw [h0, sub_zero, h m _ (min_le_right _ _)]
    simp only [hN'def, min_assoc, min_self]
  refine ⟨M', S, hM'c, hM'a, fun ω => sub_self _, hSst, hSm,
    fun m => hcongr _ _ (hN' m) (hM's m) (hMeq m), fun m => ?_, ?_⟩
  · refine hcongr _ _ (hQ' m) (fun t =>
      ((hM's m t).pow 2).sub ((hclock m t).const_mul κ)) fun t => ?_
    filter_upwards [hMeq m t] with ω h
    rw [h]
  · filter_upwards [hGae, hHae, hMN, hM0] with ω hG hHω h h0 t ht
    obtain ⟨m₀, hm₀⟩ := (hGQ ω hG).2.2.1 t ht
    have hI : Iic t = Icc 0 t := by
      ext s
      simp
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (hI ▸ hNc ω hG t ht)
    obtain ⟨k, hk⟩ := exists_nat_gt C
    set n : ℕ := max m₀ k with hndef
    have htτ : t ≤ τ n ω := by
      refine le_trans ?_ (hτm ω (le_max_left m₀ k))
      show t ≤ τ m₀ ω
      rw [hτon m₀ ω hG]
      exact hm₀
    have htS : t ≤ S n ω := by
      refine WithTop.coe_le_coe.1 ?_
      rw [hSc n]
      refine le_min (WithTop.coe_le_coe.2 htτ) ?_
      refine (lt_firstNonneg (r := t) (hBc n) fun s hs => ?_).le
      have h1 : |N s ω| ≤ C := by
        rw [← Real.norm_eq_abs]
        exact hC s ⟨bot_le, hs⟩
      have h2 : X n s ω = N s ω := by
        rw [hXon n s ω hHω]
        show N (min s (τ n ω)) ω = N s ω
        rw [min_eq_left (hs.trans htτ)]
      have h3 : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_max_right m₀ k)
      show |X n s ω| - ((n : ℝ) + 1) < 0
      rw [h2]
      linarith
    obtain ⟨-, -, -, hWc, -, -, -, -, -, -, halv, -⟩ := (hGQ ω hG).1
    refine ⟨⟨n, htS⟩,
      (continuousOn_singularDrift_path hWc ht hzsH (halv t ht).2 κ α β).intervalIntegrable_of_Icc
        t.coe_nonneg, ?_⟩
    show M t ω - M 0 ω = N t ω
    rw [h0, sub_zero, h n t htS]
    show X n (min t (S n ω)) ω = N t ω
    rw [min_eq_left htS, hXon n t ω hHω]
    show N (min t (τ n ω)) ω = N t ω
    rw [min_eq_left htτ]

/-- `singular_drive_equation`, proved. -/
theorem singular_drive_equation_holds (k α β x θ : ℝ) (z : ℂ) (hk : flowing k) (hz : 0 < z.im)
    (b : Steps) (_hb : b.valid)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (_hm : Measurable h) (_hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (hd : SingularDrive k α β b x θ z P h η ζ W VL VR) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (pr : Ω' → Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω'›) (B : ℝ≥0 → Ω' → ℝ),
      MeasurePreserving pr P' P ∧ InteractingSLE.IsFilteredBrownianReal 𝓕 B P' ∧
      InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => W t (pr ω)) ∧
      (∀ i, InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => VL i t (pr ω))) ∧
      (∀ i, InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => VR i t (pr ω))) ∧
      ∀ᵐ ω ∂P', ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ (pr ω) →
        IntervalIntegrable (fun s : ℝ => singularDrift k α β
            (fun r : ℝ => W r.toNNReal (pr ω)) s (z - x)) volume 0 t ∧
        W t (pr ω) = Real.sqrt k * B t ω
          + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoL k b.value b.changes x θ i /
              (W s.toNNReal (pr ω) - VL i s.toNNReal (pr ω)))
          + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoR k b.value b.changes x θ i /
              (W s.toNNReal (pr ω) - VR i s.toNNReal (pr ω)))
          + ∫ s in (0 : ℝ)..t, singularDrift k α β (fun r : ℝ => W r.toNNReal (pr ω)) s (z - x) := by
  have hκ : 0 < k := hk.1
  unfold SingularDrive at hd
  dsimp only at hd
  obtain ⟨h', -, hh', hae, hX, hcf⟩ := hd
  set xL := InteractingSLE.flowLineXL b.value b.changes x with hxL
  set xR := InteractingSLE.flowLineXR b.value b.changes x with hxR
  set ρL := InteractingSLE.flowLineRhoL k b.value b.changes x θ with hρL
  set ρR := InteractingSLE.flowLineRhoR k b.value b.changes x θ with hρR
  have hzs : 0 < (z - (x : ℂ)).im := by simpa using hz
  have hpath : ∀ᵐ ω ∂P, SingularPath xL xR ρL ρR (z - x) (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (ζ ω) := hae.mono fun ω h => h.1
  obtain ⟨M, S, hMc, hMa, hM0, hS, hmono, h1, h2, hex⟩ :=
    exists_singular_martingale (P := P) (κ := k) (α := α) (β := β) (ρL := ρL) (ρR := ρR) hκ hzs
      hh' hX hpath (fun τ hτ hτζ φ =>
        (hcf τ hτ hτζ).2 (fun ω => meanAt k ρL ρR W VL VR ω ((τ ω).untopD 0))
          (fun ω => isBoundedHarmonicExtension_meanAt ω _) φ)
  obtain ⟨P₀, hP₀, 𝓦, B, hB, -, hBM⟩ := exists_brownian_of_stopped hκ hMc hMa hM0 hS hmono h1 h2
  refine ⟨Ω × (ℕ → ℝ), inferInstance, P.prod P₀, inferInstance, Prod.fst,
    WholeField.prodFiltration (drivingFiltration P hX) 𝓦, B, measurePreserving_fst, hB,
    adaptedBefore_prod_fst 𝓦 (adaptedBefore_mono (le_usualAugmentation _ P)
      (adaptedBefore_killedDriving_W hX)),
    fun i => adaptedBefore_prod_fst 𝓦 (adaptedBefore_mono (le_usualAugmentation _ P)
      (adaptedBefore_killedDriving_VL hX i)),
    fun i => adaptedBefore_prod_fst 𝓦 (adaptedBefore_mono (le_usualAugmentation _ P)
      (adaptedBefore_killedDriving_VR hX i)), ?_⟩
  filter_upwards [(measurePreserving_fst (μ := P) (ν := P₀)).quasiMeasurePreserving.ae
    (hex.and hpath)] with p hp t ht
  obtain ⟨⟨n, hn⟩, hint, hMt⟩ := hp.1 t ht
  refine ⟨hint, ?_⟩
  have hB' : Real.sqrt k * B t p = M t p.1 := by
    rw [hBM p t n hn]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.2 hκ).ne'
  obtain ⟨hW0, hL0, hR0, -, -, -, -, heq, -⟩ := hp.2
  have eW : W 0 p.1 = 0 := hW0
  have hkey : ∀ (r v0 : ℝ) (V : ℝ≥0 → ℝ),
      V t = v0 + ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal p.1) →
      V 0 = v0 →
      1 / 2 * (r * (V t - V 0)) =
        -∫ s in (0 : ℝ)..t, r / (W s.toNNReal p.1 - V s.toNNReal) := by
    intro r v0 V hV hV0
    have e : (fun s : ℝ => r / (W s.toNNReal p.1 - V s.toNNReal)) =
        fun s : ℝ => -(r / 2) * (2 / (V s.toNNReal - W s.toNNReal p.1)) := by
      funext s
      rw [← neg_sub (W s.toNNReal p.1) (V s.toNNReal), div_neg]
      ring
    rw [e, intervalIntegral.integral_const_mul, hV0, hV]
    ring
  have hL : ∀ i, 1 / 2 * (ρL i * (VL i t p.1 - VL i 0 p.1)) =
      -∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal p.1 - VL i s.toNNReal p.1) := fun i =>
    hkey (ρL i) (xL i) (fun s => VL i s p.1) ((heq t ht).1 i).2 (hL0 i)
  have hR : ∀ i, 1 / 2 * (ρR i * (VR i t p.1 - VR i 0 p.1)) =
      -∫ s in (0 : ℝ)..t, ρR i / (W s.toNNReal p.1 - VR i s.toNNReal p.1) := fun i =>
    hkey (ρR i) (xR i) (fun s => VR i s p.1) ((heq t ht).2 i).2 (hR0 i)
  have hmart : MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) t p.1 =
      W t p.1 - (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal p.1 - VL i s.toNNReal p.1))
        - ∑ i, ∫ s in (0 : ℝ)..t, ρR i / (W s.toNNReal p.1 - VR i s.toNNReal p.1) := by
    unfold MartChar.martProc MartChar.martValue
    rw [eW, sub_zero, Finset.mul_sum, Fintype.sum_sum_type]
    simp only [MartChar.jointρ, MartChar.jointV, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_congr rfl fun i _ => hR i,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    ring
  have hMt' : M t p.1 = MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) t p.1 -
      ∫ s in (0 : ℝ)..t, singularDrift k α β (fun r : ℝ => W r.toNNReal p.1) s (z - x) := hMt
  rw [hB', hMt', hmart]
  ring

end IGBlueprint.PrintedIV
