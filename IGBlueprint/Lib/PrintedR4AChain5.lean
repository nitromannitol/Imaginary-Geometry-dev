import IGBlueprint.Lib.PrintedR4AChain4
import InteractingSLE.Spec.Coupling.Assembly11Tau
import InteractingSLE.Spec.Coupling.Locality11

/-!
The conditional law at the stopping times of the driving filtration and the locality of the hull, for a
drive and force points which need not solve the equation of an integrated evolution. Copied, with the
hypotheses changed, from `InteractingSLE.Spec.Coupling.Assembly11Drv`
(`exists_drivingStopped_measurable`), `Assembly11Tau` (`measurableSpace_driving_le_untopD`,
`condExp_cexp_eq_frozenRHS_of_family`) and `Locality11` (`isLocalSet_hull_of_isFamilyLocal`).
-/

set_option autoImplicit false

noncomputable section

open scoped Classical NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.R4A

open InteractingSLE InteractingSLE.Coupling
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace LQGMetric QuantumZipper
open GFF Ito LocalSets LQGMetric.MarkovZB QuantumZipper.K3 QuantumZipper.Thm11Asm

universe v

/-- The pathwise facts on the drive and the force points which the coupling uses. -/
def CfPath {nL nR : ℕ} (w : ℝ≥0 → ℝ) (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ)
    (ζ : ℝ≥0∞) : Prop :=
  w 0 = 0 ∧ ContinuousOn w {t | (t : ℝ≥0∞) < ζ} ∧
  (∀ i, ContinuousOn (vL i) {t | (t : ℝ≥0∞) < ζ}) ∧
  (∀ i, ContinuousOn (vR i) {t | (t : ℝ≥0∞) < ζ}) ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i, vL i t ≤ w t) ∧
  ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∀ i, w t ≤ vR i t

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {nL nR : ℕ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- An adapted drive with adapted, ordered force points. -/
structure CfDrive (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) : Prop where
  adW : AdaptedBefore 𝓕 ζ W
  adL : ∀ i, AdaptedBefore 𝓕 ζ (VL i)
  adR : ∀ i, AdaptedBefore 𝓕 ζ (VR i)
  path : ∀ᵐ ω ∂P,
    CfPath (fun t => W t ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (ζ ω)

theorem CfDrive.filtration_le (hD : CfDrive P 𝓕 W VL VR ζ)
    (hX : IsMeasurableKilledDriving W VL VR ζ) :
    drivingFiltration P hX ≤ usualAugmentation 𝓕 P :=
  usualAugmentation_mono (killedDrivingFiltration_le hD.adW hD.adL hD.adR hX) P

theorem CfDrive.isStoppingTime_untopD_s (hD : CfDrive P 𝓕 W VL VR ζ)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (drivingFiltration P hX) τ) (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) :
    IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) :=
  isStoppingTime_untopD (fun i => hD.filtration_le hX i _ (hτ i))
    (hτζ.mono fun _ h => ne_top_of_lt_zeta h)

theorem CfDrive.measurableSpace_driving_le_untopD_s (hD : CfDrive P 𝓕 W VL VR ζ)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (drivingFiltration P hX) τ) (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) :
    hτ.measurableSpace ≤ (hD.isStoppingTime_untopD_s hX hτ hτζ).measurableSpace := by
  have hτf : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτζ.mono fun _ h => ne_top_of_lt_zeta h
  have hτ'𝓓 : IsStoppingTime (drivingFiltration P hX)
      fun ω => (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) :=
    isStoppingTime_untopD (𝓕 := killedDrivingFiltration hX) hτ hτf
  have hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 →
      MeasurableSet[drivingFiltration P hX 0] s := fun s hs h0 =>
    measurableSet_usualAugmentation_of_null (𝓕 := killedDrivingFiltration hX) hs h0 0
  rw [measurableSpace_untopD_eq hnull hτ hτf hτ'𝓓]
  exact measurableSpace_le_of_filtration_le (hD.filtration_le hX) hτ'𝓓 _

theorem exists_drivingStopped_measurable_s {κ : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hD : CfDrive P 𝓕 W VL VR ζ)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (ψ : LQGMetric.TestOn upperHalfPlaneOpens)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (drivingFiltration P hX) τ)
    (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) (u : Ω → ℂ → ℝ)
    (hu : ∀ ω, IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
      (forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)) (u ω)) :
    ∃ E' : Set Ω, MeasurableSet[hτ.measurableSpace] E' ∧
      E' ⊆ {ω | Disjoint (tsupport ψ)
        (fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0))} ∧
      (∀ᵐ ω ∂P, Disjoint (tsupport ψ)
        (fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)) → ω ∈ E') ∧
      (∀ ω ∈ E', ∀ v : ℂ → ℝ, IsBoundedHarmonicExtension
        (forceBoundaryData κ ρL ρR (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
          (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
        (forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
          (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)) v →
        ∫ z, couplingMean κ (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) v z * ψ z =
          ∫ z, couplingMean κ (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u ω) z * ψ z) ∧
      (∀ ω ∈ E', ContinuousOn (rpath (W · ω)) (Icc 0 (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ∧ W 0 ω = 0 ∧
        ∀ z ∈ tsupport ψ, ∃ v, IsForwardSol (rpath (W · ω)) z (((τ ω).untopD 0 : ℝ≥0) : ℝ) v) ∧
      StronglyMeasurable[hτ.measurableSpace]
        (E'.indicator (frozenRHS κ W u ψ fun ω => (τ ω).untopD 0)) := by
  set 𝓗 := killedDrivingFiltration hX with h𝓗
  set 𝓓 := drivingFiltration P hX with h𝓓
  have h𝓓u : 𝓓 = usualAugmentation 𝓗 P := rfl
  set τ' : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0 with hτ'def
  have hτf : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτζ.mono fun _ h => ne_top_of_lt_zeta h
  have hτ' : IsStoppingTime 𝓓 fun ω => (τ' ω : WithTop ℝ≥0) := isStoppingTime_untopD (𝓕 := 𝓗) hτ hτf
  have hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[𝓓 0] s := fun s hs h0 =>
    measurableSet_usualAugmentation_of_null (𝓕 := 𝓗) hs h0 0
  have hσeq : hτ.measurableSpace = hτ'.measurableSpace := measurableSpace_untopD_eq hnull hτ hτf hτ'
  have hWa : AdaptedBefore 𝓓 ζ W :=
    adaptedBefore_mono (le_usualAugmentation 𝓗 P) (adaptedBefore_killedDriving_W hX)
  have hVLa : ∀ i, AdaptedBefore 𝓓 ζ (VL i) := fun i =>
    adaptedBefore_mono (le_usualAugmentation 𝓗 P) (adaptedBefore_killedDriving_VL hX i)
  have hVRa : ∀ i, AdaptedBefore 𝓓 ζ (VR i) := fun i =>
    adaptedBefore_mono (le_usualAugmentation 𝓗 P) (adaptedBefore_killedDriving_VR hX i)
  have hpath := hD.path
  have hpath' : ∀ᵐ ω ∂P, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} ∧ W 0 ω = 0 := by
    filter_upwards [hpath] with ω hP using ⟨hP.2.1, hP.1⟩
  -- the support of `ψ`
  set K : Set ℂ := tsupport ψ with hKdef
  have hKH : K ⊆ H := tsupport_subset_H ψ
  have hK : IsCompact K := ψ.hasCompactSupport.isCompact
  obtain ⟨m, hm, hKm⟩ := exists_pos_le_im_of_isCompact hK hKH
  -- the truncations `τ ∧ n` and the safe stops below them
  set σ₀ : ℕ → Ω → ℝ≥0 := fun n ω => min (τ' ω) n with hσ₀_def
  have hσ₀ : ∀ n : ℕ, IsStoppingTime 𝓓 fun ω => (σ₀ n ω : WithTop ℝ≥0) := fun n => by
    have h := hτ'.min_const (n : ℝ≥0)
    convert h using 2 with ω
    simp only [hσ₀_def, WithTop.coe_min]
  have hσ₀m : ∀ ω, Monotone fun n => σ₀ n ω := fun ω n n' h =>
    min_le_min le_rfl (by exact_mod_cast h)
  have hσ₀ζ : ∀ n, ∀ᵐ ω ∂P, (σ₀ n ω : ℝ≥0∞) < ζ ω := fun n => by
    filter_upwards [hτζ] with ω h
    exact lt_of_le_of_lt (by exact_mod_cast min_le_left _ _) (coe_untopD_lt_zeta h)
  obtain ⟨ρ, hρst, hρle, hρmono, hρsafe, hρex⟩ := exists_safeSeq_of_adapted (𝓗 := 𝓗) (P := P)
    (adaptedBefore_killedDriving_W hX) hpath' hK hKH hm hKm hσ₀ hσ₀m hσ₀ζ
  -- the good event
  set good : Ω → Prop := fun ω => CfPath (fun t => W t ω)
      (fun i t => VL i t ω) (fun i t => VR i t ω) (ζ ω) ∧
    ((τ' ω : ℝ≥0∞) < ζ ω) ∧
    (∀ n : ℕ, IsSafeAt K (m / ((n : ℝ) + 1)) n (σ₀ n ω) (ζ ω) (W · ω) (ρ n ω)) ∧
    ∀ (j : ℕ) (t : ℝ≥0), t ≤ σ₀ j ω →
      (∀ z ∈ K, ∃ u, IsForwardSol (rpath (W · ω)) z t u) → ∀ᶠ n in atTop, t ≤ ρ n ω with hgood
  have hae : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [hpath, hτζ, ae_all_iff.2 hρsafe, hρex] with ω h1 h2 h3 h4
    exact ⟨h1, coe_untopD_lt_zeta h2, h3, h4⟩
  obtain ⟨G, hGm, hGc, hGgood⟩ : ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ = 0 ∧ ∀ ω ∈ G, good ω := by
    refine ⟨(toMeasurable P {ω | ¬ good ω})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_,
      fun ω hω => ?_⟩
    · rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hae
    · by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hG0 : MeasurableSet[𝓓 0] G := by
    have := (hnull _ hGm.compl hGc).compl
    rwa [compl_compl] at this
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hGc
  have hGw : ∀ ω ∈ G, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := fun ω hω =>
    (hGgood ω hω).1.2.1
  have hGv : ∀ ω ∈ G, (∀ i, ContinuousOn (fun t => VL i t ω) {t | (t : ℝ≥0∞) < ζ ω}) ∧
      ∀ i, ContinuousOn (fun t => VR i t ω) {t | (t : ℝ≥0∞) < ζ ω} := fun ω hω =>
    ⟨(hGgood ω hω).1.2.2.1, (hGgood ω hω).1.2.2.2.1⟩
  have hδ : ∀ n : ℕ, 0 < m / ((n : ℝ) + 1) := fun n => by positivity
  have hψc : Continuous (ψ : ℂ → ℝ) := ψ.continuous
  -- the stopped pairs
  have hY : ∀ n : ℕ, Measurable[(hρst n).measurableSpace] fun ω => if ω ∈ G then
      ((∫ z, meanCan κ ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (ρ n ω) z * ψ z),
        loewnerGreenEnergy (rpath (W · ω)) (ρ n ω) ψ) else ((0 : ℝ), (0 : ℝ)) := fun n =>
    measurable_stoppedPair hWa hVLa hVRa hGw hGv hG0 hψc ψ.hasCompactSupport hKH (hδ n) (hρst n)
      fun ω hω => (hGgood ω hω).2.2.1 n
  have hle : ∀ n, (hρst n).measurableSpace ≤ hτ'.measurableSpace := fun n =>
    IsStoppingTime.measurableSpace_mono (hρst n) hτ' fun ω =>
      WithTop.coe_le_coe.2 ((hρle n ω).trans (min_le_left _ _))
  -- the events `F n = G ∩ {ρ_n = τ}`
  set F : ℕ → Set Ω := fun n => G ∩ {ω | ρ n ω = τ' ω} with hFdef
  have hGτ : MeasurableSet[hτ'.measurableSpace] G := by
    have h0 := IsStoppingTime.measurableSpace_mono (isStoppingTime_const 𝓓 (0 : ℝ≥0)) hτ'
      (fun ω => WithTop.coe_le_coe.2 (zero_le (a := τ' ω)))
    rw [IsStoppingTime.measurableSpace_const] at h0
    exact h0 _ hG0
  have hF : ∀ n, MeasurableSet[hτ'.measurableSpace] (F n) := fun n => by
    have h := IsStoppingTime.measurableSet_eq_stopping_time hτ' (hρst n)
    have e : {ω | ρ n ω = τ' ω} = {ω | (τ' ω : WithTop ℝ≥0) = (ρ n ω : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq, WithTop.coe_inj, eq_comm]
    rw [hFdef]; simp only
    rw [e]
    exact hGτ.inter h
  have hFmono : ∀ ω n n', n ≤ n' → ω ∈ F n → ω ∈ F n' := fun ω n n' hnn' ⟨hω, heq⟩ =>
    ⟨hω, le_antisymm ((hρle n' ω).trans (min_le_left _ _)) (heq ▸ hρmono ω hnn')⟩
  -- on `F n`, the support is safe at `τ`
  have hsafeτ : ∀ n, ∀ ω ∈ F n,
      IsSafeAt K (m / ((n : ℝ) + 1)) n (σ₀ n ω) (ζ ω) (W · ω) (τ' ω) := fun n ω ⟨hω, heq⟩ => by
    have := (hGgood ω hω).2.2.1 n
    rwa [heq] at this
  have hmeanEq : ∀ n, ∀ ω ∈ F n, ∀ v : ℂ → ℝ, IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR (fun i => VL i (τ' ω) ω - W (τ' ω) ω)
        (fun i => VR i (τ' ω) ω - W (τ' ω) ω))
      (forceJumpSet (fun i => VL i (τ' ω) ω - W (τ' ω) ω) (fun i => VR i (τ' ω) ω - W (τ' ω) ω)) v →
      ∫ z, couplingMean κ (fun s : ℝ => W s.toNNReal ω) (τ' ω : ℝ≥0) v z * ψ z =
        ∫ z, meanCan κ ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (τ' ω) z * ψ z :=
    fun n ω hωF v hv => by
      have hω := hωF.1
      have hP := (hGgood ω hω).1
      have hτζω := (hGgood ω hω).2.1
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ K
      · obtain ⟨-, -, -, -, hvLw, hwvR⟩ := hP
        have h1 : ∀ i, VL i (τ' ω) ω ≤ W (τ' ω) ω := fun i => hvLw (τ' ω) hτζω i
        have h2 : ∀ i, W (τ' ω) ω ≤ VR i (τ' ω) ω := fun i => hwvR (τ' ω) hτζω i
        have := couplingMean_eq_meanCan (κ := κ) (ρL := ρL) (ρR := ρR) (w := (W · ω))
          (vL := fun i t => VL i t ω) (vR := fun i t => VR i t ω) (s := τ' ω) (z := z)
          (hGw ω hω) hKH (hsafeτ n ω hωF) (hδ n) le_rfl hz h1 h2 hv
        dsimp only
        rw [show (fun s : ℝ => W s.toNNReal ω) = rpath (W · ω) from rfl, this]
      · simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨⋃ n, F n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσeq]; exact MeasurableSet.iUnion hF
  · -- inside the avoidance event
    rintro ω ⟨_, ⟨n, rfl⟩, hωF⟩
    have hs := hsafeτ n ω hωF
    have hw := hGw ω hωF.1
    refine Set.disjoint_left.2 fun z hz hzK => ?_
    exact notMem_fwdHull_of_alive hw hs.1 (hKH hz) (hs.2.2.2 z hz).1 hzK
  · -- almost surely equal to it
    filter_upwards [hGae] with ω hω hdis
    obtain ⟨hP, hτζω, -, hexh⟩ := hGgood ω hω
    have halive : ∀ z ∈ K, ∃ u, IsForwardSol (rpath (W · ω)) z (τ' ω) u := fun z hz =>
      exists_isForwardSol_of_mem (τ' ω).coe_nonneg ⟨hKH hz, Set.disjoint_left.1 hdis hz⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, τ' ω ≤ (j : ℝ≥0) := by
      obtain ⟨j, hj⟩ := exists_nat_ge (τ' ω); exact ⟨j, hj⟩
    have hτj : τ' ω ≤ σ₀ j ω := le_min le_rfl hj
    obtain ⟨n, hn⟩ := (hexh j (τ' ω) hτj halive).exists
    exact mem_iUnion.2 ⟨n, hω, le_antisymm ((hρle n ω).trans (min_le_left _ _)) hn⟩
  · -- the mean does not depend on the bounded harmonic extension
    rintro ω ⟨_, ⟨n, rfl⟩, hωF⟩ v hv
    rw [hmeanEq n ω hωF v hv, hmeanEq n ω hωF (u ω) (hu ω)]
  · -- path facts
    rintro ω ⟨_, ⟨n, rfl⟩, hωF⟩
    have hs := hsafeτ n ω hωF
    exact ⟨continuousOn_rpath (hGw ω hωF.1) hs.1, (hGgood ω hωF.1).1.1,
      fun z hz => (hs.2.2.2 z hz).1⟩
  · -- measurability, as a limit of the values at the safe stops
    rw [hσeq]
    set Z : ℕ → Ω → ℂ := fun n => (F n).indicator fun ω => cfPair (if ω ∈ G then
      ((∫ z, meanCan κ ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (ρ n ω) z * ψ z),
        loewnerGreenEnergy (rpath (W · ω)) (ρ n ω) ψ) else ((0 : ℝ), (0 : ℝ))) with hZ
    have hZm : ∀ n, StronglyMeasurable[hτ'.measurableSpace] (Z n) := fun n =>
      (((continuous_cfPair.measurable.comp (hY n)).mono (hle n) le_rfl).stronglyMeasurable).indicator
        (hF n)
    refine stronglyMeasurable_of_tendsto (m := hτ'.measurableSpace) atTop hZm
      (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ ⋃ n, F n
    · obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hω
      rw [indicator_of_mem hω]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hωF := hFmono ω n₀ n hn hn₀
      have hωG : ω ∈ G := hωF.1
      simp only [hZ, indicator_of_mem hωF, hωG, ↓reduceIte, frozenRHS, cfPair]
      rw [hmeanEq n ω hωF (u ω) (hu ω), hωF.2]
      rfl
    · rw [indicator_of_notMem hω]
      have : ∀ n, Z n ω = 0 := fun n => indicator_of_notMem (fun h => hω (mem_iUnion.2 ⟨n, h⟩)) _
      simp only [this]
      exact tendsto_const_nhds

/-- The conditional characteristic function at a stopping time of the driving filtration is any
`𝓕_τ`-measurable function which is the tested mean and energy on an event of `𝓕_τ` which carries the
avoidance event. -/
theorem condExp_cexp_s {κ : ℝ} {u : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ}
    (hD : CfDrive P 𝓕 W VL VR ζ) (hF : CfFacts κ P 𝓕 W ζ u u₀) (hκ : 0 < κ)
    (h : Ω → DistOn upperHalfPlaneOpens) (hh : ∀ ψ, Measurable fun ω => h ω ψ)
    {ι : Type*} [Countable ι] (U : ι → Set ℂ) (s : ι → Ω → ℝ≥0)
    (hs : ∀ i, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s i ω : WithTop ℝ≥0))
    (hsafe : ∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (U i) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω)))
    (hsamp : ∀ i, IsSampledAt κ W u P h (U i) (hs i))
    (hexh : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∀ K : Set ℂ, IsCompact K → K ⊆ H →
      Disjoint K (fwdHull (fun r : ℝ => W r.toNNReal ω) t) → ∃ i, K ⊆ U i ∧ t ≤ s i ω)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (drivingFiltration P hX) τ) (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω)
    (φ : TestOn upperHalfPlaneOpens) (E' : Set Ω) (hE'm : MeasurableSet[hτ.measurableSpace] E')
    (hE'sub : E' ⊆ {ω | Disjoint (tsupport φ)
      (fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0))})
    (hE'ae : ∀ᵐ ω ∂P, Disjoint (tsupport φ)
      (fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)) → ω ∈ E')
    (hE'path : ∀ ω ∈ E', ContinuousOn (rpath (W · ω)) (Icc 0 (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ∧
      W 0 ω = 0 ∧ ∀ z ∈ tsupport φ, ∃ v, IsForwardSol (rpath (W · ω)) z (((τ ω).untopD 0 : ℝ≥0) : ℝ) v)
    (g : Ω → ℂ) (hg : StronglyMeasurable[hτ.measurableSpace] (E'.indicator g))
    (hgE : ∀ ω ∈ E', g ω = cfAt κ W u φ 1 (fun ω => (τ ω).untopD 0) ω) :
    ∀ᵐ ω ∂P, Disjoint (tsupport φ)
        (fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)) →
      condExp hτ.measurableSpace P (fun ω' => Complex.exp (Complex.I * (h ω' φ : ℂ))) ω = g ω := by
  have := hF.prob
  set τ' : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0 with hτ'def
  set f : Ω → ℂ := fun ω => Complex.exp (Complex.I * (h ω φ : ℂ)) with hf
  have hfm : Measurable f :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (hh φ)))
  have hfint : Integrable f P :=
    Integrable.of_bound hfm.aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cexp_I_mul_ofReal _).le)
  have hgb : ∀ ω, ‖E'.indicator g ω‖ ≤ 1 := fun ω => by
    by_cases hω : ω ∈ E'
    · rw [indicator_of_mem hω, hgE ω hω]
      obtain ⟨h1, h2, h3⟩ := hE'path ω hω
      exact norm_cfAt_le_one u 1 φ (r := τ') h1 h2 h3
    · rw [indicator_of_notMem hω, norm_zero]; exact zero_le_one
  have hgint : Integrable (E'.indicator g) P :=
    Integrable.of_bound ((hg.mono hτ.measurableSpace_le).aestronglyMeasurable) 1
      (ae_of_all _ hgb)
  have hE'mΩ : MeasurableSet E' := hτ.measurableSpace_le _ hE'm
  have hτ𝓖 := hD.isStoppingTime_untopD_s hX hτ hτζ
  have hσle := hD.measurableSpace_driving_le_untopD_s hX hτ hτζ
  have key : E'.indicator g =ᵐ[P] condExp hτ.measurableSpace P (E'.indicator f) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le
      (hfint.indicator hE'mΩ) (fun A _ _ => hgint.integrableOn) (fun A hA _ => ?_)
      hg.aestronglyMeasurable
    have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
    rw [setIntegral_indicator hE'mΩ, setIntegral_indicator hE'mΩ]
    have hAE : MeasurableSet[hτ𝓖.measurableSpace] (A ∩ E') :=
      hσle _ (@MeasurableSet.inter Ω hτ.measurableSpace _ _ hA hE'm)
    have hfam := setIntegral_cexp_eq_cfAt_of_family_s hF hκ h hh U s hs hsafe hsamp hexh φ hτ𝓖
      (hτζ.mono fun ω h => coe_untopD_lt_zeta h) hAE (inter_subset_right.trans hE'sub)
    rw [hfam]
    refine setIntegral_congr_fun (hAm.inter hE'mΩ) fun ω hω => ?_
    exact hgE ω hω.2
  have hind := condExp_indicator (m := hτ.measurableSpace) (μ := P) hfint hE'm
  filter_upwards [key, hind, hE'ae] with ω h1 h2 h3 hdis
  have hω : ω ∈ E' := h3 hdis
  have e1 : condExp hτ.measurableSpace P f ω =
      E'.indicator (condExp hτ.measurableSpace P f) ω := (indicator_of_mem hω _).symm
  rw [e1, ← h2, ← h1, indicator_of_mem hω]

variable {κ : ℝ}

theorem isLocalSet_hull_of_isFamilyLocal_s [IsProbabilityMeasure P]
    (hD : CfDrive P 𝓕 W VL VR ζ)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {h : Ω → DistOn upperHalfPlaneOpens}
    (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hfam : IsFamilyLocal P 𝓕 W ζ h)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (drivingFiltration P hX) τ)
    (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) :
    IsLocalSet (fun ω => fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)) h P := by
  obtain ⟨ι, hι, U, s, hs, hUH, hind, hexh⟩ := hfam
  have hpath : ∀ᵐ ω ∂P, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} ∧ W 0 ω = 0 := by
    filter_upwards [hD.path] with ω hP using ⟨hP.2.1, hP.1⟩
  obtain ⟨A, hAm, hAK, hAev⟩ := exists_hittingVersion_hull hX hpath hτ hτζ
  set τ' : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0 with hτ'def
  have hτ𝓖 : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (τ' ω : WithTop ℝ≥0) :=
    hD.isStoppingTime_untopD_s hX hτ hτζ
  have hσle := hD.measurableSpace_driving_le_untopD_s hX hτ hτζ
  have hτζ' : ∀ᵐ ω ∂P, (τ' ω : ℝ≥0∞) < ζ ω := hτζ.mono fun ω h => coe_untopD_lt_zeta h
  have hhm := hh.measurable
  have hAc : ∀ᵐ ω ∂P, A ω ⊆ H ∧ IsOpen (H \ A ω) := by
    filter_upwards [ae_hull_subset_isOpen (hpath.mono fun ω h => h.1) hτζ', hAK] with ω h1 h2
    rw [h2]
    exact h1
  have hnorm1 : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ ≤ 1 := fun x =>
    (Complex.norm_exp_I_mul_ofReal x).le
  have hav : IsAvoidanceLocal A h P := by
    refine isAvoidanceLocal_of_setIntegral_lapTest hh hAm fun V hVH => ?_
    have hV : V ≤ upperHalfPlaneOpens := hVH
    obtain ⟨GV, hGV, hGVd⟩ := exists_markovMap V hVH
    have hdV := hGVd hh
    refine ⟨GV, hGV, hdV, fun f Ψ => ?_⟩
    set E : Set Ω := {ω | Disjoint (A ω) (V : Set ℂ)} with hEdef
    have hEm : MeasurableSet E := hAm (measurableSet_avoid V.isOpen hVH)
    obtain ⟨E', hE'm, hEE'⟩ := hAev V V.isOpen hVH
    have hEτ : MeasurableSet[hτ𝓖.measurableSpace] E :=
      measurableSet_stopped_of_ae_eq hτ𝓖 hEm (hσle _ hE'm) hEE'
    set Kf : Set ℂ := tsupport f.1 with hKf
    have hKfV : Kf ⊆ V := f.2.2.2
    have hKfc : IsCompact Kf := f.2.2.1.isCompact
    set Φ : TestOn upperHalfPlaneOpens := lapTest V f with hΦ
    set c : ℂ := ∫ ω, Complex.exp (Complex.I * (h ω Φ : ℂ)) ∂P with hc_def
    have hQVm : Measurable fun ω => markovCompl GV (h ω) := (measurable_markovCompl hGV).comp hhm
    set b : Ω → ℝ := fun ω => markovCompl GV (h ω) Ψ with hb_def
    have hbm : Measurable b := (measurable_distOn_apply Ψ).comp hQVm
    have hhΦm : Measurable fun ω => h ω Φ := (measurable_distOn_apply Φ).comp hhm
    have hF₂m : Measurable fun ω => Complex.exp (Complex.I * (b ω : ℂ)) := GFF.measurable_exp_I_mul hbm
    have hF₁m : Measurable fun ω => Complex.exp (Complex.I * (h ω Φ : ℂ)) *
        Complex.exp (Complex.I * (b ω : ℂ)) := (GFF.measurable_exp_I_mul hhΦm).mul hF₂m
    have hF₁i : Integrable (fun ω => Complex.exp (Complex.I * (h ω Φ : ℂ)) *
        Complex.exp (Complex.I * (b ω : ℂ))) P :=
      Integrable.of_bound hF₁m.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal, one_mul])
    have hF₂i : Integrable (fun ω => Complex.exp (Complex.I * (b ω : ℂ))) P :=
      Integrable.of_bound hF₂m.aestronglyMeasurable 1 (Eventually.of_forall fun ω => hnorm1 _)
    -- the Dirichlet approximation of the complementary projection
    obtain ⟨g, hg, hgL2⟩ := exists_tendsto_integral_sq_of_isMarkovDecomposition hV hdV Ψ
    set Ξ : ℕ → TestOn upperHalfPlaneOpens := fun n => Ψ - lapTest V (g n) with hΞ
    set a : ℕ → Ω → ℝ := fun n ω => h ω (Ξ n) with ha_def
    have ham : ∀ n, Measurable (a n) := fun n => (measurable_distOn_apply _).comp hhm
    have hab : ∀ n ω, a n ω - b ω = GV (h ω) Ψ - h ω (lapTest V (g n)) := fun n ω => by
      simp only [a, b, hΞ, map_sub, markovCompl, sub_apply]
      ring
    have hmem : ∀ n, MemLp (fun ω => a n ω - b ω) 2 P := fun n => by
      have h1 := memLp_markov_sub_lapTest hV hdV Ψ (g n)
      convert h1 using 1
      funext ω
      exact hab n ω
    have hlim : Tendsto (fun n => ∫ ω, (a n ω - b ω) ^ 2 ∂P) atTop (𝓝 0) := by
      refine hgL2.congr fun n => integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hab n ω]
    set C : ι → Set Ω := fun i =>
      if Kf ⊆ U i ∧ (U i : Set ℂ) ⊆ V then E ∩ {ω | τ' ω ≤ s i ω} else ∅ with hC
    have hCm : ∀ i, MeasurableSet[hτ𝓖.measurableSpace] (C i) := fun i => by
      by_cases hi : Kf ⊆ U i ∧ (U i : Set ℂ) ⊆ V
      · simp only [hC, hi, and_self, ↓reduceIte]
        have h1 := hτ𝓖.measurableSet_le_stopping_time (hs i)
        simp only [WithTop.coe_le_coe] at h1
        exact @MeasurableSet.inter Ω hτ𝓖.measurableSpace _ _ hEτ h1
      · simp only [hC, hi, ↓reduceIte]; exact @MeasurableSet.empty Ω hτ𝓖.measurableSpace
    have hCE : ∀ i, C i ⊆ E := fun i => by
      by_cases hi : Kf ⊆ U i ∧ (U i : Set ℂ) ⊆ V
      · simp only [hC, hi, and_self, ↓reduceIte]; exact inter_subset_left
      · simp only [hC, hi, ↓reduceIte]; exact empty_subset _
    have hEC : ∀ᵐ ω ∂P, ω ∈ E → ∃ i, ω ∈ C i := by
      filter_upwards [hexh, hAK, hτζ'] with ω hω hAω hτω hωE
      have hdis : Disjoint Kf (fwdHull (fun r : ℝ => W r.toNNReal ω) (τ' ω)) := by
        have h1 : Disjoint (A ω) (V : Set ℂ) := hωE
        rw [hAω] at h1
        exact (h1.mono_right hKfV).symm
      obtain ⟨i, hi1, hi2, hi3⟩ := hω (τ' ω) hτω Kf hKfc (hKfV.trans hVH) hdis V V.isOpen hKfV
      refine ⟨i, ?_⟩
      simp only [hC, hi1, hi2, and_self, ↓reduceIte]
      exact ⟨hωE, hi3⟩
    have hpiece : ∀ i D, MeasurableSet[hτ𝓖.measurableSpace] D → D ⊆ C i →
        ∫ ω in D, Complex.exp (Complex.I * (h ω Φ : ℂ)) * Complex.exp (Complex.I * (b ω : ℂ)) ∂P =
          c * ∫ ω in D, Complex.exp (Complex.I * (b ω : ℂ)) ∂P := by
      intro i D hD hDC
      by_cases hi : Kf ⊆ U i ∧ (U i : Set ℂ) ⊆ V
      swap
      · have hD0 : D = ∅ := Set.subset_empty_iff.1 (hDC.trans (by simp only [hC, hi, ↓reduceIte]; rfl))
        simp [hD0]
      have hDC' : D ⊆ E ∩ {ω | τ' ω ≤ s i ω} := by simpa only [hC, hi, and_self, ↓reduceIte] using hDC
      have hDs : MeasurableSet[(hs i).measurableSpace] D :=
        measurableSet_stopped_of_le hτ𝓖 (hs i) hD fun ω hω => WithTop.coe_le_coe.2 (hDC' hω).2
      have hDm : MeasurableSet D := hτ𝓖.measurableSpace_le _ hD
      have hUi : U i ≤ upperHalfPlaneOpens := hUH i
      set f' : zsSub (U i : Set ℂ) := ⟨f.1, ⟨f.2.1, f.2.2.1, hi.1⟩⟩ with hf'
      have hΦ' : Φ = lapTest (U i) f' := by
        ext z
        rw [hΦ, coe_lapTest hV, coe_lapTest hUi]
        rfl
      set r : ℕ → ℝ := fun n => -(1 / 2) * ‖gradFeat (U i : Set ℂ) f'.1‖ ^ 2 -
        ⟪gradFeat (U i : Set ℂ) f'.1, covVec (U i : Set ℂ) (Ξ n)⟫ with hr_def
      -- the member identity along the approximations
      have hmemb : ∀ n, ∫ ω in D, Complex.exp (Complex.I * (h ω Φ : ℂ)) *
          Complex.exp (Complex.I * (a n ω : ℂ)) ∂P =
            Complex.exp ((r n : ℝ) : ℂ) * ∫ ω in D, Complex.exp (Complex.I * (a n ω : ℂ)) ∂P := by
        intro n
        have key := hind i f' (Ξ n) D hDs
        rw [← hΦ'] at key
        rw [← key]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [a, map_add, Complex.ofReal_add, mul_add, Complex.exp_add]
      -- the exponents converge
      have hfV : f'.1 ∈ zeroSpace (U i : Set ℂ) := f'.2
      have hinner : ∀ n, ⟪gradFeat (U i : Set ℂ) f'.1, covVec (U i : Set ℂ) (Ξ n)⟫ =
          ⟪gradFeat (V : Set ℂ) f.1, covVec (V : Set ℂ) Ψ⟫ - ⟪gradFeat (V : Set ℂ) f.1,
            gradFeat (V : Set ℂ) (g n).1⟫ := fun n => by
        rw [hΞ, covVec_sub (U i).isOpen (hUH i), inner_sub_right,
          ← inner_gradFeat_covVec_eq (U i).isOpen V.isOpen hVH hi.2 hfV Ψ,
          ← inner_gradFeat_covVec_eq (U i).isOpen V.isOpen hVH hi.2 hfV (lapTest V (g n)),
          covVec_lapTest hV V.isOpen hVH subset_rfl (g n)]
      have hr : Tendsto r atTop (𝓝 (-(1 / 2) * ‖gradFeat (U i : Set ℂ) f'.1‖ ^ 2)) := by
        have h1 : Tendsto (fun n => ⟪gradFeat (V : Set ℂ) f.1, gradFeat (V : Set ℂ) (g n).1⟫) atTop
            (𝓝 ⟪gradFeat (V : Set ℂ) f.1, covVec (V : Set ℂ) Ψ⟫) :=
          tendsto_const_nhds.inner hg
        have h2 : Tendsto (fun n => ⟪gradFeat (U i : Set ℂ) f'.1, covVec (U i : Set ℂ) (Ξ n)⟫) atTop
            (𝓝 0) := by
          simp_rw [hinner]
          simpa using (tendsto_const_nhds (x := ⟪gradFeat (V : Set ℂ) f.1, covVec (V : Set ℂ) Ψ⟫)).sub h1
        have h3 := (tendsto_const_nhds (x := -(1 / 2) * ‖gradFeat (U i : Set ℂ) f'.1‖ ^ 2)).sub h2
        rw [sub_zero] at h3
        exact h3
      -- the constant `c`
      have hc : c = Complex.exp (((-(1 / 2) * ‖gradFeat (U i : Set ℂ) f'.1‖ ^ 2 : ℝ) : ℂ)) := by
        have key := hind i f' 0 univ (@MeasurableSet.univ _ (hs i).measurableSpace)
        rw [← hΦ', add_zero] at key
        simp only [Measure.restrict_univ] at key
        rw [hc_def, key, covVec_zero _ (U i).isOpen (hUH i), inner_zero_right, sub_zero]
        simp
      -- the limits
      have hZ1 : ∀ ω, ‖D.indicator (fun ω => Complex.exp (Complex.I * (h ω Φ : ℂ))) ω‖ ≤ 1 := fun ω => by
        by_cases hω : ω ∈ D
        · rw [indicator_of_mem hω]; exact hnorm1 _
        · rw [indicator_of_notMem hω, norm_zero]; exact zero_le_one
      have hZ2 : ∀ ω, ‖D.indicator (fun _ => (1 : ℂ)) ω‖ ≤ 1 := fun ω => by
        by_cases hω : ω ∈ D
        · rw [indicator_of_mem hω, norm_one]
        · rw [indicator_of_notMem hω, norm_zero]; exact zero_le_one
      have hZ1m : Measurable (D.indicator fun ω => Complex.exp (Complex.I * (h ω Φ : ℂ))) :=
        (GFF.measurable_exp_I_mul hhΦm).indicator hDm
      have hZ2m : Measurable (D.indicator fun _ => (1 : ℂ)) := measurable_const.indicator hDm
      have e1 : ∀ x : Ω → ℝ, ∫ ω in D, Complex.exp (Complex.I * (h ω Φ : ℂ)) *
          Complex.exp (Complex.I * (x ω : ℂ)) ∂P = ∫ ω, Complex.exp (Complex.I * (x ω : ℂ)) *
            D.indicator (fun ω => Complex.exp (Complex.I * (h ω Φ : ℂ))) ω ∂P := fun x => by
        rw [← setIntegral_eq_integral_indicator_mul hDm]
        exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
      have e2 : ∀ x : Ω → ℝ, ∫ ω in D, Complex.exp (Complex.I * (x ω : ℂ)) ∂P =
          ∫ ω, Complex.exp (Complex.I * (x ω : ℂ)) * D.indicator (fun _ => (1 : ℂ)) ω ∂P := fun x => by
        rw [← setIntegral_eq_integral_indicator_mul hDm]
        exact integral_congr_ae (Eventually.of_forall fun ω => (mul_one _).symm)
      have hL1 := tendsto_integral_cexp_mul_of_tendsto_integral_sq hmem hlim hZ1
        (fun n => ((GFF.measurable_exp_I_mul (ham n)).mul hZ1m).aestronglyMeasurable)
        ((GFF.measurable_exp_I_mul hbm).mul hZ1m).aestronglyMeasurable
      have hL2 := tendsto_integral_cexp_mul_of_tendsto_integral_sq hmem hlim hZ2
        (fun n => ((GFF.measurable_exp_I_mul (ham n)).mul hZ2m).aestronglyMeasurable)
        ((GFF.measurable_exp_I_mul hbm).mul hZ2m).aestronglyMeasurable
      simp_rw [← e1] at hL1
      simp_rw [← e2] at hL2
      have hR := ((Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto _).comp hr
      have hRL := hR.mul hL2
      simp_rw [Function.comp_apply, ← hmemb] at hRL
      rw [hc]
      exact tendsto_nhds_unique hL1 hRL
    exact setIntegral_eq_mul_of_pieces hτ𝓖.measurableSpace_le hF₁i hF₂i c C hCm hCE hEC hpiece
  have hloc : IsLocalSet A h P := ((isLocalSet_tfae hh hAm hAc).out 1 4).1 hav
  exact IsLocalSet.congr_set hloc hAK.symm

end IGBlueprint.PrintedIV.R4A
