import IGBlueprint.Lib.PrintedR4AQFacts
import IGBlueprint.Lib.PrintedR4ALift
import IGBlueprint.Lib.PrintedR4AChain4
import InteractingSLE.Spec.Coupling.Assembly11BProvider
import InteractingSLE.Spec.Coupling.ResampleBridge

/-!
# The field coupled with the limit drive

The construction of the coupling applied to the drive under the limit law: a zero boundary field
on a product space, sampled along a countable family of stops which exhausts the complement of the
hull, and local for that family.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology Metric InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Coupling InteractingSLE.Exist QuantumZipper LQGMetric ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

open SupercriticalConformalCovariance.GM24 (smoothDist)

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {Br : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {κ α β : ℝ} {z : ℂ} {a : ℝ≥0} {B : ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ}
  {T : ℕ → Ω → ℝ≥0} {e : ℕ → Win z a}
  {Q : Measure (SkelObs (DState nL nR))} {Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR)}
  {c : ℕ → SkelObs (DState nL nR) → ℝ≥0} {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)}

/-- At time zero nothing is swallowed, for a driver which is continuous before a positive
lifetime. -/
theorem disjoint_fwdHull_zero {w : ℝ≥0 → ℝ} {ζ₀ : ℝ≥0∞}
    (hw : ContinuousOn w {t : ℝ≥0 | (t : ℝ≥0∞) < ζ₀}) (hζ : 0 < ζ₀) {S : Set ℂ} (hS : S ⊆ H) :
    Disjoint S (fwdHull (fun s : ℝ => w s.toNNReal) 0) := by
  obtain ⟨ε, hε0, hεζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hζ
  have hε : 0 < ε := by exact_mod_cast hε0
  have hcont : Continuous (fun s : ℝ => w (Min.min s.toNNReal ε)) :=
    hw.comp_continuous (continuous_real_toNNReal.min continuous_const) fun s =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) hεζ
  have heq : EqOn (fun s : ℝ => w (Min.min s.toNNReal ε)) (fun s : ℝ => w s.toNNReal)
      (Icc 0 (ε : ℝ)) := fun s hs => by
    simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  have hhull := InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt (t := 0) (t' := (ε : ℝ))
    le_rfl (by exact_mod_cast hε) heq
  rw [← hhull]
  refine disjoint_left.2 fun y hyS hy => ?_
  have hyH : 0 < y.im := hS hyS
  obtain ⟨S₀, hS₀, u, hu⟩ := QuantumZipper.exists_isForwardSol_small hcont hyH
  exact ((FwdHolo.mem_compl_fwdHull_iff le_rfl).2 ⟨hyH, S₀, hS₀, u, hu⟩).2 hy

/-- The stopping times of the limit levels announce the lifetime. -/
theorem isAnnouncing_limit (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n))
    (Q : Measure (SkelObs (DState nL nR)))
    (hlt : ∀ᵐ y ∂Q, ∀ n, (c n y : ℝ≥0∞) < limLife c y) :
    IsAnnouncingSeq (usualAugmentation (qG hZ hc) Q) Q (limLife c)
      (fun n y => (Finset.range (n + 1)).sup fun j => c j y) := by
  refine ⟨fun n s => ?_, fun y n m hnm => ?_, fun n => ?_, ?_⟩
  · have e : {y : SkelObs (DState nL nR) |
          (((Finset.range (n + 1)).sup fun j => c j y : ℝ≥0) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)}
        = ⋂ j ∈ Finset.range (n + 1), {y | c j y ≤ s} := by
      ext y
      simp only [mem_setOf_eq, WithTop.coe_le_coe, Finset.sup_le_iff, mem_iInter]
    rw [e]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => ?_
    have e' : {y : SkelObs (DState nL nR) | c j y ≤ s}
        = {y | (c j y : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} := by
      ext y
      simp only [mem_setOf_eq, WithTop.coe_le_coe]
    rw [e']
    exact Ito.le_usualAugmentation _ _ s _ (isST_c hZ hc j s)
  · exact Finset.sup_mono (Finset.range_mono (by omega))
  · filter_upwards [hlt] with y hy
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
      Finset.nonempty_range_add_one fun j => c j y
    rw [hj]
    exact hy j
  · refine ae_of_all _ fun y t ht => ?_
    obtain ⟨n, hn⟩ := lt_limLife_iff.1 ht
    exact ⟨n, hn.le.trans (Finset.le_sup (f := fun j => c j y)
      (Finset.self_mem_range_succ n))⟩

/-- **What the construction of the coupling uses of the limit drive.** -/
theorem limit_drive_facts
    (hF : CfFacts κ P 𝓕 X ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀))
    (hE : ExtData κ ρL ρR P X VL VR ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀) vL₀ vR₀ B)
    (hD : CfDrive P 𝓕 X VL VR ζ) (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (hz : 0 < z.im)
    (hL : LimitDrive P X VL VR ζ
      (dens κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR))
      (winSeq P X VL VR ζ vL₀ vR₀ T e) z ρL ρR (0, vL₀, vR₀) Q Z c Y)
    (hI : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
      (fun i t => VR i t o) (fun t => Br t o) (ζ o)) :
    CfDrive Q (qG hL.mZ hL.mc) (fun t y => (limPath Z t y).1)
        (fun i t y => (limPath Z t y).2.1 i) (fun i t y => (limPath Z t y).2.2 i) (limLife c) ∧
      CfFacts κ Q (qG hL.mZ hL.mc) (fun t y => (limPath Z t y).1) (limLife c)
        (qU κ α β ρL ρR z Z c) (qU₀ κ α β ρL ρR z vL₀ vR₀) ∧
      (∃ T', IsAnnouncingSeq (usualAugmentation (qG hL.mZ hL.mc) Q) Q (limLife c) T') ∧
      ∀ᵐ y ∂Q, 0 < limLife c y := by
  have hPprob := hF.prob
  have hQprob := hL.prob
  have hdens := dens_zero_ae (α := α) (β := β) (a := a) hF hE hz
  have hlt := hL.ae_lt_limLife hz hdens hI
  exact ⟨⟨adaptedBefore_qG _ _ measurable_fst,
      fun i => adaptedBefore_qG _ _ (g := fun p => p.2.1 i)
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)),
      fun i => adaptedBefore_qG _ _ (g := fun p => p.2.2 i)
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)),
      (hL.cfDrive hz hI).path⟩,
    limit_cfFacts hF hE hD hS hz hL hI, ⟨_, isAnnouncing_limit hL.mZ hL.mc Q hlt⟩,
    hlt.mono fun y hy => lt_of_le_of_lt zero_le' (hy 0)⟩

/-! ### The coupling, for any drive with these facts -/

section Product

variable {W : ℝ≥0 → Ω → ℝ} {u : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ}

/-- A field on the product space, with the drive read off the first coordinate: a zero boundary
field shifted by the initial function, local for a countable family of stops which exhausts the
complement of the hull, and sampled along it. -/
structure ProductCoupling (κ : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (u : Ω → ℝ≥0 → ℂ → ℝ) (u₀ : ℂ → ℝ) (μ : Measure (Ω × DistOn upperHalfPlaneOpens)) :
    Prop where
  prob : IsProbabilityMeasure μ
  fst : μ.map Prod.fst = P
  drive : CfDrive μ (filtrationFst 𝓕 (DistOn upperHalfPlaneOpens)) (fun t p => W t p.1)
    (fun i t p => VL i t p.1) (fun i t p => VR i t p.1) fun p => ζ p.1
  facts : CfFacts κ μ (filtrationFst 𝓕 (DistOn upperHalfPlaneOpens)) (fun t p => W t p.1)
    (fun p => ζ p.1) (fun p => u p.1) u₀
  gff : IsZeroBoundaryGFF upperHalfPlaneOpens
    (fun p : Ω × DistOn upperHalfPlaneOpens => p.2 - smoothDist upperHalfPlaneOpens u₀) μ
  harm : IsHarmonicDistOn (smoothDist upperHalfPlaneOpens u₀) H
  local' : IsFamilyLocal μ (filtrationFst 𝓕 (DistOn upperHalfPlaneOpens)) (fun t p => W t p.1)
    (fun p => ζ p.1) fun p => p.2 - smoothDist upperHalfPlaneOpens u₀
  sampled : ∃ (ι : Type) (_ : Countable ι) (U : ι → Set ℂ)
    (s : ι → Ω × DistOn upperHalfPlaneOpens → ℝ≥0)
    (hs : ∀ i, IsStoppingTime
      (usualAugmentation (filtrationFst 𝓕 (DistOn upperHalfPlaneOpens)) μ)
        fun p => (s i p : WithTop ℝ≥0)),
    (∀ i, ∀ᵐ p ∂μ, (s i p : ℝ≥0∞) < ζ p.1 ∧
      Disjoint (U i) (fwdHull (fun r : ℝ => W r.toNNReal p.1) (s i p))) ∧
    (∀ᵐ p ∂μ, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ p.1 → ∀ K : Set ℂ, IsCompact K → K ⊆ H →
      Disjoint K (fwdHull (fun r : ℝ => W r.toNNReal p.1) t) → ∃ i, K ⊆ U i ∧ t ≤ s i p) ∧
    ∀ i, IsSampledAt κ (fun t p => W t p.1) (fun p => u p.1) μ Prod.snd (U i) (hs i)

theorem exists_productCoupling [StandardBorelSpace Ω] [Nonempty Ω]
    (hD : CfDrive P 𝓕 W VL VR ζ) (hF : CfFacts κ P 𝓕 W ζ u u₀) (hκ : 0 < κ)
    (hann : ∃ T', IsAnnouncingSeq (usualAugmentation 𝓕 P) P ζ T') (hpos : ∀ᵐ ω ∂P, 0 < ζ ω) :
    ∃ μ : Measure (Ω × DistOn upperHalfPlaneOpens),
      ProductCoupling κ P 𝓕 W VL VR ζ u u₀ μ := by
  have hPprob := hF.prob
  have hgen : ∀ t, IsAeGen P id (usualAugmentation 𝓕 P t) :=
    IsAeGen.usualAugmentation fun t => isAeGen_comap.mono (by
      rw [MeasurableSpace.comap_id]
      exact 𝓕.le t)
  obtain ⟨μ, hμ, hμ1, hμ2, ι, hι, U, hUo, s, hs, hUH, hsafe, hexh, hsamp, hproj⟩ :=
    exists_cfCoupling_s hF hκ (G := id) measurable_id hgen (Or.inl hann)
  have h0 : ∀ (ψ : TestOn upperHalfPlaneOpens) (θ : ℝ),
      AEStronglyMeasurable (cfAt κ W u ψ θ fun _ => 0) P := by
    intro ψ θ
    refine hF.meas ψ (τ := fun _ => 0) (isStoppingTime_const _ _) ?_ θ
    filter_upwards [hF.path, hpos] with ω hω hζ
    exact ⟨by simpa using hζ, disjoint_fwdHull_zero hω.1 hζ ψ.tsupport_subset⟩
  have hu₀c : ContinuousOn u₀ H := hF.cont₀
  have hharm : IsHarmonicDistOn (smoothDist upperHalfPlaneOpens u₀) H :=
    ⟨_, hF.harm₀, fun φ _ => smoothDist_apply_eq hu₀c φ⟩
  refine ⟨μ, hμ, hμ1, hD.fst hμ1, CfFacts.fst hμ1 hF h0,
    isZeroBoundaryGFF_sub_smoothDist measurable_snd hu₀c
      (isZBGFFProcess_comp_snd hμ2 (isZBGFFProcess_fieldLaw0 hu₀c)), hharm,
    isFamilyLocal_of_projCoupling U hUo hUH s hs hexh hμ1 hharm hproj,
    ι, hι, U, fun i p => s i p.1, fun i => isStoppingTime_fst hμ1 (hs i), ?_, ?_,
    fun i => isSampledAt_fst hμ1 (hs i) (h := Prod.snd)
      (fun ψ hψ A₀ hA₀ => by
        have hm : AEStronglyMeasurable (cfAt κ W u ψ 1 (s i)) P :=
          hF.meas ψ (hs i) ((hsafe i).mono fun ω h => ⟨h.1, h.2.mono_left hψ⟩) 1
        have e := setIntegral_map (μ := μ) (g := Prod.fst) (f := cfAt κ W u ψ 1 (s i))
          ((hs i).measurableSpace_le _ hA₀) (by rw [hμ1]; exact hm) measurable_fst.aemeasurable
        rw [hμ1] at e
        exact (hsamp i ψ hψ A₀ hA₀).trans e)⟩
  · intro i
    have h := hsafe i
    rw [← hμ1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  · have h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∀ K : Set ℂ, IsCompact K → K ⊆ H →
        Disjoint K (fwdHull (fun r : ℝ => W r.toNNReal ω) t) → ∃ i, K ⊆ U i ∧ t ≤ s i ω := by
      filter_upwards [hexh] with ω hω t ht K hK hKH hdis
      obtain ⟨i, hi1, -, hi3⟩ := hω t ht K hK hKH hdis univ isOpen_univ (subset_univ _)
      exact ⟨i, hi1, hi3⟩
    rw [← hμ1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h

end Product

end IGBlueprint.PrintedIV.R4A
