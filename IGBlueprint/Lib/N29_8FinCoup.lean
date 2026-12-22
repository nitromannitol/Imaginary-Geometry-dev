import IGBlueprint.Lib.N29_8FinGlob
import IGBlueprint.Lib.N29_4Fin
import IGBlueprint.Lib.N24_1FinExt
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N4_6Kernel
import InteractingSLE.Spec.Restart.DomainMarkovLocMain
import InteractingSLE.Spec.Sec7.LocalExtA2Brackets

/-!
# Node 29.8: the observed path and its field are the coupling

`Fib.coupling`: the path in its capacity clock and its field form the optional hull coupling.
`Fib.stage`: the joint law is `coupled`, and the path collapses onto the stage.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.MartChar
open InteractingSLE.Restart.DomainMarkov
open SupercriticalConformalCovariance.GM24 (smoothDist)
open QuantumZipper (fwdHull fwdMap logDerivFwd)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {f : Ω → HField} {q : ℝ} {w : Word} {W : Ω → ℝ≥0 → ℝ} {M : ℚ → Ω → HField}
  {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ}

theorem Qp_zero {F : Filtration ℝ≥0 mΩ} (hG : Glob P F (pth I Z) q w (bR q w) G Wb) (ω : Ω) :
    Qp (pth I Z) G Wb 0 ω = 0 := by
  by_cases hω : ω ∈ G
  · have := hG.Qp_cap hω hG.flatW 0
    rw [cap_zero (hG.core.val ω hω), hG.core.W0 hω] at this; exact this
  · simp [Qp, hω]

theorem mean_uniq {nL nR : ℕ} {ρL vL : Fin nL → ℝ} {ρR vR : Fin nR → ℝ} {u v : ℂ → ℝ}
    (hu : IsBoundedHarmonicExtension (forceBoundaryData q ρL ρR vL vR) (forceJumpSet vL vR) u)
    (hv : IsBoundedHarmonicExtension (forceBoundaryData q ρL ρR vL vR) (forceJumpSet vL vR) v) :
    EqOn u v QuantumZipper.H := by
  obtain ⟨m, -, hm⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData q ρL ρR vL vR
  exact (hm u hu).trans (hm v hv).symm

section
variable (h : Fib P J I Z f q w (bR q w) W M) (hw : w.legal)
  (hG : Glob P (obsF h.obs) (pth I Z) q w (bR q w) G Wb) (hWe : ∀ ω ∈ G, Wb ω = W ω)
include h hw hG hWe

/-- **The projection identities at rational capacities.** -/
theorem members [IsProbabilityMeasure P]
    (hX : IsMeasurableKilledDriving (Qp (pth I Z) G Wb) (geomL (Qp (pth I Z) G Wb) w.xL)
      (geomR (Qp (pth I Z) G Wb) w.xR) fun _ => ⊤) {c : HField} (hc : IsHarmonicDistOn c QuantumZipper.H) :
    HasRatMembers P (killedDrivingFiltration hX) (Qp (pth I Z) G Wb) (fun _ => ⊤) fun ω => f ω - c := by
  intro r s hrs F hFH
  have hF := obs_rc h.obs
  have hWc := wb_cont h hWe
  have hQa := hG.Qa hWc hw hF
  have hQc := hG.Qc hWc hw
  have hS : MeasurableSet[hG.Fc hF (s : ℝ≥0)] (safeEv (Qp (pth I Z) G Wb) (fun _ => ⊤) F (s : ℝ≥0)) :=
    Sec5.CfResume.measurableSet_safeEv_of_adaptedBefore (Coupling.MartMeans.adaptedBefore_top_of_stronglyAdapted hQa)
      (fun ω => (hQc ω).continuousOn) (Qp_zero hG) _ hFH
  have hSm := (hG.Fc hF).le _ _ hS
  refine ⟨_, hSm, EventuallyEq.rfl, fun D hD => ?_⟩
  have hVH : (ballsOpen F : Set ℂ) ⊆ QuantumZipper.H := (ballsU_subset_ballsK F).trans hFH
  have hle : nullAugmented (killedDrivingFiltration hX) P (s : ℝ≥0) ≤ hG.Fc hF (s : ℝ≥0) := by
    rw [nullAugmented_apply]
    exact sup_le (kill_le hG hF hw hWc hX _) (MeasurableSpace.generateFrom_le fun s hs =>
      null_Fc hG hF (fun s hs h0 u => obs_null h.obs hs h0 u) _ hs.1 hs.2)
  have hD' : MeasurableSet[hG.Fc hF (s : ℝ≥0)] D :=
    hle _ (usualAugmentation_le_nullAugmented (killedDrivingFiltration hX) (by exact_mod_cast hrs) _ hD)
  set S := safeEv (Qp (pth I Z) G Wb) (fun _ => ⊤) F (s : ℝ≥0) with hSd
  have hA : MeasurableSet[hG.Fc hF (s : ℝ≥0)] (D ∩ S ∩ G) := (hD'.inter hS).inter (hG.GmF hF _)
  have hAm := (hG.Fc hF).le _ _ hA
  have hae : (D ∩ S ∩ G : Set Ω) =ᵐ[P] (D ∩ S : Set Ω) := by
    filter_upwards [hG.core.ae] with ω hω
    exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
  rw [← Measure.restrict_congr_set hae]
  have e1 : (fun ω => f ω - c) = (fun x : HField => x - c) ∘ f := rfl
  rw [e1, ← Measure.map_map (measurable_sub_distOnConst c) h.fm]
  refine IsProjIndepMeasure.map_sub hVH (fun g Ξ => ?_) hc
  rw [integral_map h.fm.aemeasurable (GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply _)).aestronglyMeasurable,
    integral_map h.fm.aemeasurable (GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply _)).aestronglyMeasurable]
  simp only [cis_eq]
  exact h.proj_atN (null_eq h.obs) (hG.core.Rh_st hF hG.ends _) hA (isCompact_ballsK F) (ballsU_subset_ballsK F)
    hFH g Ξ fun ω hω => by
      rw [ext_Rh h hG hWe hω.2 _]
      exact fun z hz => ⟨hFH hz, disjoint_left.1 hω.1.2.2 hz⟩

/-- **The path in its capacity clock is coupled with the field.** -/
theorem coupling [IsProbabilityMeasure P] (hq : 0 < q) (hh : GFF P f (w.mean q)) :
    IsOptionalHullCoupling q w.xL w.xR w.ρL w.ρR P (hG.Fc (obs_rc h.obs)) (Qp (pth I Z) G Wb)
      (geomL (Qp (pth I Z) G Wb) w.xL) (geomR (Qp (pth I Z) G Wb) w.xR) (Bm (pth I Z) q w G Wb) (fun _ => ⊤) f := by
  have hF := obs_rc h.obs
  have hWc := wb_cont h hWe
  have hE := hG.evol hWc hw hq hF
  have hu₀ := N2_2Integrand.mean_ext w q
  have hsm : IsHarmonicDistOn (smoothDist upperHalfPlaneOpens (w.mean q)) QuantumZipper.H :=
    WholeField.isHarmonicDistOn_smoothDist hu₀.1
  have hXg := isZeroBoundaryGFF_sub_smoothDist hh.2.1 (N2_2Integrand.continuousOn_mean w q) hh.2.2
  refine isOptionalHullCoupling_of_dyadic hE hh.2.1 (fun u hu => ?_)
    (LocalExt.bheProc q w.ρL w.ρR _ _ _) (fun ω s => LocalExt.isBoundedHarmonicExtension_bheProc q w.ρL w.ρR ω s)
    (fun hX => dyadic h hw hG hWe (fun ω s => LocalExt.isBoundedHarmonicExtension_bheProc q w.ρL w.ρR ω s) hX)
    fun hX τ hτ hτζ => ?_
  · have e : ∀ φ : HTest, ∫ z, u z * φ z = ∫ z, w.mean q z * φ z := N7_1F.integral_congr_H (mean_uniq hu hu₀)
    simp only [e]
    exact hh.2.2
  · have hloc := isLocalSet_hull_of_members hXg (adaptedBefore_killedDriving_W hX)
      (ae_of_all _ fun ω => ⟨(hG.Qc hWc hw ω).continuousOn, Qp_zero hG ω⟩) (members h hw hG hWe hX hsm) hτ hτζ
    have h2 := IsLocalSet.add_dist hloc hsm
    have e : (fun ω => f ω - smoothDist upperHalfPlaneOpens (w.mean q) +
      smoothDist upperHalfPlaneOpens (w.mean q)) = f := funext fun ω => sub_add_cancel _ _
    rwa [e] at h2

end

/-- **The observed path is the coupled stage of its field.** -/
theorem Fib.stage [IsProbabilityMeasure P] (h : Fib P J I Z f q w (bR q w) W M) (hw : w.legal) (hq : 0 < q)
    (hh : GFF P f (w.mean q)) : ∃ Y : Ω → Stage, HasLawOn P (fun ω => (Y ω, f ω)) (coupled q w) ∧
      ∀ᵐ ω ∂P, (pth I Z ω).collapse (Y ω) ∧ (Y ω).generated := by
  obtain ⟨G, Wb, hG, hWe⟩ := h.glob hw hq hh
  have hC := coupling h hw hG hWe hq hh
  have hWc := wb_cont h hWe
  have hQc := hG.Qc hWc hw
  refine ⟨N2_3KK.stageOfC w (Qp (pth I Z) G Wb) (geomL (Qp (pth I Z) G Wb) w.xL) (geomR (Qp (pth I Z) G Wb) w.xR)
    fun _ => ⊤, ⟨((N4_6.measurable_stageOfC hC).prodMk h.fm).aemeasurable,
      N2_3.isCoupledLaw_unique hq hw.1 (N2_3KK.isCoupledLaw_of_coupling hq hw.1 hC) (N37_3.coupled_spec hq hw.1)⟩, ?_⟩
  filter_upwards [hG.core.ae, N24_1Fin.ae_stageOfC hq hw.1 hC] with ω hω ⟨hgen, hlife, hc, h0, hYW⟩
  have ha := hG.core.val ω hω
  have hYQ := fun t : ℝ≥0 => hYW t ENNReal.coe_lt_top
  have hK : ∀ t, Kf (pth I Z ω) t = QuantumZipper.fwdHull (fun r : ℝ => (N2_3KK.stageOfC w (Qp (pth I Z) G Wb)
      (geomL (Qp (pth I Z) G Wb) w.xL) (geomR (Qp (pth I Z) G Wb) w.xR) (fun _ => ⊤) ω).W r.toNNReal)
        ((pth I Z ω).cap t) := fun t => by
    rw [(hG.drv hω hWc t).hullE t le_rfl]
    congr 1
    funext r
    rw [hYQ]; rfl
  refine ⟨⟨hlife, ?_, fun t => ?_, fun t ht => ?_⟩, hgen⟩
  · refine tendsto_atTop_atTop_of_monotone (fun _ _ h => cap_mono ha h) fun u => ?_
    obtain ⟨t, h2⟩ := hG.ends.2 ω hω u
    exact ⟨t, (h2.resolve_right (notMem_empty _)).le⟩
  · rw [ext_eq ha, hK t]; rfl
  · refine tip_active ha hc h0 hK ?_ ht
    rw [← hlife]; exact hgen.1

end IGBlueprint.Lib.N29_8Fin
