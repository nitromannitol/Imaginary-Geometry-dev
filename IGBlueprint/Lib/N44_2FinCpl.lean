import IGBlueprint.Lib.N44_2FinStg
import IGBlueprint.Lib.N15_6

/-!
# Node 44.2, step `EdgeStep`: the path with observed laws is the coupled stage of its field

`Law.stage`: a half path whose field has the prescribed law and projections at countably many dense times collapses onto the stage of the
coupling of this field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.MartChar
open InteractingSLE.Restart.DomainMarkov
open SupercriticalConformalCovariance.GM24 (smoothDist)
open QuantumZipper (fwdHull fwdMap logDerivFwd)
open IGBlueprint.Lib.N29_8Fin (cis_eq bR mean_uniq)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}
  {q : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ}

theorem qp_zero {b : ℝ} {F : Filtration ℝ≥0 mΩ} (hG : Glob P F X q w b G Wb) (ω : Ω) : Qp X G Wb 0 ω = 0 := by
  by_cases hω : ω ∈ G
  · have := hG.Qp_cap hω hG.flatW 0
    rw [cap_zero (hG.core.val ω hω), hG.core.W0 hω] at this; exact this
  · simp [Qp, hω]

section
variable (h : Law P 𝒢 B τ X q w (bR q w) f W) (hp : Prj P 𝒢 B τ X f) (hfm : Measurable f) (hw : w.legal)
  (hG : Glob P (labF h.lab) X q w (bR q w) G Wb) (hWc : ∀ ω ∈ G, Continuous (Wb ω))
  (hWe : ∀ ω ∈ G, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω)
include h hp hfm hw hG hWc

/-- **The projection identities at rational capacities.** -/
theorem members [IsProbabilityMeasure P]
    (hX : IsMeasurableKilledDriving (Qp X G Wb) (geomL (Qp X G Wb) w.xL) (geomR (Qp X G Wb) w.xR) fun _ => ⊤) {c : HField}
    (hc : IsHarmonicDistOn c QuantumZipper.H) :
    HasRatMembers P (killedDrivingFiltration hX) (Qp X G Wb) (fun _ => ⊤) fun ω => f ω - c := by
  intro r s hrs F hFH
  have hF := lab_rc h.lab
  have hQa := hG.Qa hWc hw hF
  have hQc := hG.Qc hWc hw
  have hS : MeasurableSet[hG.Fc hF (s : ℝ≥0)] (safeEv (Qp X G Wb) (fun _ => ⊤) F (s : ℝ≥0)) :=
    Sec5.CfResume.measurableSet_safeEv_of_adaptedBefore (Coupling.MartMeans.adaptedBefore_top_of_stronglyAdapted hQa)
      (fun ω => (hQc ω).continuousOn) (qp_zero hG) _ hFH
  have hSm := (hG.Fc hF).le _ _ hS
  refine ⟨_, hSm, EventuallyEq.rfl, fun D hD => ?_⟩
  have hVH : (ballsOpen F : Set ℂ) ⊆ QuantumZipper.H := (ballsU_subset_ballsK F).trans hFH
  have hle : nullAugmented (killedDrivingFiltration hX) P (s : ℝ≥0) ≤ hG.Fc hF (s : ℝ≥0) := by
    rw [nullAugmented_apply]
    exact sup_le (kill_le h hG hWc hF hw hX _) (MeasurableSpace.generateFrom_le fun s hs => null_Fc h hG hF _ hs.1 hs.2)
  have hD' : MeasurableSet[hG.Fc hF (s : ℝ≥0)] D :=
    hle _ (usualAugmentation_le_nullAugmented (killedDrivingFiltration hX) (by exact_mod_cast hrs) _ hD)
  set S := safeEv (Qp X G Wb) (fun _ => ⊤) F (s : ℝ≥0) with hSd
  have hA : MeasurableSet[hG.Fc hF (s : ℝ≥0)] (D ∩ S ∩ G) := (hD'.inter hS).inter (hG.GmF hF _)
  have hAm := (hG.Fc hF).le _ _ hA
  have hae : (D ∩ S ∩ G : Set Ω) =ᵐ[P] (D ∩ S : Set Ω) := by
    filter_upwards [hG.core.ae] with ω hω
    exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
  rw [← Measure.restrict_congr_set hae]
  have e1 : (fun ω => f ω - c) = (fun x : HField => x - c) ∘ f := rfl
  rw [e1, ← Measure.map_map (measurable_sub_distOnConst c) hfm]
  refine IsProjIndepMeasure.map_sub hVH (fun g Ξ => ?_) hc
  rw [integral_map hfm.aemeasurable (GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply _)).aestronglyMeasurable,
    integral_map hfm.aemeasurable (GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply _)).aestronglyMeasurable]
  simp only [cis_eq]
  exact h.prj_st hG hWc hp (lab_null h.lab) (hG.core.Rh_st hF hG.ends _) hA (isCompact_ballsK F) (ballsU_subset_ballsK F)
    hFH g Ξ fun ω hω => ⟨hω.2, by
      rw [ext_Rh h hG hWc hω.2 _]
      exact fun z hz => ⟨hFH hz, disjoint_left.1 hω.1.2.2 hz⟩⟩

include hWe in
/-- **The path in its capacity clock is coupled with the field.** -/
theorem coupling [IsProbabilityMeasure P] (hq : 0 < q) (hh : GFF P f (w.mean q)) :
    IsOptionalHullCoupling q w.xL w.xR w.ρL w.ρR P (hG.Fc (lab_rc h.lab)) (Qp X G Wb)
      (geomL (Qp X G Wb) w.xL) (geomR (Qp X G Wb) w.xR) (Bm X q w G Wb) (fun _ => ⊤) f := by
  have hF := lab_rc h.lab
  have hE := hG.evol hWc hw hq hF
  have hu₀ := N2_2Integrand.mean_ext w q
  have hsm : IsHarmonicDistOn (smoothDist upperHalfPlaneOpens (w.mean q)) QuantumZipper.H :=
    WholeField.isHarmonicDistOn_smoothDist hu₀.1
  have hXg := isZeroBoundaryGFF_sub_smoothDist hh.2.1 (N2_2Integrand.continuousOn_mean w q) hh.2.2
  refine isOptionalHullCoupling_of_dyadic hE hh.2.1 (fun u hu => ?_)
    (LocalExt.bheProc q w.ρL w.ρR _ _ _) (fun ω s => LocalExt.isBoundedHarmonicExtension_bheProc q w.ρL w.ρR ω s)
    (fun hX => dyadic h hw hG hWc hWe (fun ω s => LocalExt.isBoundedHarmonicExtension_bheProc q w.ρL w.ρR ω s) hX)
    fun hX τ hτ hτζ => ?_
  · have e : ∀ φ : HTest, ∫ z, u z * φ z = ∫ z, w.mean q z * φ z := N7_1F.integral_congr_H (mean_uniq hu hu₀)
    simp only [e]
    exact hh.2.2
  · have hloc := isLocalSet_hull_of_members hXg (adaptedBefore_killedDriving_W hX)
      (ae_of_all _ fun ω => ⟨(hG.Qc hWc hw ω).continuousOn, qp_zero hG ω⟩) (members h hp hfm hw hG hWc hX hsm) hτ hτζ
    have h2 := IsLocalSet.add_dist hloc hsm
    have e : (fun ω => f ω - smoothDist upperHalfPlaneOpens (w.mean q) +
      smoothDist upperHalfPlaneOpens (w.mean q)) = f := funext fun ω => sub_add_cancel _ _
    rwa [e] at h2

end

/-- **The observed path is the coupled stage of its field.** -/
theorem Law.stage [IsProbabilityMeasure P] (h : Law P 𝒢 B τ X q w (bR q w) f W) (hp : Prj P 𝒢 B τ X f) (hw : w.legal) (hq : 0 < q)
    (hh : GFF P f (w.mean q)) : ∃ Y : Ω → Stage, HasLawOn P (fun ω => (Y ω, f ω)) (coupled q w) ∧
      ∀ᵐ ω ∂P, (X ω).collapse (Y ω) ∧ (Y ω).generated := by
  obtain ⟨G, Wb, hG, hWc, hWe⟩ := h.glob hw hq
  have hC := coupling h hp hh.2.1 hw hG hWc hWe hq hh
  have hQc := hG.Qc hWc hw
  refine ⟨N2_3KK.stageOfC w (Qp X G Wb) (geomL (Qp X G Wb) w.xL) (geomR (Qp X G Wb) w.xR)
    fun _ => ⊤, ⟨((N4_6.measurable_stageOfC hC).prodMk hh.2.1).aemeasurable,
      N2_3.isCoupledLaw_unique hq hw.1 (N2_3KK.isCoupledLaw_of_coupling hq hw.1 hC) (N37_3.coupled_spec hq hw.1)⟩, ?_⟩
  filter_upwards [hG.core.ae, N24_1Fin.ae_stageOfC hq hw.1 hC] with ω hω ⟨hgen, hlife, hc, h0, hYW⟩
  have ha := hG.core.val ω hω
  have hYQ := fun t : ℝ≥0 => hYW t ENNReal.coe_lt_top
  have hK : ∀ t, Kf (X ω) t = QuantumZipper.fwdHull (fun r : ℝ => (N2_3KK.stageOfC w (Qp X G Wb)
      (geomL (Qp X G Wb) w.xL) (geomR (Qp X G Wb) w.xR) (fun _ => ⊤) ω).W r.toNNReal) ((X ω).cap t) := fun t => by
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

/-- **The graph identity**: the path collapses onto the stage of the graph path of its field. -/
theorem Law.graph [IsProbabilityMeasure P] (h : Law P 𝒢 B τ X q w (bR q w) f W) (hp : Prj P 𝒢 B τ X f) (hw : w.legal) (hq : 0 < q)
    (hh : GFF P f (w.mean q)) : ∀ᵐ ω ∂P, ∃ Y : Stage, (X ω).collapse Y ∧ Y.generated ∧ graphPath q w (f ω) = Y.path := by
  obtain ⟨Y, hY, hc⟩ := h.stage hp hw hq hh
  have h1 := (N15_6.fieldGraph_graphPath hq hw.1).2
  have h2 : ∀ᵐ y ∂coupled q w, graphPath q w y.2 = y.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hq hw.1) h1
  rw [← hY.2] at h2
  filter_upwards [ae_of_ae_map hY.1 h2, hc] with ω h3 h4
  exact ⟨Y ω, h4.1, h4.2, h3⟩

end IGBlueprint.Lib.N44_2Fin
