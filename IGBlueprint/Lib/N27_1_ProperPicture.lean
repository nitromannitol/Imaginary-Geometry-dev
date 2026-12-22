import IGBlueprint.Lib.N27_1_EarlyHeight
import IGBlueprint.Lib.N25_6ExitGroundedKernel
import IGBlueprint.Lib.N25_6PlaneFiberCode

/-! # Node 27.1, piece 9.03: the conditional picture of a proper exit -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

section
variable {k : ℝ} {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
  {τ : PlaneRay → ℝ}

theorem aemeasurable_oldObs (hc : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont)
    (ht : AEMeasurable τ (J.map Prod.fst)) : AEMeasurable (oldObs (U := U) τ) J := by
  have ht' : AEMeasurable (fun x : ExitPair U => τ x.1) J :=
    ht.comp_aemeasurable measurable_fst.aemeasurable
  exact ht'.prodMk (aemeasurable_absolute measurable_fst hc ht')

/-- Properties of the marked history descend to its law, without measurability. -/
theorem ae_oldObs [SigmaFinite J] (hc : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont)
    (ht : AEMeasurable τ (J.map Prod.fst)) {P : ℝ × PlaneRay → Prop}
    (h : ∀ᵐ x ∂J, P (oldObs τ x)) : ∀ᵐ y ∂J.map (oldObs (U := U) τ), P y := by
  have hR := aemeasurable_oldObs hc ht
  have hRc : ∀ᵐ x ∂J, (oldObs τ x).2 ∈ N20_0.planeCont := by
    filter_upwards [hc] with x hx
    exact ⟨⟨hx.1.1.comp (continuous_const.min continuous_id),
      hx.1.2.comp (continuous_const.min continuous_id)⟩,
      hx.2.comp (continuous_const.min continuous_id)⟩
  have hC : AEMeasurable (historyCode ∘ oldObs (U := U) τ) J :=
    measurable_historyCode.comp_aemeasurable hR
  have hB : ∀ᵐ c ∂J.map (historyCode ∘ oldObs (U := U) τ), P (historyDecode c) := by
    refine ae_read_of_plane_pair (R := fun c => P (historyDecode c)) hc hC ?_
    filter_upwards [h, hRc] with x hx hcx
    show P (historyDecode (historyCode (oldObs τ x)))
    rw [historyDecode_code hcx]
    exact hx
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_historyCode.aemeasurable hR] at hB
  have hD : ∀ᵐ y ∂J.map (oldObs (U := U) τ), y.2 ∈ N20_0.planeCont :=
    (ae_map_iff hR (measurable_snd N20_0.measurableSet_planeCont)).2 hRc
  filter_upwards [ae_of_ae_map measurable_historyCode.aemeasurable hB, hD] with y hy hcy
  rwa [historyDecode_code hcy] at hy

theorem trace_oldObs (x : ExitPair U) : (oldObs τ x).2.trace (oldObs τ x).1 = x.1.trace (τ x.1) := by
  show (x.1.absolute (τ x.1)).trace (τ x.1) = _
  rw [N22_1.trace_absolute, min_self]

/-- Two grounded means of the same cut agree off the trace. -/
theorem grounded_agree {e : PlaneRay} {p : Seed} {s : ℝ} {M M' : Fld U}
    (hK : IsCompact (e.trace s)) (hKU : e.trace s ⊆ points U)
    (h : e.grounded p m s M) (h' : e.grounded p m s M') {φ : Test U}
    (hφ : tsupport φ ⊆ points U \ e.trace s) : M φ = M' φ := by
  obtain ⟨b, hb0, hbU⟩ := hK.exists_thickening_subset_open U.isOpen hKU
  obtain ⟨ψ, hψ, -, -⟩ := exists_supported_seam_plateau hK subset_rfl
    (half_pos hb0) (half_lt_self hb0) hbU
  exact (h.2 ψ hψ φ hφ).trans (h'.2 ψ hψ φ hφ).symm

theorem properPicture (hk : flowing k) (hu : properData U m) (hv : exitWindow V U)
    (hj : ExitPrescription (Seed.flow k 0 0) m V J) (ht : exitStop V J τ)
    (hr : ∃ M : ExitPair U → Fld U, ∀ᵐ x ∂J,
      actualMean k m τ x (M x) ∧ ReadsFinal k U (oldObs τ x) (M x)) :
    PictureLaw k U J τ := by
  haveI : IsProbabilityMeasure J := hj.1.1
  have hc := exit_continuous hj
  obtain ⟨M, hM⟩ := hr
  have hTrace : ∀ᵐ x ∂J, IsClosed (x.1.trace (τ x.1)) := by
    filter_upwards [hM] with x hx
    rw [← trace_oldObs (τ := τ) x]
    exact hx.2.1.2.1.isClosed
  obtain ⟨K, hK, hGiven, hKer⟩ := exit_cut_grounded_kernel hu hj ht hTrace
  have hRead : ∀ᵐ y ∂J.map (oldObs (U := U) τ), ∃ M' : Fld U,
      y.2.grounded (Seed.flow k 0 0) m y.1 M' ∧ ReadsFinal k U y M' := by
    refine ae_oldObs hc ht.1.1 ?_
    filter_upwards [hM, hj.2.1, ht.2] with x hx hgeo hτ
    have hg := hgeo.2.1.1
    have hx' : x.1.grounded (Seed.flow k 0 0) m (τ x.1) (M x) := by
      simpa only [actualMean, if_neg hu.2.2.2.1] using hx.1
    exact ⟨M x, grounded_absolute le_rfl _ m (M x) hg.1
      (hg.2.2.1.mono (Iic_subset_Iic.2 hτ)) hx', hx.2⟩
  refine ⟨inferInstance, K, hK, hGiven, ?_⟩
  filter_upwards [hKer, hRead] with y hy hy'
  obtain ⟨M₀, hM₀, hpts, hlaw⟩ := hy
  obtain ⟨M', hg', hR⟩ := hy'
  refine ⟨M', hR, hlaw (hvalue M') hR.2.2.1 fun φ hφ => ?_⟩
  rw [grounded_agree hR.1.2.1 hR.1.2.2.1 hM₀ hg' (hφ.trans hpts.subset)]
  exact hR.2.2.2.1 φ hφ

end

end Items

end IGBlueprint.Lib.N27_1.Q025
