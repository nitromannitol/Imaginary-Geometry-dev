import IGBlueprint.Lib.N43_3FinMirClk
import InteractingSLE.Spec.Sec7.FlowReflectFlow

/-!
# Node 43.3: the mirrored pair satisfies the prescription

For a seed with `b = 0` and `r = 2π σ`, the mirrored pair of a pair with the whole-plane prescription has it too. By 21.3 the
joint law without marks is that of the entrance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Mir

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin

variable {p : Seed} {e : PlaneRay}

theorem green_rv (e : PlaneRay) (s : ℝ) (φ : PlaneTest) :
    greenCov (e.outside s) (-tm mw_top φ : PlaneTest) (-tm mw_top φ : PlaneTest) = greenCov ((rv e).outside s) φ φ := by
  have h1 := InteractingSLE.Sec7.FlowReflect.zeroGFFTestCov_neg_neg' (e.outside s) (tm mw_top φ : ℂ → ℝ)
  have h2 := InteractingSLE.Sec7.FlowReflect.zeroGFFTestCov_image_reflectC (e.outside s) φ φ
  have h3 : InteractingSLE.LP.reflectC '' e.outside s = (rv e).outside s := by
    have hs : (InteractingSLE.LP.reflectC : ℂ → ℂ) = sigma := rfl
    rw [hs]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (rv_outside e).2 hw
    · exact fun hz => ⟨sigma z, by rwa [← rv_outside, sigma_sigma], sigma_sigma z⟩
  rw [h3] at h2
  exact h1.trans h2.symm

theorem rep_rv (hp : p.good) (hb : p.b = 0) (hr : p.r = 2 * π * p.σ) (hg : e.generated) {s : ℝ} {M : PlaneField}
    (hB : e.hasBanks p s) {m : ℤ} (hm : Represents M (e.outside s) fun z => e.mean p s z + m * p.r) :
    (rv e).hasBanks p s ∧ ∃ k : ℤ, Represents (fl mw_top M) ((rv e).outside s) fun z => (rv e).mean p s z + k * p.r := by
  obtain ⟨h', n, hn⟩ := rv_banks hp hb hr hg hB
  refine ⟨h', -n - m, fun φ hφ => ?_⟩
  have ht : tsupport (tm mw_top φ : ℂ → ℝ) ⊆ e.outside s := by
    intro z hz
    have h1 : tsupport (tm mw_top φ : ℂ → ℝ) = sigma ⁻¹' tsupport φ := tsupport_comp_eq_preimage φ sigma.toHomeomorph
    rw [h1] at hz
    exact (rv_outside e).1 (hφ hz)
  rw [fl_apply, hm _ ht, ← integral_neg, ← int_sig]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show -((e.mean p s (sigma z) + m * p.r) * φ (sigma (sigma z))) = _
  rw [sigma_sigma]
  by_cases hz : z ∈ tsupport φ
  · show _ = ((rv e).mean p s z + (-n - m : ℤ) * p.r) * φ z
    rw [hn z (hφ hz)]; push_cast; ring
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem green_tw (hp : p.good) {J : Measure (PlanePair p)} [IsProbabilityMeasure J] (hJ : ∀ᵐ x ∂J, x.1.normalized)
    (τ : PlaneRay → ℝ) {M : PlanePair p → PlaneField}
    (hG : ModGreenGiven J (readSigma J fun x : PlanePair p => x.1.record p.ρ (τ (rv x.1))) Prod.snd M
      fun x => x.1.outside (τ (rv x.1))) :
    ModGreenGiven (J.map (tw p)) (readSigma (J.map (tw p)) fun x : PlanePair p => x.1.record p.ρ (τ x.1)) Prod.snd
      (fun y => fl mw_top (M (tw p y))) fun y => y.1.outside (τ y.1) := by
  have hr := N21_2.seed_r_pos hp
  have hS := tw_back hJ
  obtain ⟨hTm, hSm⟩ := records_tw hJ τ
  have hQ : IsProbabilityMeasure (J.map (tw p)) := (Measure.isProbabilityMeasure_map_iff measurable_tw.aemeasurable).2 inferInstance
  have hmap : Measurable (fl mw_top : PlaneField → PlaneField) := measurable_fl _
  refine ⟨hmap.comp_aemeasurable (hG.1.comp_quasiMeasurePreserving hS.quasiMeasurePreserving),
    fun B hB => N24_4.known_comp hS hSm (hG.2.1 _ (hmap hB)), fun φ hφ => ?_⟩
  obtain ⟨hψ, -⟩ := flq_char' hr hφ (default : WPField p.r)
  set ψ : PlaneTest := -tm mw_top φ with hψd
  have hf : Integrable (fun x : PlanePair p => x.2.character ψ) J := by
    refine (integrable_const (1 : ℝ)).mono' ((N21_2.measurable_character hr hψ).comp measurable_snd).aestronglyMeasurable ?_
    exact .of_forall fun x => (Lib.norm_cis _).le
  have herr : (fun y : PlanePair p => y.2.character φ) =ᵐ[J.map (tw p)] (fun x : PlanePair p => x.2.character ψ) ∘ tw p := by
    filter_upwards [tw_undo J] with y hy
    have h1 : y.2 = flq mw_top p.r (tw p y).2 := (congrArg Prod.snd hy).symm
    rw [h1]
    exact (flq_char' hr hφ _).2
  refine (condExp_congr_ae herr).trans ((N24_4.cond_change (N21_3.readSigma_le J _) (N21_3.readSigma_le _ _) (tw_mp J) hS hTm hSm
    (hJ.mono fun x hx => tw_tw hx) hf).trans ?_)
  filter_upwards [tw_undo J, hS.quasiMeasurePreserving.ae (hG.2.2 _ hψ)] with y hy h
  have h1 : rv (tw p y).1 = y.1 := congrArg Prod.fst hy
  refine h.trans ?_
  rw [hψd, green_rv, h1, map_neg]; rfl

/-- **The mirrored prescription.** -/
theorem pre_tw (hp : p.good) (hb : p.b = 0) (hr : p.r = 2 * π * p.σ) {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) :
    PlanePrescription p (J.map (tw p)) := by
  have := hJ.1
  have hnorm : ∀ᵐ x ∂J, x.1.normalized := hJ.2.2.1.mono fun _ h => h.1
  have hS := tw_back hnorm
  have hback : ∀ᵐ y ∂J.map (tw p), y.1 = rv (tw p y).1 := (tw_undo J).mono fun y hy => (congrArg Prod.fst hy).symm
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_tw.aemeasurable).2 hJ.1, ?_, ?_, fun τ hτ => ?_⟩
  · rw [Measure.map_map measurable_snd measurable_tw]
    have h := isWP_flq (N21_2.seed_r_pos hp) hJ.2.1
    rw [Measure.map_map (measurable_flq _) measurable_snd] at h
    exact h
  · filter_upwards [hback, hS.quasiMeasurePreserving.ae hJ.2.2.1] with y h1 h2
    rw [h1]; exact rv_admissible h2
  intro G
  obtain ⟨M, hM, hG⟩ := hJ.2.2.2 _ (stop_tw hτ)
  refine ⟨fun y => fl mw_top (M (tw p y)), ?_, green_tw hp hnorm τ hG⟩
  filter_upwards [hback, hS.quasiMeasurePreserving.ae hM, hS.quasiMeasurePreserving.ae hJ.2.2.1] with y h1 ⟨h2, n, h3⟩ h4
  have h5 := rep_rv hp hb hr (fun T => (h4.2 T).1) h2 h3
  rwa [← h1] at h5

end IGBlueprint.Lib.N43_3Fin.Mir
