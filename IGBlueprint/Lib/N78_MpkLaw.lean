import IGBlueprint.Lib.N78_MspStp
import IGBlueprint.Lib.N78_TrlFinRay
import IGBlueprint.Lib.N56_9FinStem
import IGBlueprint.Lib.N43_2FinChd
import IGBlueprint.Lib.N5_2FinK
import IGBlueprint.Lib.N64_3FinRoot

/-!
# Node 78.1, the Markov step: the law of the ray of a pocket

`seedCurve_eq`: the seed line of the word `w` is the ray `halfPath` of the boundary data of `w`.
`rayLaw_eq`: for boundary data `b`, the first coordinate of the maximal law, closed and moved by a chart, is the law of the image of `halfPath`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mpk

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.E3.RayW (measurableSet_regular)
open IGBlueprint.Lib.N43_2Fin (version isProb_law)

attribute [-instance] curveTopology

/-- The law of the ray with its field. -/
theorem half_law {k θ : ℝ} {b : Steps} {u : ℂ} {F : HField → Ray} (hF : HalfVersion k θ b u F) :
    HasLawOn b.law (fun h => (F h, seenFrom k θ u h)) (maximal (Seed.flow k 0 0) (around hWin u) (fun v => b.mean (v + u) + θ * (Seed.flow k 0 0).σ)) := by
  obtain ⟨-, -, -, h⟩ := hF
  rw [ite_eq_right (show (Background.proper hWin b.mean).U ≠ ⊤ from N25_6Fin.hWin_ne_top)] at h
  exact h

theorem steps_mean (k : ℝ) (w : Word) : (N7_1H.stepsOf k w).mean = w.mean k := by
  show Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (w.heights k) (N7_1H.marksF w : Set ℝ)) = _
  rw [N7_1H.coe_marksF]
  rfl

theorem seedLine_iff {k θ : ℝ} {w : Word} {z : ℂ} (hz : z ∈ H) (F : HField → Ray) :
    SeedLine k w z θ F ↔ HalfVersion k θ (N7_1H.stepsOf k w) z F := by
  have hl : (N7_1H.stepsOf k w).law = w.field k := N43_2Fin.law_stepsOf w
  have hm : (fun v => (N7_1H.stepsOf k w).mean (v + z) + θ * (Seed.flow k 0 0).σ) = seenMean k θ w z := by
    funext v; rw [steps_mean]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, hz, h1.aemeasurable, ?_⟩
    rw [ite_eq_right (show (Background.proper hWin (N7_1H.stepsOf k w).mean).U ≠ ⊤ from N25_6Fin.hWin_ne_top), hl]
    rw [← hm] at h2
    exact h2
  · intro h
    have h2 := half_law h
    rw [hl, hm] at h2
    exact ⟨h.1, h2⟩

theorem seedCurve_eq {k θ : ℝ} {w : Word} {z : ℂ} (hz : z ∈ H) : seedCurve k w z θ = halfPath k θ (N7_1H.stepsOf k w) z := by
  have h : seedLine k w z θ = halfRay k θ (N7_1H.stepsOf k w) z := by
    unfold seedLine halfRay
    exact congrArg Classical.epsilon (funext fun F => propext (seedLine_iff hz F))
  funext x
  unfold seedCurve halfPath
  rw [h]

/-! ### The closed ray is a function of the ray, up to a null set -/

variable {k θ : ℝ} {b : Steps} {u : ℂ}

theorem ae_regular (hk : flowing k) (hb : b.valid) (hu : u ∈ H) : ∀ᵐ h ∂b.law, ∀ i, halfRay k θ b u h i ∈ N22_1.PrefixRegular := by
  have h22 := N22_1Fin.n22_1_of
  have hp0 := N25_6Fin.good_flow hk
  set m : ℂ → ℝ := fun v => b.mean (v + u) + θ * (Seed.flow k 0 0).σ
  have hV : properData (around hWin u) m := N25_6Fin.proper_around (m := fun v => b.mean v + θ * (Seed.flow k 0 0).σ)
    (fun v hv => ((N25_6Fin.mean_spec hb).1 v hv).add (InnerProductSpace.harmonicAt_const _)) hu
  have hM := N25_6Fin.maximal_spec h22 hp0 hV
  have hE := N25_6Fin.exhausts_spec h22 hp0 hV
  have hJ : ∀ᵐ y ∂maximal (Seed.flow k 0 0) (around hWin u) m, ∀ i, y.1 i ∈ N22_1.PrefixRegular := by
    refine ae_all_iff.2 fun n => ?_
    have h1 : ExitPrescription (Seed.flow k 0 0) m (exhauster (around hWin u) n) (exitJoint (Seed.flow k 0 0) m (exhauster (around hWin u) n) (around hWin u)) :=
      Classical.epsilon_spec ((h22 _ _ _ hp0 hV).1 _ (hE.1 n).1).1.exists
    have h2 := h1.2.1
    rw [← (hM.2.2 n).2] at h2
    filter_upwards [ae_of_ae_map (hM.2.2 n).1 h2] with y hy
    exact N22_1.prefixRegular_of_cont (N22_1.continuous_stopped_plane hy.1 hy.2.1) hy.2.1.1.1
  have hl := half_law (version (θ := θ) hk hb hu)
  rw [← hl.2] at hJ
  exact ae_of_ae_map hl.1 hJ

/-- A measurable form of the closed ray. -/
def closed (u : ℂ) (γ : Ray) : Curve := CurveMeas.limitCurve (E3.stage (fun i => exhauster (around hWin u) i) u γ)

theorem measurable_closed (u : ℂ) : Measurable (closed u) := by
  refine CurveMeas.measurable_limitCurve.comp (measurable_pi_iff.2 fun i => ?_)
  refine (N61_1.measurable_cmap (N5_2.continuous_translate u)).comp (N22_1.measurable_prefixRead.comp (Measurable.prodMk (f := fun γ : Ray => (N20_0.planeContinuous (γ i)).exitTime (exhauster (around hWin u) i)) (g := fun γ : Ray => γ i) ?_ (measurable_pi_apply i)))
  exact (N22_1.measurable_exitTime_version _).comp (measurable_pi_apply i)

theorem closed_eq {γ : Ray} (h : ∀ i, γ i ∈ N22_1.PrefixRegular) : Ray.limitPath hWin u γ = closed u γ := E3.limitPath_eq (fun _ => rfl) h

theorem aem_limit (hk : flowing k) (hb : b.valid) (hu : u ∈ H) : AEMeasurable (Ray.limitPath hWin u) (b.law.map (halfRay k θ b u)) := by
  refine ⟨closed u, measurable_closed u, ?_⟩
  have h1 : ∀ᵐ γ ∂b.law.map (halfRay k θ b u), ∀ i, γ i ∈ N22_1.PrefixRegular :=
    (ae_map_iff (version (θ := θ) hk hb hu).1.aemeasurable measurableSet_regular).2 (ae_regular hk hb hu)
  exact h1.mono fun γ h => closed_eq h

theorem ae_closed (hk : flowing k) (hb : b.valid) (hu : u ∈ H) : ∀ᵐ c ∂b.law.map (halfPath k θ b u), c.trace ⊆ closure half := by
  refine (ae_map_iff (N56_9Fin.aem_path hk hb hu) (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
  exact (N64_3Fin.ae_good (θ := θ) hk hb hu).mono fun h hG => N64_3Fin.stem_closed hu hG

variable {f : SphereMap}

/-- The image of the closed ray is measurable in the field. -/
theorem aem_image (hk : flowing k) (hb : b.valid) (hu : u ∈ H) (hf : ContinuousOn f (closure half)) :
    AEMeasurable (fun g => (halfPath k θ b u g).map f) b.law :=
  (N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf (ae_closed (θ := θ) hk hb hu)).comp_aemeasurable (N56_9Fin.aem_path hk hb hu)

/-- **The law of the closed ray under a chart.** -/
theorem rayLaw_eq (hk : flowing k) (hb : b.valid) (hu : u ∈ H) (hf : ContinuousOn f (closure half)) :
    ((maximal (Seed.flow k 0 0) (around hWin u) (fun v => b.mean (v + u) + θ * (Seed.flow k 0 0).σ)).map Prod.fst).map (fun γ => (Ray.limitPath hWin u γ).map f) =
      b.law.map (fun g => (halfPath k θ b u g).map f) := by
  have hv := version (θ := θ) hk hb hu
  have hl := half_law hv
  have h1 : (maximal (Seed.flow k 0 0) (around hWin u) (fun v => b.mean (v + u) + θ * (Seed.flow k 0 0).σ)).map Prod.fst = b.law.map (halfRay k θ b u) := by
    rw [← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl.1]
    rfl
  have h2 := aem_limit (θ := θ) hk hb hu
  have h3 : (b.law.map (halfRay k θ b u)).map (Ray.limitPath hWin u) = b.law.map (halfPath k θ b u) := by
    rw [AEMeasurable.map_map_of_aemeasurable h2 hv.1.aemeasurable]
    rfl
  have h4 : AEMeasurable (fun c : Curve => c.map f) ((b.law.map (halfRay k θ b u)).map (Ray.limitPath hWin u)) := by
    rw [h3]; exact N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf (ae_closed hk hb hu)
  rw [h1, show (fun γ => (Ray.limitPath hWin u γ).map f) = (fun c : Curve => c.map f) ∘ Ray.limitPath hWin u from rfl,
    AEMeasurable.map_map_of_aemeasurable (h4.comp_aemeasurable h2) hv.1.aemeasurable]
  rfl

end IGBlueprint.Lib.N78_Mpk
