import IGBlueprint.S43Landing
import IGBlueprint.Lib.N78_McoRun
import IGBlueprint.Lib.N43_2FinChd
import IGBlueprint.Lib.N62_2FinMea
import IGBlueprint.Lib.N10_3FinC2
import IGBlueprint.Lib.N30_5FinMovGeo

/-!
# Node 78.1, the Markov step: the curve of a complete seed line

`seedLine_unique`: two functions of the field with the property `SeedLine` agree. `seed_limit`: the stages of a seed line converge to `seedCurve` (node 43.2).
`seed_trace`: in the half-plane the trace of `seedCurve` is the range of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mco

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

variable {q θ : ℝ} {w : Word} {z : ℂ}

theorem seedLine_unique (hq : flowing q) (hz : z ∈ H) {F G : HField → Ray} (hF : SeedLine q w z θ F) (hG : SeedLine q w z θ G) :
    F =ᵐ[w.field q] G := by
  obtain ⟨-, f, hf, hfe⟩ := N78_Mri.rayGraphStep q hq _ _ (N78_Msp.seen_proper q θ w hz)
  have h1 := hfe
  have h2 := hfe
  rw [← hF.2.2] at h1
  rw [← hG.2.2] at h2
  filter_upwards [ae_of_ae_map hF.2.1 h1, ae_of_ae_map hG.2.1 h2] with h a b
  exact a.symm.trans b

/-- The stages of a seed line converge to its curve. -/
theorem seed_limit (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q,
    directedLimit atTop (Ray.geometry hWin z (seedLine q w z θ h)) (seedCurve q w z θ h) := by
  obtain ⟨hv, hc, -⟩ := n43_2 q θ (N7_1H.stepsOf q w) z hq (N7_1H.stepsOf_valid _ _) hz
  have hl : (N7_1H.stepsOf q w).law = w.field q := N43_2Fin.law_stepsOf w
  have hs : SeedLine q w z θ (halfRay q θ (N7_1H.stepsOf q w) z) := by
    refine ⟨hv.1, ?_⟩
    have hm : (N7_1H.stepsOf q w).mean = w.mean q := by
      show Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (w.heights q) (N7_1H.marksF w : Set ℝ)) = _
      rw [N7_1H.coe_marksF]
      rfl
    have h1 := Eq.mp (ite_eq_right (c := (Background.proper hWin (N7_1H.stepsOf q w).mean).U = ⊤) N25_6Fin.hWin_ne_top) hv.2.2.2
    rw [hl, hm] at h1
    exact h1
  rw [hl] at hc
  filter_upwards [hc, seedLine_unique hq hz hs (N78_Msp.seedLine_all hq w hz θ)] with h h1 h2
  have h3 := h1.1
  unfold halfPath at h3
  rw [h2] at h3
  exact h3

attribute [local instance] CurveBorel.sphMetric in
attribute [-instance] curveTopology in
/-- In the half-plane the limit of the stages of a ray which escapes is its range. -/
theorem trace_of_limit {γ : Ray} {p : Seed} {c : Curve} (hr : N25_1Fin.Rg p (around hWin z) γ) (he : Ray.escapes hWin z γ)
    (h : directedLimit atTop (Ray.geometry hWin z γ) c) : c.finiteTrace ∩ H = Ray.rangeAt hWin z γ ∩ H := by
  rw [CurveMeas.directedLimit_iff] at h
  ext y
  refine ⟨fun ⟨hy, hyH⟩ => ⟨?_, hyH⟩, fun ⟨hy, hyH⟩ => ⟨?_, hyH⟩⟩
  · refine N30_5Fin.range_closed (fun L hL hc => N30_5Fin.range_local hr he hL hc) ⟨hyH, ?_⟩
    by_contra hcl
    have hO : IsOpen (pt '' (closure (Ray.rangeAt hWin z γ))ᶜ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isClosed_closure.isOpen_compl
    have h1 : c.trace ⊆ (pt '' (closure (Ray.rangeAt hWin z γ))ᶜ)ᶜ := by
      refine (N17_2Chart.isClosed_traceIn hO.isClosed_compl).mem_of_tendsto h (Eventually.of_forall fun k => ?_)
      rintro _ hx ⟨u, hu, rfl⟩
      exact hu (subset_closure (mem_iUnion.2 ⟨k, hx⟩))
    exact h1 hy ⟨y, hcl, rfl⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    by_contra hcn
    have h1 : c ∈ {c : Curve | Disjoint c.trace {pt y}} := disjoint_singleton_right.2 hcn
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually ((N10_3Fin.isOpen_miss isClosed_singleton).mem_nhds h1))
    exact disjoint_singleton_right.1 (hN (max N k) (le_max_left _ _)) (N30_5FinMov.geo_mono hr (le_max_right N k) hk)

/-- **The curve of a complete seed line draws its range.** -/
theorem seed_trace (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q,
    (seedCurve q w z θ h).finiteTrace ∩ H = Ray.rangeAt hWin z (seedLine q w z θ h) ∩ H := by
  have hz' : ∀ i : Fin 1, (fun _ => z) i ∈ H := fun _ => hz
  have h1 := (N30_2FinG.ae_rays (samplesH (w := w) (θ := fun _ : Fin 1 => θ) hq hz')).2
  have h2 := escapesH (w := w) (θ := fun _ : Fin 1 => θ) hq hz'
  rcases h2 with h2 | h2
  · exact absurd h2 N25_6Fin.hWin_ne_top
  filter_upwards [seed_limit (w := w) (θ := θ) hq hz, h1, h2] with h a b c
  exact trace_of_limit (b 0) (c 0 rfl) a

/-- A seed line as a curve is a measurable function of the field, up to a null set. -/
theorem seedCurve_eq (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q,
    N62_2Fin.curveOf z (seedLine q w z θ h) = seedCurve q w z θ h := by
  have hz' : ∀ i : Fin 1, (fun _ => z) i ∈ H := fun _ => hz
  filter_upwards [(N30_2FinG.ae_rays (samplesH (w := w) (θ := fun _ : Fin 1 => θ) hq hz')).2] with h a
  exact N62_2Fin.curveOf_eq (a 0)

end IGBlueprint.Lib.N78_Mco
