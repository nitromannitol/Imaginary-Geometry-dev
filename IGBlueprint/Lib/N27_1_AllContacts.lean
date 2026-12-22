import IGBlueprint.Lib.N27_1_BothGrounded
import IGBlueprint.Lib.N27_1_ResidualGreen
import IGBlueprint.Lib.N27_1_RestrictSlice
import IGBlueprint.Lib.N27_1_TransferReceiver
import IGBlueprint.Lib.N27_1_FullGround
import IGBlueprint.Lib.N27_1_BaseEscape
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

/-- The grounded mean at every boundary contact of a chart into the residual window. -/
def contactMean (k : ℝ) (e : Side) (r : ℝ × PlaneRay) (g : ℂ → ℝ) : Prop :=
  let V := cutResidual WallU r
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f IGBlueprint.H → InjOn f IGBlueprint.H →
    MapsTo f IGBlueprint.H (points V) → ∀ t : ℝ, realEscape V f t →
    ∀ p, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 p) →
      (p ∈ r.2.trace r.1 →
        Tendsto (fun z => g (f z) - r.2.mean (Seed.flow k 0 0) r.1 (f z))
          (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0)) ∧
      (p ∉ points WallU → Tendsto (fun z => g (f z)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (e.sign * lam k)))

/-- IG 27.1 card 399: one grounded mean serves every chart and every contact. -/
theorem AllContacts {r : ℝ × PlaneRay} {L : Measure WallRead} {k : ℝ} {e : Side}
    (hG : wallGround k e r (L.map Prod.fst))
    (hc : IsCompact (r.2.trace r.1)) (ht : r.2.trace r.1 ⊆ points WallU)
    {f : ℂ → ℂ} (hf : MapsTo f IGBlueprint.H (points (cutResidual WallU r))) :
    let V := cutResidual WallU r
    let R := fun z : WallRead => restrictField V z.1
    Greenian V ∧ Measurable R ∧ ∃ g, L.map R = gffLaw V g ∧ Harmonic (points V) g ∧ contactMean k e r g := by
  intro V R
  obtain ⟨M, hM, hV, hlaw⟩ := hG
  obtain ⟨hle, hGr⟩ := ResidualGreen hV hf
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  obtain ⟨ψ, hψ, h1, h0⟩ := CutPlateau hc ht
  obtain ⟨g, hg, hrep, hodd1, hodd0⟩ :=
    grounded_common_banks (Seed.flow k 0 0) r.1 hU.1.1 hU.1.2 hle hV hU.2.2.2.2 hc ht hψ hM
  obtain ⟨hR, hmap⟩ := RestrictSlice hle (L := L) (g := g) (hlaw g hg hrep)
  refine ⟨hGr, hR, g, hmap, hg, ?_⟩
  intro f' hd hi hm t he p hlim
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hz : ∀ᶠ w in 𝓝[IGBlueprint.H] (t : ℂ), ψ (f' w) = 1 := hlim.eventually (h1 p hp)
    exact (LocalOdd hd hi hm he hz (fun hb hv => hodd1 hb hv)).self_of_nhds
  · have hz : ∀ᶠ w in 𝓝[IGBlueprint.H] (t : ℂ), ψ (f' w) = 0 := hlim.eventually (h0 p hp)
    exact (TransferReceiver (LocalOdd hd hi hm he hz (fun hb hv => hodd0 hb hv))).self_of_nhds

end IGBlueprint.Lib.N27_1
