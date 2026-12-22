import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import InteractingSLE.GFF.Markov
import IGBlueprint.Lib.N27_1_BothGrounded
import IGBlueprint.Lib.N27_1_FullGround
import IGBlueprint.Lib.N27_1_RestrictSlice
import IGBlueprint.Lib.N27_1_TransferReceiver
import IGBlueprint.Lib.N27_1_ResidualGreen

/-! 27.1: the restricted field of the read law is a grounded GFF with both limits. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem GroundRead {r : ℝ × PlaneRay} {L : Measure WallRead} {k : ℝ} {e : Side}
    (hG : wallGround k e r (L.map Prod.fst))
    (hc : IsCompact (r.2.trace r.1)) (ht : r.2.trace r.1 ⊆ points WallU)
    {f : ℂ → ℂ} {y : ℝ}
    (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hf : MapsTo f IGBlueprint.H (points (cutResidual WallU r)))
    (h0 : realEscape (cutResidual WallU r) f 0) (hy : realEscape (cutResidual WallU r) f y)
    (hu : Tendsto f (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (r.2.η r.1)))
    (hv : Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (-Complex.I))) :
    let V := cutResidual WallU r
    let R := fun z : WallRead => restrictField V z.1
    Greenian V ∧ Measurable R ∧ ∃ g : ℂ → ℝ, L.map R = gffLaw V g ∧
      Harmonic (points V) g ∧
      (∀ᶠ t : ℝ in 𝓝 0, Tendsto (fun z => g (f z) - r.2.mean (Seed.flow k 0 0) r.1 (f z))
        (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0)) ∧
      (∀ᶠ t : ℝ in 𝓝 y, Tendsto (fun z => g (f z))
        (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (e.sign * lam k))) := by

  intro V R
  obtain ⟨M, hM, hpts, hlaw⟩ := hG
  obtain ⟨hle, hGr⟩ := ResidualGreen hpts hf
  have hU := properData_aroundI (e.sign * lam k)
  have htip : r.2.η r.1 ∈ r.2.trace r.1 := mem_insert_of_mem 0 ⟨r.1, self_mem_Iic, rfl⟩
  have hout : (-Complex.I) ∉ points WallU := by
    rw [mem_aroundI]
    simp
  obtain ⟨g, hg, hrep, hlim0, hlimy⟩ := BothGrounded (b := r.2) (s := r.1) (A := V)
    (p := Seed.flow k 0 0) (m := fun _ => e.sign * lam k) hU.1 hU.2.2.2.2 hpts hc ht hM
    hd hi hf h0 hy htip hout hu hv
  obtain ⟨hR, hmap⟩ := RestrictSlice hle (hlaw g hg hrep)
  exact ⟨hGr, hR, g, hmap, hg, hlim0, TransferReceiver hlimy⟩

end IGBlueprint.Lib.N27_1
