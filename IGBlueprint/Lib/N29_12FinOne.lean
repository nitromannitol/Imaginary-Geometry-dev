import IGBlueprint.Lib.N29_12FinGraph

/-!
# Node 29.12: the first part

`exists_good`: the ordinary plane map and the almost sure goodness of the conic field.
`part_one`: the frozen map `offGraph` is a Borel version of the unique continuation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed}

theorem isProb_bg (hp : p.good) {b : Background} (hb : b.fits p) : IsProbabilityMeasure b.law := by
  rcases N25_1Fin.bg_cases hb with ⟨h1, U, m, rfl, hU, hm, -⟩ | ⟨-, rfl⟩
  · have h2 : (Background.proper U m).law = gffLaw U m := ite_eq_right h1
    rw [h2]
    exact N25_2.isProbabilityMeasure_gffLaw hU.2
      ((N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet)
  · exact isProb_plaw hp

theorem flowing_of (hp : p.good) (hk : p.q < 4) : flowing p.q := ⟨hp.1, hk⟩

/-- Almost every conic field is good. -/
theorem ae_gh (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) (hp : p.good)
    (hk : flowing p.q) {b : Background} (hb : b.fits p) (hG : PlaneGraph (sd p.q))
    {F : WPField (sd p.q).r → PlaneRay} (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) :
    ∀ᵐ h ∂b.law, Gh hk hG F φ w h :=
  ae_lift hk hp hb ((ae_gd h273 h27 h28 hk hG hF φ w).and (ae_gr hk hG hF φ w))

theorem part_one (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) (hp : p.good)
    (hk : p.q < 4) {b : Background} (hb : b.fits p) {u : ℂ} (v : ℝ)
    (hw : Complex.exp u ∈ points b.U) : OffGraph b p u v (offGraph b p u v) := by
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hf
  have := isProb_bg hp hb
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  exact offGraph_of_good hf hG b (φ := v / (sd p.q).σ) (div_mul_cancel₀ v hσ) hw
    (ae_gh h273 h27 h28 hp hf hb hG hF _ _)

end IGBlueprint.Lib.N29_12Fin
