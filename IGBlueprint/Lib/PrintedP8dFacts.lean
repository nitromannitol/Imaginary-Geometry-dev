import IGBlueprint.S29Off
import IGBlueprint.S28Returns
import IGBlueprint.Lib.N29_12Fin

/-!
# Theorem 1.7 for two lines, one from off the singularity: facts about that line

Almost surely the line from `exp u` is continuous, stays in the domain, and at every positive time
it is, near that time, an ordinary ray of a plane field which agrees with the field on a disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedP8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

theorem off_facts {b : Background} {p : Seed} {u : ℂ} (v : ℝ) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (hu : Complex.exp u ∈ points b.U) (hf : flowing p.q) (hG : PlaneGraph (sd p.q))
    {F : WPField (sd p.q).r → PlaneRay} (hF : PlaneVersion (sd p.q) F) :
    ∀ᵐ h ∂b.law, Continuous (offGraph b p u v h).u ∧
      range (offGraph b p u v h).pos ⊆ points b.U ∧
      ∀ t > 0, Fl hf hG F (v / (sd p.q).σ) (Complex.exp u) p h (offGraph b p u v h).u t := by
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := frozen27_5
  have h273 : Frozen27_3 := frozen27_3
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  have h1 := part_one h273 h27 h28 hp hk hb v hu
  filter_upwards [h1.2, ae_gh h273 h27 h28 hp hf hb hG hF (v / (sd p.q).σ) (Complex.exp u)]
    with h h2 h3
  exact ⟨h2.1.1.1, h2.1.1.2.2.1.trans sdiff_subset,
    fun t ht => fl_of_cont (div_mul_cancel₀ v hσ) h3 h2.1 ht⟩

end IGBlueprint.PrintedP8d
