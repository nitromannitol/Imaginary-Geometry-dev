import IGBlueprint.Lib.N74_0FinDefs
import IGBlueprint.Lib.N77_1FinCan
import IGBlueprint.Lib.N73_1FinSym

/-!
# Node 74.0: the two marginals of the canonical pair

Each curve of the canonical pair is almost surely the path of the normalized ray of the turned field (`curveAt_eq` of 77.1). The turned
field has the same law, and the normalized ray has the stationary law.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N74_0Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_1Fin (curveAt curveAt_eq canonical_eq good_nums ae_version)
open IGBlueprint.Lib.N40_2Rep (planeVersion_spec)

theorem version_law {p : Seed} (hp : p.good) (hq : p.q < 4) (θ : ℝ) :
    (wpField p.r).map (fun h => planeVersion p (h.raise (θ*p.σ))) = p.rayLaw := by
  have hF := planeVersion_spec hp hq
  have hR := N29_1.measurable_modField_raise (N21_2.seed_r_pos hp) (θ*p.σ)
  have h1 : (wpField p.r).map (planeVersion p) = p.rayLaw := by
    rw [←N24_5.Closed.map_fst_entrance hp,N29_2Closed.entrance_eq_map hp hF]
    exact (Measure.map_map (μ := wpField p.r) (f := fun y => (planeVersion p y,y)) measurable_fst (hF.1.prodMk measurable_id)).symm
  rw [←h1]
  conv_rhs => rw [←N29_1.wpField_map_raise hp (θ*p.σ)]
  exact (Measure.map_map hF.1 hR).symm

/-- **One curve has the law of the stationary trace.** -/
theorem curve_law {p : Seed} (hp : p.good) (hq : p.q < 4) (θ : ℝ) :
    HasLawOn (wpField p.r) (fun h => curveAt p θ h.rep) (wpTrace p.q p.ρ p.μ) := by
  have hF := planeVersion_spec hp hq
  have hR := N29_1.measurable_modField_raise (N21_2.seed_r_pos hp) (θ*p.σ)
  have hP := N24_5.measurable_pathM
  have hm : Measurable fun h : WPField p.r => planeVersion p (h.raise (θ*p.σ)) := hF.1.comp hR
  have e : (fun h => curveAt p θ h.rep) =ᵐ[wpField p.r] fun h => N24_5.pathM (planeVersion p (h.raise (θ*p.σ))) := by
    have hg : ∀ᵐ r ∂p.rayLaw, N73_1Fin.Good (avoid p.q ≤ p.ρ) r := N73_1Fin.wp_ae_good ⟨hp.1,hq⟩ hp.2
    filter_upwards [curveAt_eq hp hq θ,ae_version hp hq θ hg] with h h1 h2
    rw [h1,N24_5.path_eq_pathM (N24_5.mem_regSet h2.gen h2.trans)]
  refine ⟨(hP.comp hm).aemeasurable.congr e.symm,?_⟩
  rw [Measure.map_congr e,N73_1Fin.wpTrace_eq ⟨hp.1,hq⟩ hp.2]
  rw [show wpLaw p.q p.ρ p.μ = p.rayLaw from rfl,←version_law hp hq θ,Measure.map_map hP hm]
  rfl

theorem marginalStep : MarginalStep := by
  intro p hp β
  obtain ⟨hq,hρ⟩ := good_nums hp
  have hg : (p.seed β).good := ⟨hq,hρ⟩
  have h1 := curve_law hg hp.1.2 0
  have h2 := curve_law hg hp.1.2 (p.d/(p.seed β).σ)
  have hm := h1.1.prodMk h2.1
  rw [canonical_eq]
  constructor
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm]
    exact h1.2
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm]
    exact h2.2

end IGBlueprint.Lib.N74_0Fin
