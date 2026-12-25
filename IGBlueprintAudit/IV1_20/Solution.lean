import IGBlueprint.S76Limit
import IGBlueprint.S20
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N21_1PairCanonicalLaw
import IGBlueprint.Lib.N21_1PairGlobalRadial
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N74_3FinChd
import IGBlueprint.Lib.N77_2FinNeg
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.CurveRepMeasurable

/-! Proof of the statement of `Challenge.lean` from the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint

/-! ## Statement definitions -/

namespace IGBlueprintAudit.IV1_20

/-- The two chosen laws exist and are unique, the whole-plane path ends at infinity,
and the map along which `wpTrace` pushes the law forward is a.e. measurable. -/
def LawsExist (q ρ μ : ℝ) : Prop :=
  (∀ (ν : ℝ) (a : CircleWord), a.ordered → ∃! P, RadialLaw q ν a P) ∧
  (∃! P, PlaneLaw q ρ μ P) ∧
  (∀ᵐ e ∂wpLaw q ρ μ, Tendsto (pt ∘ e.η) atTop (𝓝 pole)) ∧
  AEMeasurable PlaneRay.path (wpLaw q ρ μ)

/-- `Curve.rep`, which `Curve.run` and the maps of curves read, is picked by `Classical.epsilon`: every curve has
one and only one representative of constant clock speed. -/
def RepExists : Prop :=
  ∀ c : Curve, ∃! p : RawCurve, Curve.ofRaw p = c ∧ ∀ t : unitInterval, Curve.clock p t = (t : ℝ) * Curve.clock p 1

end IGBlueprintAudit.IV1_20

/-! ## Lemmas for the proofs -/

theorem IGBlueprintAudit.IV1_20.repExists : IGBlueprintAudit.IV1_20.RepExists := fun c => by
  obtain ⟨p, hp⟩ := IGBlueprint.Lib.N4_3Rep.hasRep c
  exact ⟨p, hp, fun q hq => IGBlueprint.Lib.CurveRepMeasurable.injOn_ofRaw hq.2 hp.2 (hq.1.trans hp.1.symm)⟩

open IGBlueprintAudit.IV1_20

theorem IGBlueprintAudit.IV1_20.lawsExist (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : LawsExist q ρ μ := by
  refine ⟨fun ν a ha => ?_, IGBlueprint.Lib.N20_0.existsUnique_planeLaw hq hρ,
    (IGBlueprint.n20_1 q ρ μ hq hρ).2, ?_⟩
  · obtain ⟨P, hP⟩ := IGBlueprint.Lib.N21_1Pair.exists_radialLaw_all (μ := ν) hq ha
    exact ⟨P, hP, fun P' hP' => IGBlueprint.Lib.N21_1Pair.radialLaw_unique hq hP' hP⟩
  · exact IGBlueprint.Lib.N24_5.measurable_pathM.aemeasurable.congr
      ((IGBlueprint.Lib.N74_3Fin.ae_ray μ hq hρ).mono fun _ h =>
        (IGBlueprint.Lib.N24_5.path_eq_pathM (IGBlueprint.Lib.N24_5.mem_regSet h.1 h.2)).symm)

/-! ## Theorems -/

theorem IGBlueprintAudit.iv_1_20 (q ρ μ : ℝ)
    (h : (0 < q ∧ q < 4 ∧ -2 < ρ) ∨ (4 < q ∧ q ≤ 8 ∧ q/2-4 ≤ ρ)) :
    IGBlueprintAudit.IV1_20.LawsExist q ρ μ ∧ IGBlueprintAudit.IV1_20.LawsExist q ρ (-μ) ∧
    Measurable invertedReverse ∧ Measurable (conjugateCurve ∘ invertedReverse) ∧
    IGBlueprintAudit.IV1_20.RepExists ∧
    ordinaryReverse q ρ μ := by
  have hq : 0 < q ∧ -2 < ρ := by
    rcases h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
    · exact ⟨h1, h3⟩
    · exact ⟨by linarith, by linarith⟩
  have hi : Measurable invertedReverse := IGBlueprint.Lib.N77_2Fin.meas_inv
  have hc : Measurable conjugateCurve := IGBlueprint.Lib.N61_1.measurable_cmap
    (Complex.conjCLE.toHomeomorph.onePointCongr).continuous
  exact ⟨IGBlueprintAudit.IV1_20.lawsExist q ρ μ hq.1 hq.2,
    IGBlueprintAudit.IV1_20.lawsExist q ρ (-μ) hq.1 hq.2, hi, hc.comp hi,
    IGBlueprintAudit.IV1_20.repExists, IGBlueprint.n76_6 q ρ μ h⟩
