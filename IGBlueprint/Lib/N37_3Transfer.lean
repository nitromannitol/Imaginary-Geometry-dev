import IGBlueprint.Lib.N37_3KillK
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.AeFactor
import LQGMetric.Field.StandardBorelRange

/-! Push almost sure statements about continuous stages through the distribution of a
stopped stage. The entire stage space need not be standard Borel. The dyadic codes of
the driver, marks and trace separate the stages on the measurable set of continuous paths. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Kl

open IGBlueprint InteractingSLE.Sec2.Assembly

private def jointCode (a : Stage) : N2_3.StageCode × (ℕ → ℕ → ℂ) :=
  (N2_3.code a, fun n k => a.η (dyad n k))

private theorem measurable_jointCode : Measurable jointCode :=
  N2_3.measurable_code.prodMk (measurable_pi_iff.2 fun n =>
    measurable_pi_iff.2 fun k => PathMeasurable.measurable_eta_at _)

private theorem inj_jointCode {a b : Stage} (ha : AllCont a) (hb : AllCont b)
    (e : jointCode a = jointCode b) : a = b := by
  have h : N2_3.code a = N2_3.code b := congrArg Prod.fst e
  refine N2_3.stage_ext ?_ (N37_3Stage.eq_of_dyad_complex ha.2 hb.2 ?_)
  · rw [← N2_3.decodeDrive_code ha.1, ← N2_3.decodeDrive_code hb.1, h]
  · intro n k
    exact congrArg (fun p => p.2 n k) e

theorem ae_map_continuous_stage {P : Measure HField} [IsFiniteMeasure P]
    {Z : HField → Stage} (hZ : AEMeasurable Z P)
    (hc : ∀ᵐ h ∂P, AllCont (Z h)) {p : Stage → Prop}
    (hp : ∀ᵐ h ∂P, p (Z h)) : ∀ᵐ a ∂P.map Z, p a := by
  haveI : StandardBorelSpace N2_3.StageCode := N2_3.standardBorelSpace_stageCode
  haveI : StandardBorelSpace (ℕ → ℂ) := StandardBorelSpace.pi_countable
  haveI : StandardBorelSpace (ℕ → ℕ → ℂ) := StandardBorelSpace.pi_countable
  haveI : StandardBorelSpace (N2_3.StageCode × (ℕ → ℕ → ℂ)) := StandardBorelSpace.prod
  let r := fun c => ∀ a, AllCont a → jointCode a = c → p a
  have hr : ∀ᵐ c ∂P.map (jointCode ∘ hZ.mk Z), r c := by
    refine AeFactor.ae_map_of_ae (measurable_jointCode.comp hZ.measurable_mk) ?_
    filter_upwards [hZ.ae_eq_mk, hc, hp] with h he hc' hp' a ha he'
    change jointCode a = jointCode (hZ.mk Z h) at he'
    rw [← he] at he'
    rwa [inj_jointCode ha hc' he']
  rw [← Measure.map_map measurable_jointCode hZ.measurable_mk,
    ← Measure.map_congr hZ.ae_eq_mk] at hr
  have ha : ∀ᵐ a ∂P.map Z, AllCont a :=
    (ae_map_iff hZ measurableSet_allCont).2 hc
  filter_upwards [ha, ae_of_ae_map measurable_jointCode.aemeasurable hr] with a h1 h2
  exact h2 a h1 rfl

/-- Congruence of conditional laws for pointwise chosen versions of the kernels.
Measurability for the stopped law is inherited from the original version. -/
theorem given_on_continuous {P : Measure HField} [IsFiniteMeasure P] {Z : HField → Stage}
    {F : HField → HField} {K K' : Stage → Measure HField} (h : Given P Z F K)
    (hc : ∀ᵐ g ∂P, AllCont (Z g)) (he : ∀ᵐ g ∂P, K (Z g) = K' (Z g)) :
    Given P Z F K' := by
  have he' : K =ᵐ[P.map Z] K' := ae_map_continuous_stage h.1 hc (p := fun a => K a = K' a) he
  refine ⟨h.1, h.2.1, h.2.2.1.congr he', ?_, fun A B hA hB => ?_⟩
  · filter_upwards [he', h.2.2.2.1] with a ha hp
    rwa [← ha]
  · rw [h.2.2.2.2 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [he] with g hg
    rw [hg]

end IGBlueprint.Lib.N37_3Kl
