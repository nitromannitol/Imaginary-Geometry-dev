import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.CurveBorel

/-! Node 27.1 (board draft, igc-c2): one decoder for every ray step on a nest.

The decoder `G` that `Opening.tested` supplies depends on the conditional law, but its first
clause says the law of the ray read is `Equivalent` to the model experiment. So any measurable
`G` decoding the model experiment a.s. also decodes the ray read a.s.
(`ae_decode_of_equivalent`, `ae_decode_of_tested`). Combined with `Launch41` (4.1 clause 1,
proved), every decoder of a launch matching the model also decodes the model. The uniform 4.6
graph `G_N` (`atOpening N k .bare`) therefore decodes ray steps on nests where the model matches
the bare identity launch. This removes the dependence of the step decoder on the conditional law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- **A.s. decoding transfers along equivalence.** No measurability is needed. -/
theorem ae_decode_of_equivalent {F : Type} [MeasurableSpace F] {J M : Measure (Curve × F)}
    (hJM : Equivalent J M) {G : F → Curve} (hM : ∀ᵐ y ∂M, G y.2 = y.1) :
    ∀ᵐ y ∂J, G y.2 = y.1 :=
  hJM.1.ae_le hM

/-- **A launch's agreement decodes its experiment a.s.** -/
theorem ae_decode_experiment {N : Nest} {q : ℝ} {A : Launch} {G : Fld N.middle.inside → Curve}
    (hG : Measurable G) (hA : A.agreement N q G) :
    ∀ᵐ y ∂A.experiment N q, G y.2 = y.1 := by
  unfold Launch.experiment
  by_cases hf : AEMeasurable (fun x : Curve × HField => (A.segment N x.1, A.localField N q x.2))
    (paired q A.word)
  · have hs : MeasurableSet {y : Curve × Fld N.middle.inside | G y.2 = y.1} :=
      measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
    rw [ae_map_iff hf hs]
    exact hA.1
  · rw [Measure.map_of_not_aemeasurable hf]
    exact ae_zero _

/-- **Two decoders of one experiment agree on the experiment.** -/
theorem ae_decoders_eq {F : Type} [MeasurableSpace F] {M : Measure (Curve × F)}
    {G G' : F → Curve} (h : ∀ᵐ y ∂M, G y.2 = y.1) (h' : ∀ᵐ y ∂M, G' y.2 = y.1) :
    ∀ᵐ y ∂M, G' y.2 = G y.2 := by
  filter_upwards [h, h'] with y hy hy' using hy'.trans hy.symm

/-- **A decoder of a matching launch decodes the model's experiment.** If `B` matches the model
on `N` (both valid), and `G'` decodes `B`'s experiment, then `G'` decodes the model's
experiment a.s. -/
theorem ae_decode_model_of_launch41 {k : ℝ} (h41 : N4_6.Launch41 k) {N : Nest} (hN : N.valid)
    {A B : Launch} (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N k B)
    {G' : Fld N.middle.inside → Curve} (hG' : ∀ᵐ y ∂B.experiment N k, G' y.2 = y.1) :
    ∀ᵐ y ∂A.experiment N k, G' y.2 = y.1 := by
  obtain ⟨hE, G, hGm, hGA, hGB⟩ := h41 N A B hN hA hB hAB
  have hdA := ae_decode_experiment hGm hGA
  have hdB := ae_decode_experiment hGm hGB
  -- on B's experiment G' = G; transfer to A's experiment, where G decodes.
  have hEq : ∀ᵐ y ∂B.experiment N k, G' y.2 = G y.2 := ae_decoders_eq hdB hG'
  have hEqA : ∀ᵐ y ∂A.experiment N k, G' y.2 = G y.2 := hE.1.ae_le hEq
  filter_upwards [hEqA, hdA] with y h1 h2 using h1.trans h2

/-- **The ray-step decoder.** If the ray read's law `J` is tested on `(o, N)`, `B` is a valid
launch matching the model, and `G'` decodes `B`'s experiment, then `G'` decodes `J` a.s. -/
theorem ae_decode_of_tested {k : ℝ} (h41 : N4_6.Launch41 k) {o : Opening} {N : Nest}
    (hN : N.valid) {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    (hmod : o.model.valid N) {B : Launch} (hB : B.valid N) (hmB : o.model.matchesOn N k B)
    {G' : Fld N.middle.inside → Curve} (hG' : ∀ᵐ y ∂B.experiment N k, G' y.2 = y.1) :
    ∀ᵐ y ∂J, G' y.2 = y.1 :=
  ae_decode_of_equivalent ht.1 (ae_decode_model_of_launch41 h41 hN hmod hB hmB hG')

end IGBlueprint.Lib.N27_1
