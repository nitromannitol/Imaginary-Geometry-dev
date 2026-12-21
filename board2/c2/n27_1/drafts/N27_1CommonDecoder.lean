import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N4_1Seg

/-! Node 27.1 (board draft, igc-c2): one decoder for every ray step on a nest.

The decoder `G` that `Opening.tested` supplies depends on the conditional law, but its first
clause says the law of the ray read is `Equivalent` to the model experiment. So any measurable
`G` decoding the model experiment a.s. also decodes the ray read a.s.
(`ae_decode_of_equivalent`, `ae_decode_of_tested`). `Measure.map` of a non-AEMeasurable map is a
Dirac mass in this Mathlib, so the experiment map's a.e. measurability (`N4_1.experiment_aemeasurable`)
is used. Combined with `Launch41` (4.1 clause 1,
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
theorem ae_decode_experiment {N : Nest} (hN : N.valid) {q : ℝ} (hq : 0 < q) {A : Launch}
    (hAv : A.valid N) {G : Fld N.middle.inside → Curve}
    (hG : Measurable G) (hA : A.agreement N q G) :
    ∀ᵐ y ∂A.experiment N q, G y.2 = y.1 := by
  unfold Launch.experiment
  have hf := N4_1.experiment_aemeasurable hN hAv hq
  have hs : MeasurableSet {y : Curve × Fld N.middle.inside | G y.2 = y.1} :=
    measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
  rw [ae_map_iff hf hs]
  exact hA.1

/-- **Two decoders of one experiment agree on the experiment.** -/
theorem ae_decoders_eq {F : Type} [MeasurableSpace F] {M : Measure (Curve × F)}
    {G G' : F → Curve} (h : ∀ᵐ y ∂M, G y.2 = y.1) (h' : ∀ᵐ y ∂M, G' y.2 = y.1) :
    ∀ᵐ y ∂M, G' y.2 = G y.2 := by
  filter_upwards [h, h'] with y hy hy' using hy'.trans hy.symm

/-- **A decoder of a matching launch decodes the model's experiment.** If `B` matches the model
on `N` (both valid), and `G'` decodes `B`'s experiment, then `G'` decodes the model's
experiment a.s. -/
theorem ae_decode_model_of_launch41 {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {N : Nest}
    (hN : N.valid)
    {A B : Launch} (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N k B)
    {G' : Fld N.middle.inside → Curve} (hG' : ∀ᵐ y ∂B.experiment N k, G' y.2 = y.1) :
    ∀ᵐ y ∂A.experiment N k, G' y.2 = y.1 := by
  obtain ⟨hE, G, hGm, hGA, hGB⟩ := h41 N A B hN hA hB hAB
  have hdA := ae_decode_experiment hN hk hA hGm hGA
  have hdB := ae_decode_experiment hN hk hB hGm hGB
  -- on B's experiment G' = G; transfer to A's experiment, where G decodes.
  have hEq : ∀ᵐ y ∂B.experiment N k, G' y.2 = G y.2 := ae_decoders_eq hdB hG'
  have hEqA : ∀ᵐ y ∂A.experiment N k, G' y.2 = G y.2 := hE.1.ae_le hEq
  filter_upwards [hEqA, hdA] with y h1 h2 using h1.trans h2

/-- **The ray-step decoder.** If the ray read's law `J` is tested on `(o, N)`, `B` is a valid
launch matching the model, and `G'` decodes `B`'s experiment, then `G'` decodes `J` a.s. -/
theorem ae_decode_of_tested {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening} {N : Nest}
    (hN : N.valid) {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    (hmod : o.model.valid N) {B : Launch} (hB : B.valid N) (hmB : o.model.matchesOn N k B)
    {G' : Fld N.middle.inside → Curve} (hG' : ∀ᵐ y ∂B.experiment N k, G' y.2 = y.1) :
    ∀ᵐ y ∂J, G' y.2 = y.1 :=
  ae_decode_of_equivalent ht.1 (ae_decode_model_of_launch41 hk h41 hN hmod hB hmB hG')

/-- **The bare restart graph decodes the bare identity launch.** This is the converse of
`N4_6.exists_atOpening`: `atOpening` is restriction-level decoding, and `localField_id` and
`segment_id` identify it with the identity launch's experiment. -/
theorem ae_decode_idLaunch {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    ∀ᵐ y ∂(N4_6.idLaunch .bare).experiment N k, G y.2 = y.1 := by
  have hB := N4_6.idLaunch_valid hN N4_6.ready_bare
  unfold Launch.experiment
  have hf := N4_1.experiment_aemeasurable hN hB hk
  have hs : MeasurableSet {y : Curve × Fld N.middle.inside | G y.2 = y.1} :=
    measurableSet_eq_fun (hG.1.comp measurable_snd) measurable_fst
  rw [ae_map_iff hf hs]
  filter_upwards [hG.2, N4_1.ae_paired_geom hk N4_6.ready_bare.1] with x hx hg
  show G ((N4_6.idLaunch .bare).localField N k x.2) = (N4_6.idLaunch .bare).segment N x.1
  rw [N4_6.localField_id hN k .bare, N4_6.segment_id hN N4_6.ready_bare hg.1 hg.2]
  exact hx

/-- **The uniform ray-step decoder.** On a nest where the model launch is valid and matches the
bare identity launch, the bare 4.6 opening graph decodes every tested ray read a.s. The graph is
one per nest, independent of the conditional law, the opening word and the stop. -/
theorem ae_decode_ray_step {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening} {N : Nest}
    (hN : N.valid) {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    (hmod : o.model.valid N) (hmB : o.model.matchesOn N k (N4_6.idLaunch .bare))
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    ∀ᵐ y ∂J, G y.2 = y.1 :=
  ae_decode_of_tested hk h41 hN ht hmod (N4_6.idLaunch_valid hN N4_6.ready_bare) hmB
    (ae_decode_idLaunch hk hN hG)

end IGBlueprint.Lib.N27_1
