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

/-- `ae_decode_idLaunch` for any ready word. -/
theorem ae_decode_idLaunch_word {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) {w : Word}
    (hw : w.ready) {G : Fld N.middle.inside → Curve} (hG : atOpening N k w G) :
    ∀ᵐ y ∂(N4_6.idLaunch w).experiment N k, G y.2 = y.1 := by
  have hB := N4_6.idLaunch_valid hN hw
  unfold Launch.experiment
  have hf := N4_1.experiment_aemeasurable hN hB hk
  have hs : MeasurableSet {y : Curve × Fld N.middle.inside | G y.2 = y.1} :=
    measurableSet_eq_fun (hG.1.comp measurable_snd) measurable_fst
  rw [ae_map_iff hf hs]
  filter_upwards [hG.2, N4_1.ae_paired_geom hk hw.1] with x hx hg
  show G ((N4_6.idLaunch w).localField N k x.2) = (N4_6.idLaunch w).segment N x.1
  rw [N4_6.localField_id hN k w, N4_6.segment_id hN hw hg.1 hg.2]
  exact hx

/-- **The ray-step decoder for a fixed ready word `w`.** -/
theorem ae_decode_ray_step_word {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening}
    {N : Nest} (hN : N.valid) {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    (hmod : o.model.valid N) {w : Word} (hw : w.ready)
    (hmB : o.model.matchesOn N k (N4_6.idLaunch w))
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k w G) :
    ∀ᵐ y ∂J, G y.2 = y.1 :=
  ae_decode_of_tested hk h41 hN ht hmod (N4_6.idLaunch_valid hN hw) hmB
    (ae_decode_idLaunch_word hk hN hw hG)

theorem wall_id (w : Word) (a : ℂ → ℝ) (x : ℝ) : (⟨w, id, a⟩ : Launch).wall x = x := by
  show (value (pt (x : ℂ))).re = x
  rfl

/-- The model launch is the identity launch of the opening word. -/
theorem model_valid {o : Opening} {N : Nest} (hN : N.valid) (hw : o.word.ready) :
    o.model.valid N :=
  N4_6.idLaunch_valid hN hw

/-- **A word with no mark in the outer flat matches the bare word** (word level; the chordal
stage words at the cap stops use this). -/
theorem idLaunch_matches_bare {w : Word} {N : Nest} (hN : N.valid) (k : ℝ) (hord : w.ordered)
    (hno : ∀ x ∈ Ioo N.outer.l N.outer.r, x ∉ Set.range w.xL ∪ Set.range w.xR) :
    (N4_6.idLaunch w).matchesOn N k (N4_6.idLaunch .bare) := by
  have hl : N.outer.l < 0 := hN.2.2.1.1
  have hr : 0 < N.outer.r := hN.2.2.1.2.1
  intro x hx
  have hwA : (N4_6.idLaunch w).wall x = x := wall_id _ _ x
  have hwB : (N4_6.idLaunch .bare).wall x = x := wall_id _ _ x
  have hnx := hno x hx
  refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, ?_⟩
  · rw [hwA, hwB]
    show x ∈ InteractingSLE.forceJumpSet w.xL w.xR ↔
      x ∈ InteractingSLE.forceJumpSet Word.bare.xL Word.bare.xR
    unfold InteractingSLE.forceJumpSet
    have hb : ∀ y, y ∉ Set.range Word.bare.xL ∪ Set.range Word.bare.xR := by
      rintro y (⟨i, -⟩ | ⟨i, -⟩)
      · exact absurd i.isLt (Nat.not_lt_zero _)
      · exact absurd i.isLt (Nat.not_lt_zero _)
    rw [mem_insert_iff, mem_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact absurd h hnx
    · rintro (h | h)
      · exact Or.inl h
      · exact absurd h (hb x)
  · intro _
    rw [hwA, hwB]
    show InteractingSLE.forceBoundaryData k w.ρL w.ρR w.xL w.xR x =
      InteractingSLE.forceBoundaryData k Word.bare.ρL Word.bare.ρR Word.bare.xL Word.bare.xR x
    have hL' : ∀ i, ¬ (x < w.xL i) := fun i hxi =>
      hno _ ⟨hx.1.trans hxi, lt_of_le_of_lt (hord.2.1 i) hr⟩ (Or.inl ⟨i, rfl⟩)
    have hR' : ∀ i, ¬ (w.xR i ≤ x) := fun i hxi =>
      hno _ ⟨lt_of_lt_of_le hl (hord.2.2.2 i), lt_of_le_of_lt hxi hx.2⟩ (Or.inr ⟨i, rfl⟩)
    haveI : IsEmpty (Fin Word.bare.left.length) := ⟨fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
    haveI : IsEmpty (Fin Word.bare.right.length) := ⟨fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
    unfold InteractingSLE.forceBoundaryData
    rw [Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (hL' i),
      Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (hR' i)]
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]

/-- **The model matches the bare identity launch** when the opening word is ordered and has no
mark location in the outer flat's interior. -/
theorem model_matches_bare {o : Opening} {N : Nest} (hN : N.valid) (k : ℝ)
    (hord : o.word.ordered)
    (hno : ∀ x ∈ Ioo N.outer.l N.outer.r, x ∉ Set.range o.word.xL ∪ Set.range o.word.xR) :
    o.model.matchesOn N k (N4_6.idLaunch .bare) :=
  idLaunch_matches_bare hN k hord hno

/-- **The uniform ray-step decoder under the family conditions.** -/
theorem ae_decode_ray_step' {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening}
    {N : Nest} (hN : N.valid) {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    (hw : o.word.ready)
    (hno : ∀ x ∈ Ioo N.outer.l N.outer.r, x ∉ Set.range o.word.xL ∪ Set.range o.word.xR)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    ∀ᵐ y ∂J, G y.2 = y.1 :=
  ae_decode_ray_step hk h41 hN ht (model_valid hN hw) (model_matches_bare hN k hw.1 hno) hG

end IGBlueprint.Lib.N27_1
