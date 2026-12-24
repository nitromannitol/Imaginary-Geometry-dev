import IGBlueprint.Lib.N59_1FinTrkFre

/-!
# Node 59.1, Step 1: the tested stages

`Tested`: what is used of the strand of a flow stage, for a fixed carrier `C`. `exists_tested`: a Borel set of full measure for every
ready word with these properties.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N62_8Fin
open N4_6LandingStop N4_6RestartActual IGBlueprint.Lib.N4_6RestartGen
open QuantumZipper (Hbar)

variable {k : ℝ} {C : Set Sample} {X : Stage} {v : Word} {g : HField} {q : ℝ≥0}

/-- What is used of a strand and its field. -/
structure Tested (k : ℝ) (C : Set Sample) (v : Word) (X : Stage) (g : HField) : Prop where
  ready : v.ready
  reg : Reg v X
  life : 0 < X.life
  self : (v, (X.path, g)) ∈ C
  rat : ∀ j : ℚ, 0 < (j : ℝ).toNNReal → (((j : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < X.life →
    Rst X (later X v (j : ℝ).toNNReal) (j : ℝ).toNNReal ∧ (X.reword v (j : ℝ).toNNReal).ordered ∧
      Reg (X.reword v (j : ℝ).toNNReal) (later X v (j : ℝ).toNNReal) ∧
        Reads k (X.reword v (j : ℝ).toNNReal) (X.active k g (j : ℝ).toNNReal)
  leaves : ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) < X.life → ∃ u : ℝ≥0, s < u ∧ u < t ∧ X.η u ∈ H
  land : ∀ s m t, X.landingEnd v s m t → Rst X (later X v t) t ∧ Reg (X.reword v t) (later X v t) ∧
    (X.reword v t).ready ∧ (X.reword v t, ((later X v t).path, X.active k g t)) ∈ C

/-- The later stage at a good time. -/
theorem later_good (hX : Reg v X) (hG : futureStage X q ∈ Gen) (hq0 : 0 < q) (hq : (q : ℝ≥0∞) < X.life)
    (ho : (X.reword v q).ordered) : Rst X (later X v q) q ∧ Reg (X.reword v q) (later X v q) := by
  have R := later_rst hX hG hq0 hq
  refine ⟨R, later_reg hX hG hq0 hq ho fun s hs t ht hst => ?_⟩
  have h1 := N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift
  have h2 : X.η (q + s) = X.η (q + t) :=
    OnePoint.coe_injective ((h1 s).symm.trans ((congrArg (fun z => X.zipChart q (pt z)) hst).trans (h1 t)))
  have h3 : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) ≤ X.life - q → ((q + u : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun hu => by
    rw [ENNReal.coe_add]
    exact (add_le_add_right hu _).trans (add_tsub_cancel_of_le hq.le).le
  exact add_left_cancel (hX.inj (h3 hs) (h3 ht) h2)

/-- **A Borel set of tested stages.** -/
theorem exists_tested (hk : flowing k) (hC : Carrier k C) : ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    (∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) ∧ ∀ v X g, (v, (X, g)) ∈ E → Tested k C v X g := by
  obtain ⟨S₁, hS₁, hR⟩ := exists_read_carrier hk.1
  have hpm : Measurable fun p : Word × (Stage × HField) => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨{p | (p.1, p.2.1) ∈ CoreSet ∧ (p.1, (Curve.ofRaw (PathMeasurable.raw p.2.1), p.2.2)) ∈ C ∧
    p ∈ timeCarrier k S₁ ∧ p ∈ restartCarrier k C}, ?_, fun w hw => ?_, ?_⟩
  · refine (hpm measurableSet_coreSet).inter (MeasurableSet.inter ?_
      ((measurableSet_timeCarrier k hS₁.1).inter (measurableSet_restartCarrier k hC.1)))
    exact (measurable_fst.prodMk ((PathMeasurable.measurable_path'.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))) hC.1
  · have h1 := N15_6.coupled_fst hk.1 hw.1
    have h2 : ∀ᵐ p ∂coupled k w, (w, p.1) ∈ CoreSet := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun a => (w, a) ∈ CoreSet) measurable_fst.aemeasurable ?_
      rw [h1]
      exact ae_coreSet hk hw
    have h3 : ∀ᵐ p ∂coupled k w, (w, (p.1.path, p.2)) ∈ C :=
      ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hw.1) (hC.2.2 w hw)
    filter_upwards [h2, h3, ae_timeCarrier hk.1 hw.1 hS₁.1 hS₁.2.2, ae_restartCarrier hk.1 hw.1 hC.1 hC.2.2]
      with p h2 h3 h4 h5
    refine ⟨h2, ?_, h4, h5⟩
    rwa [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (core_facts h2).2.1.gen)] at h3
  · rintro v X g ⟨h1, h2, h3, h4⟩
    obtain ⟨hw, hX, -, hl⟩ := core_facts h1
    have hrd : ∀ p ∈ S₁, p.1.ready := hS₁.2.1
    refine ⟨hw, hX, hl, ?_, fun j hj hjl => ?_, fun s t hst ht => stage_leaves hX hrd h3 hst ht, fun s m t ht => ?_⟩
    · rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hX.gen)]; exact h2
    · obtain ⟨a1, a2, a3⟩ := later_facts hX hrd h3 rfl hj hjl
      exact ⟨a1, a2, a3, hR _ (timeCarrier_at h3 rfl hj hjl)⟩
    · have h5 := restartCarrier_landing h4 ht
      obtain ⟨ht0, htL, j, hj⟩ := N4_6BoundaryFamily.exists_landing_stop_index hX.gen ht
      have he : landingCode (j.1 : ℝ).toNNReal j.2 X = t := (landingCode_eq h4.1.1.1.2.2 _ _).trans hj
      have hT := h4.2 j
      rw [he] at hT
      obtain ⟨hb, -⟩ := hT ht0 htL
      obtain ⟨a1, a2⟩ := later_good hX hb ht0 htL (hC.2.1 _ h5).1
      refine ⟨a1, a2, hC.2.1 _ h5, ?_⟩
      rwa [N4_6Lifted.liftedFuture_eq a1.ga a1.gb a1.Wa a1.Wb a1.a0 a1.b0 a1.pos a1.lt a1.life a1.shift] at h5

end IGBlueprint.Lib.N59_1Fin
