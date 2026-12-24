import IGBlueprint.Lib.N78_1FlowMeanAt
import IGBlueprint.Lib.N78_1ThinTrace
import IGBlueprint.Lib.N78_1StopUnique
import IGBlueprint.Lib.N78_1Transfer

/-! Sub-part D of 78.1 (`means_exist`): root (w3). `Mf` is replaced by `flowMean` in the cells, by uniqueness of the
stopped mean; what is left is `means_flow` (the means built from `flowMean`) and the two words on `flowMean`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The trace of a run stopped on reaching a closed set has no area. -/
theorem stopped_trace_null {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (w : Word) (hw : w.ready) (S : Set Sph) :
    ∀ᵐ x ∂paired q w, ∀ᵐ z ∂volume.restrict QuantumZipper.H, z ∉ (x.1.through S).finiteTrace := by
  have hprob : IsProbabilityMeasure (paired q w) := Lib.N4_5K.isProb_paired ⟨hq.1, hq.2.le⟩ hw
  have hthin := thin_trace q hq.1 hq.2 w hw.1 hw
  have h1 : ∀ᵐ x ∂paired q w, ∀ j : ℕ, volume (x.1.finiteTrace ∩ Lib.N78_1Small.box j) = 0 := by
    rw [ae_all_iff]
    intro j
    have h2 := hthin _ (Lib.N78_1Small.isCompact_box j) (Lib.N78_1Small.box_subset_H j)
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with x hx
    obtain ⟨α, C, hα, hC⟩ := hx
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * ε ^ α)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun ε : ℝ => C * ε ^ α) (𝓝[>] 0) (𝓝 (C * (0 : ℝ) ^ α)) :=
        ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul C
      rw [Real.zero_rpow hα.ne', mul_zero] at h3
      simpa using ENNReal.tendsto_ofReal h3
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le'
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    refine le_trans (measure_mono fun z hz => ?_) (hC ε hε)
    exact ⟨hz.2, z, hz.1, by simpa using hε.1.le⟩
  filter_upwards [h1] with x hx
  rw [ae_restrict_iff' QuantumZipper.isOpen_H.measurableSet, ae_iff]
  refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null hx)
  obtain ⟨hzH, hzT⟩ := Classical.not_imp.1 hz
  obtain ⟨j, hj⟩ := Lib.N78_1Small.exists_box isCompact_singleton (singleton_subset_iff.2 hzH)
  have htr : (x.1.through S).trace ⊆ x.1.trace :=
    (Lib.N15_3G1Cut.trace_through_subset x.1 S).trans
      (image_mono (Icc_subset_Icc_right (Lib.N15_3G1Cut.firstTime_mem x.1 S).2))
  exact mem_iUnion.2 ⟨j, htr (not_not.1 hzT), hj rfl⟩

/-- A stopped mean is the explicit one, under the law of the stopped curve. -/
theorem stoppedMean_eq {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (w : Word) (hw : w.ready) (S : Set Sph)
    (hS : IsClosed S) (M : Curve → ℂ → ℝ) (hM : StoppedMean q w S M) :
    ∀ᵐ c ∂(paired q w).map (fun x => x.1.through S),
      ∀ᵐ z ∂volume.restrict QuantumZipper.H, M c z = flowMean q w c z := by
  have hprob : IsProbabilityMeasure (paired q w) := Lib.N4_5K.isProb_paired ⟨hq.1, hq.2.le⟩ hw
  have hc : Measurable fun x : Curve × HField => x.1.through S :=
    (Lib.N37_3.measurable_through hS).comp measurable_fst
  have hF := flowMean_stopped q hq.1 hq.2 w hw S hS
  refine Lib.N78_1Transfer.ae_map_of_ae _ _ hc _ ?_
  have h1 := Lib.N78_1Unique.unique (paired q w) _ hc M (flowMean q w) hM.1 hF.1 hM.2.1 hF.2.1 hM.2.2 hF.2.2
  filter_upwards [h1, stopped_trace_null hq w hw S] with x hx hx0
  have h2 : ∀ᵐ z ∂volume.restrict QuantumZipper.H, z ∈ QuantumZipper.H :=
    ae_restrict_mem QuantumZipper.isOpen_H.measurableSet
  filter_upwards [hx0, h2] with z hz hzH
  exact hx ⟨hzH, hz⟩

/-- In the cells, `Mf` at the moving piece is `flowMean`. -/
theorem cells_flow {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (Mf : Word → Set Sph → Curve → ℂ → ℝ)
    (hMf : ∀ w S, w.ready → IsClosed S → StoppedMean q w S (Mf w S))
    {V : Set ℂ} {W : Curve → Set ℂ} (ν : Measure Curve) (C : Cells q V W ν) :
    ∀ᵐ B ∂ν, ∀ i, ∀ᵐ x ∂volume.restrict (C.U i),
      Mf (C.w i) (C.S i) (C.X i B) (C.g i x) = flowMean q (C.w i) (C.X i B) (C.g i x) := by
  have := C.countable
  rw [ae_all_iff]
  intro i
  have h1 := stoppedMean_eq hq (C.w i) (C.ready i) (C.S i) (C.closed i) _
    (hMf _ _ (C.ready i) (C.closed i))
  rw [← C.law i] at h1
  filter_upwards [ae_of_ae_map (C.meas i).aemeasurable h1] with B hB
  exact Lib.N78_1Transfer.ae_comp_chart QuantumZipper.isOpen_H.measurableSet (C.f i) (C.g i) (C.hf i).diffOn
    (C.isOpen i).measurableSet (fun z hz => (C.hg i).image_eq ▸ mem_image_of_mem _ hz) (C.fg i) _ hB

/-- The means built from `flowMean`: the held mean, the mean off both paths, and all of `means_exist` with
`flowMean` in the cells. -/
theorem means_flow (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (m : Bool → Held → ℂ → ℝ) (mP : AnnularCut × DirectedPair → ℂ → ℝ) (G : Bool → Set Held)
      (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, FieldData (heldDomain z) (m j z)) ∧ (∀ w ∈ GP, FieldData (pairDomain w) (mP w)) ∧
      (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧ Measurable (fun w => regular ⊤ (mP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧ y.1 = y.2.1.outer ∧ y.2.1.marked ∧
            y.2.1.takesRight p {w | y.2.1.logPoint w ∈ y.2.1.region \ y.2.2.trace}
              (fun w => m j y (value (y.2.1.logPoint w)) - AnnularCut.γ p * (y.2.1.diskLift w).im -
                chi p.q * y.2.1.diskTurn w)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧
              (∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP) ∧
              ∀ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1))
                  (fun B => pairDomain (z.1, pairAt j z.2.2 B)) (κ (z.1, z.2.2))) (ch : C.ι → Chamber),
                Canon z.1 p z.2.2 (!j) C ch →
                  (∀ᵐ B ∂κ (z.1, z.2.2), (∀ i, ∀ᵐ x ∂volume.restrict (C.U i),
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x +
                        (flowMean p.q (C.w i) (C.X i B) (C.g i x) - (C.w i).mean p.q (C.g i x))) ∧
                    ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i →
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x) ∧
                  LocallyIntegrable (m j (z.1.outer, z.1, z.2.1)) ∧
                  ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (mP (z.1, pairAt j z.2.2 B)) := by
  sorry

theorem means_exist_of_flow (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (m : Bool → Held → ℂ → ℝ) (mP : AnnularCut × DirectedPair → ℂ → ℝ) (G : Bool → Set Held)
      (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, FieldData (heldDomain z) (m j z)) ∧ (∀ w ∈ GP, FieldData (pairDomain w) (mP w)) ∧
      (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧ Measurable (fun w => regular ⊤ (mP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (Mf : Word → Set Sph → Curve → ℂ → ℝ),
        (∀ w S, w.ready → IsClosed S → StoppedMean p.q w S (Mf w S)) →
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧ y.1 = y.2.1.outer ∧ y.2.1.marked ∧
            y.2.1.takesRight p {w | y.2.1.logPoint w ∈ y.2.1.region \ y.2.2.trace}
              (fun w => m j y (value (y.2.1.logPoint w)) - AnnularCut.γ p * (y.2.1.diskLift w).im -
                chi p.q * y.2.1.diskTurn w)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧
              (∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP) ∧
              ∀ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1))
                  (fun B => pairDomain (z.1, pairAt j z.2.2 B)) (κ (z.1, z.2.2))) (ch : C.ι → Chamber),
                Canon z.1 p z.2.2 (!j) C ch →
                  (∀ᵐ B ∂κ (z.1, z.2.2), (∀ i, ∀ᵐ x ∂volume.restrict (C.U i),
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x +
                        (Mf (C.w i) (C.S i) (C.X i B) (C.g i x) - (C.w i).mean p.q (C.g i x))) ∧
                    ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i →
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x) ∧
                  LocallyIntegrable (m j (z.1.outer, z.1, z.2.1)) ∧
                  ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (mP (z.1, pairAt j z.2.2 B)) := by
  have hq : p.q ∈ Ioo (0 : ℝ) 4 := hp.1
  obtain ⟨m, mP, G, GP, h1, h2, h3, h4, h5, h6, h7, h8, H⟩ := means_flow p P hp hP u hu δ hm ht
  refine ⟨m, mP, G, GP, h1, h2, h3, h4, h5, h6, h7, h8, fun Mf hMf J hJ e S D hae j => ?_⟩
  obtain ⟨ha, hb⟩ := H J hJ e S D hae j
  refine ⟨ha, fun ρ κ hML => ?_⟩
  filter_upwards [hb ρ κ hML] with z hz hpos
  obtain ⟨hzG, hzP, hmeans⟩ := hz hpos
  refine ⟨hzG, hzP, fun C ch hC => ?_⟩
  obtain ⟨hmn, hint, hint'⟩ := hmeans C ch hC
  have := hML.2.1 (z.1, z.2.2)
  refine ⟨?_, hint, hint'⟩
  filter_upwards [hmn, cells_flow hq Mf hMf (κ (z.1, z.2.2)) C] with B h1 h2
  refine ⟨fun i => ?_, h1.2⟩
  filter_upwards [h1.1 i, h2 i] with x hx hx'
  rw [hx, hx']

end IGBlueprint.E3
