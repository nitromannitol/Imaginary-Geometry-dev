import IGBlueprint.Lib.N78_MyeFlo
import IGBlueprint.Lib.N78_KmeEnd
import IGBlueprint.Lib.N78_MhqFin

/-!
# Node 78.1, the means: `means_exist` from the leaves

Taken over from the other group (team/w3, commit 627cb14e, `Lib/N78_1MeansRoot.lean`), text and names unchanged, in the name space of this prefix.. Changes: `stopped_trace_null` from `N78_Mhq.ae_off`; `flowMean_stopped` is
`N78_Kme.flowMean_stopped`; `means_flow` is `means_flow_of_parts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3

variable (H : Leaves) (p : PairParameters) (P : Measure DirectedPair)

/-- The trace of a run stopped on reaching a closed set has no area. -/
theorem stopped_trace_null {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (w : Word) (hw : w.ready) (S : Set Sph) (hS : IsClosed S) :
    ∀ᵐ x ∂paired q w, ∀ᵐ z ∂volume.restrict QuantumZipper.H, z ∉ (x.1.through S).finiteTrace := by
  have hP : IsProbabilityMeasure (paired q w) := N4_1.isProbabilityMeasure_paired hq.1 hw.1
  have hT : Measurable fun x : Curve × HField => x.1.through S := (N37_3.measurable_through hS).comp measurable_fst
  have hP' : IsProbabilityMeasure ((paired q w).map fun x => x.1.through S) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hP
  refine ae_of_ae_map hT.aemeasurable (p := fun c => ∀ᵐ z ∂volume.restrict QuantumZipper.H, z ∉ c.finiteTrace) ?_
  refine (N78_Mhq.off_swap _ _ ?_).mono fun c hc => hc.mono fun z hz => hz.2
  filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hz
  have hms : MeasurableSet {c : Curve | z ∈ (N4_5K.offTr c : Set ℂ)} := (measurable_id.prodMk measurable_const) N78_Kmv.measurable_off
  rw [ae_map_iff hT.aemeasurable hms]
  exact (N78_Mhq.ae_off (S := S) hq hw hz).mono fun x hx => ⟨hz, hx⟩

/-- A stopped mean is the explicit one, under the law of the stopped curve. -/
theorem stoppedMean_eq {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (w : Word) (hw : w.ready) (S : Set Sph)
    (hS : IsClosed S) (M : Curve → ℂ → ℝ) (hM : StoppedMean q w S M) :
    ∀ᵐ c ∂(paired q w).map (fun x => x.1.through S),
      ∀ᵐ z ∂volume.restrict QuantumZipper.H, M c z = flowMean q w c z := by
  have hprob : IsProbabilityMeasure (paired q w) := N4_1.isProbabilityMeasure_paired hq.1 hw.1
  have hc : Measurable fun x : Curve × HField => x.1.through S :=
    (N37_3.measurable_through hS).comp measurable_fst
  have hF := N78_Kme.flowMean_stopped q hq.1 hq.2 w hw S hS
  refine ae_map_of_ae _ _ hc _ ?_
  have h1 := unique (paired q w) _ hc M (flowMean q w) hM.1 hF.1 hM.2.1 hF.2.1 hM.2.2 hF.2.2
  filter_upwards [h1, stopped_trace_null hq w hw S hS] with x hx hx0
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
  exact ae_comp_chart QuantumZipper.isOpen_H.measurableSet (C.f i) (C.g i) (C.hf i).diffOn
    (C.isOpen i).measurableSet (fun z hz => (C.hg i).image_eq ▸ mem_image_of_mem _ hz) (C.fg i) _ hB

include H in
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
  obtain ⟨m, mP, G, GP, h1, h2, h3, h4, h5, h6, h7, h8, HD⟩ := means_flow_of_parts H p P hp hP u hu δ hm ht
  refine ⟨m, mP, G, GP, h1, h2, h3, h4, h5, h6, h7, h8, fun Mf hMf J hJ e S D hae j => ?_⟩
  obtain ⟨ha, hb⟩ := HD J hJ e S D hae j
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

end IGBlueprint.Lib.N78_Mye
