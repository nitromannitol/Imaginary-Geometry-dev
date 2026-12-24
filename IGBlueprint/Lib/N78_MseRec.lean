import IGBlueprint.Lib.N78_McoCon
import IGBlueprint.Lib.N78_MstStp

/-!
# Node 78.1, the Markov step: two records with kernels are one record

`kern_pair`: with `JoinReadStep`, two records of the field with kernels, whose sets are thin and attached, are together one record with a kernel. The sets
need not be apart. `stop_kern`: the boundary line stopped at a closed set is such a record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N43_5Fin (Kern)

/-! ### Attached sets -/

theorem Attached.union {A B : Set ℂ} (hA : Attached A) (hB : Attached B) : Attached (A ∪ B) := by
  have e : (pt '' (H \ (A ∪ B)))ᶜ = (pt '' (H \ A))ᶜ ∪ (pt '' (H \ B))ᶜ := by
    rw [← sdiff_inter_sdiff, ← compl_inter]
    exact congrArg compl (image_inter OnePoint.coe_injective)
  have hinf : ∀ D : Set ℂ, (OnePoint.infty : Sph) ∈ (pt '' D)ᶜ := fun D => by
    rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
  unfold Attached
  rw [e]
  exact IsConnected.union ⟨_, hinf _, hinf _⟩ hA hB

/-- A curve which starts outside the half-plane is attached. -/
theorem attached_curve {c : Curve} (h : c.start ∉ half) : Attached c.finiteTrace := by
  have e : (pt '' (H \ c.finiteTrace))ᶜ = halfᶜ ∪ c.trace := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      have h1 : (OnePoint.infty : Sph) ∉ pt '' (H \ c.finiteTrace) := by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
      have h2 : (OnePoint.infty : Sph) ∉ half := by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
      simp [h1, h2]
    | coe x =>
      have h1 : (x : Sph) ∈ pt '' (H \ c.finiteTrace) ↔ x ∈ H \ c.finiteTrace := OnePoint.coe_injective.mem_set_image
      have h2 : (x : Sph) ∈ half ↔ x ∈ H := OnePoint.coe_injective.mem_set_image
      have h3 : x ∈ c.finiteTrace ↔ (x : Sph) ∈ c.trace := Iff.rfl
      rw [mem_compl_iff, mem_union, mem_compl_iff, h1, h2, ← h3]
      show ¬ (x ∈ H ∧ x ∉ c.finiteTrace) ↔ _
      tauto
  unfold Attached
  rw [e]
  refine IsConnected.union ⟨c.start, h, ?_⟩ N15_3Acc.isConnected_compl_half ?_
  · exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  · rw [N19_2.trace_eq_range]; exact isConnected_range c.rep.continuous

theorem zero_not_half : pt 0 ∉ half := by
  rintro ⟨z, hz, h⟩
  have h1 : z = 0 := OnePoint.coe_injective h
  rw [h1] at hz
  exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)

/-- A part of a thin set is thin. -/
theorem ThinIn.mono {A B : Set ℂ} (h : A ⊆ B) (hB : ThinIn B) : ThinIn A := fun K hK hKH => by
  obtain ⟨α, C, hα, hC⟩ := hB K hK hKH
  exact ⟨α, C, hα, fun ε hε => (measure_mono (show nearSet K A ε ⊆ nearSet K B ε from fun z hz => ⟨hz.1, hz.2.imp fun y hy => ⟨h hy.1, hy.2⟩⟩)).trans (hC ε hε)⟩

/-! ### Records -/

section Records
variable {P : Measure HField} {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y']

/-- The same record in other words. -/
theorem kern_change {F : HField → Y} {S : Y → Set ℂ} {T : HField → HField} (k : Kern P F S T) {F' : HField → Y'} {S' : Y' → Set ℂ}
    (hF' : AEMeasurable F' P) (hS' : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S' y) O}) {f : Y' → Y} {f' : Y → Y'}
    (hf : Measurable f) (hf' : Measurable f') (h1 : ∀ᵐ h ∂P, f (F' h) = F h) (h2 : ∀ᵐ h ∂P, f' (F h) = F' h)
    (hS : ∀ᵐ h ∂P, S' (F' h) = S (F h)) : Kern P F' S' T := by
  have hsig : readSigma P F = readSigma P F' := le_antisymm (N26_1Fin.readSigma_mono hf h1) (N26_1Fin.readSigma_mono hf' h2)
  have hG := k.green
  rw [hsig] at hG
  exact ⟨hF', hS', by filter_upwards [k.isOpen, hS] with h a b; rw [b]; exact a,
    ⟨hG.1, hG.2.1, fun φ => (hG.2.2 φ).trans (by filter_upwards [hS] with h a; rw [a])⟩,
    by filter_upwards [k.harm, hS] with h a b; rw [b]; exact a⟩

end Records

/-- **Two records with kernels are one record with a kernel.** -/
theorem kern_pair (hJ : JoinReadStep) {q : ℝ} (hq : flowing q) {w : Word} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {F₁ : HField → Y₁} {F₂ : HField → Y₂} {S₁ : Y₁ → Set ℂ} {S₂ : Y₂ → Set ℂ} {T₁ T₂ : HField → HField} (m₁ : Measurable F₁)
    (m₂ : Measurable F₂) (k₁ : Kern (w.field q) F₁ S₁ T₁) (k₂ : Kern (w.field q) F₂ S₂ T₂)
    (hr : ∀ᵐ h ∂w.field q, (ThinIn (S₁ (F₁ h)) ∧ Attached (S₁ (F₁ h))) ∧ ThinIn (S₂ (F₂ h)) ∧ Attached (S₂ (F₂ h))) :
    ∃ M, Kern (w.field q) (fun h => (F₁ h, F₂ h)) (fun y => S₁ y.1 ∪ S₂ y.2) M := by
  obtain ⟨M, hM, k⟩ := N43_5Fin.joinStep (w.field q) (w.mean q) _ _ _ _ T₁ T₂ (N43_5Fin.mean_word _ w) (gff_word _ w) k₁ k₂
  obtain ⟨N, hN, hNe⟩ := exists_factor (m₁.prodMk m₂) k.green.1 (hJ q w _ _ _ _ T₁ T₂ M hq m₁ m₂ k₁ k₂ hr k)
  refine ⟨M, kern_change k (f := fun y => (y, N y)) (f' := Prod.fst) (m₁.prodMk m₂).aemeasurable (fun O hO hOH => ?_)
    (measurable_id.prodMk hN) measurable_fst (hNe.mono fun h a => Prod.ext rfl a.symm) (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)⟩
  convert (measurable_fst (k₁.sets O hO hOH)).inter (measurable_snd (α := Y₁) (k₂.sets O hO hOH)) using 1
  ext y
  simp only [mem_ofPred_eq, disjoint_union_left, mem_inter_iff, mem_preimage]

/-! ### The stopped boundary line -/

theorem curve_sets {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {c : Curve | Disjoint c.finiteTrace O} := by
  convert (N4_5ZR.measurableSet_meet hO).compl using 1
  ext g
  simp only [mem_ofPred_eq, mem_compl_iff, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]

/-- **The boundary line stopped at a closed set, as a record with a kernel.** -/
theorem stop_kern {q : ℝ} (hq : 0 < q) (hq4 : q < 4) {w : Word} (hw : w.ready) (hG : FieldGraph q w (graphPath q w)) {F : Set Sph}
    (hF : IsClosed F) : ∃ T, Kern (w.field q) (fun h => (graphPath q w h).through F) Curve.finiteTrace T := by
  have hP : IsProbabilityMeasure (w.field q) := N15_8Fin.isProb_field q w
  obtain ⟨hh, L', hL', hLe, hg⟩ := N78_Mst.stop_loc hq hq4 hw hG hF
  have hreg := (N78_Kme.flowMean_stopped q hq hq4 w hw F hF).2.1
  have hm : Measurable fun h : HField => (graphPath q w h, h) := hG.1.prodMk measurable_id
  rw [N78_Mst.paired_eq hq hw.1 hG] at hreg
  have hint := ae_of_ae_map hm.aemeasurable hreg
  have hsig : readSigma (w.field q) L' = readSigma (w.field q) fun h => (graphPath q w h).through F :=
    le_antisymm (N26_1Fin.readSigma_mono measurable_id (hLe.mono fun _ h => h.symm)) (N26_1Fin.readSigma_mono measurable_id hLe)
  have hle : ∀ B : Set HField, Known (w.field q) (MeasurableSpace.comap L' inferInstance) B →
      Known (w.field q) (readSigma (w.field q) L') B := by
    rintro B ⟨A, hA, h1⟩
    exact ⟨A, N42_1Fin.mem_readSigma.2 ⟨hL'.comap_le A hA, A, hA, .of_forall fun _ => Iff.rfl⟩, h1⟩
  refine ⟨fun h => regular hWin (flowMean q w (L' h)), hL'.aemeasurable.congr hLe, fun O hO _ => curve_sets hO,
    .of_forall fun h => QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _), ?_, ?_⟩
  · rw [← hsig]
    refine ⟨hg.1, fun B hB => hle _ (hg.2.1 B hB), fun φ => ?_⟩
    refine (N42_1Fin.condExp_readSigma hL' (N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).trans ?_
    filter_upwards [hg.2.2 φ, hLe] with h a b
    refine a.trans ?_
    rw [← b]; rfl
  · filter_upwards [hint, hLe] with h a b
    rw [b]
    exact ⟨_, a.2, fun φ _ => N25_2.regular_apply a.1 φ⟩

/-- The trace of the boundary line is thin. -/
theorem graph_thin {q : ℝ} (hq : 0 < q) (hq4 : q < 4) {w : Word} (hw : w.ready) (hG : FieldGraph q w (graphPath q w)) :
    ∀ᵐ h ∂w.field q, ThinIn (graphPath q w h).finiteTrace := by
  have hT := N78_Thn.thinTraceStep q hq hq4 w hw.1 hw
  have hm : Measurable fun h : HField => (graphPath q w h, h) := hG.1.prodMk measurable_id
  let K : ℕ → Set ℂ := fun j => Metric.closedBall 0 j ∩ {z | 1 / ((j : ℝ) + 1) ≤ z.im}
  have hK : ∀ j, IsCompact (K j) := fun j =>
    (isCompact_closedBall (0 : ℂ) j).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKH : ∀ j, K j ⊆ points hWin := fun j z hz => show 0 < z.im from lt_of_lt_of_le (by positivity) hz.2
  have h1 : ∀ᵐ h ∂w.field q, ∀ j, ∃ α C : ℝ, 0 < α ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace (K j) (graphPath q w h) ε) ≤ ENNReal.ofReal (C * ε ^ α) := by
    refine ae_all_iff.2 fun j => ?_
    have h2 := hT (K j) (hK j) (hKH j)
    rw [N78_Mst.paired_eq hq hw.1 hG, Measure.map_map measurable_fst hm] at h2
    exact ae_of_ae_map (measurable_fst.comp hm).aemeasurable h2
  filter_upwards [h1] with h hh A hA hAH
  obtain ⟨j, hj⟩ : ∃ j, A ⊆ K j := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, empty_subset _⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hA.exists_isMinOn hne Complex.continuous_im.continuousOn
    have hpos : 0 < z₀.im := hAH hz₀
    obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge (max R (1 / z₀.im))
    refine ⟨n, fun z hz => ⟨Metric.closedBall_subset_closedBall ((le_max_left _ _).trans hn) (hR hz), ?_⟩⟩
    have h3 : 1 / z₀.im ≤ (n : ℝ) + 1 := ((le_max_right _ _).trans hn).trans (by linarith)
    exact ((one_div_le hpos (by positivity)).1 h3).trans (hmin hz)
  obtain ⟨α, C, hα, hC⟩ := hh j
  exact ⟨α, C, hα, fun ε hε => (measure_mono (show nearSet A (graphPath q w h).finiteTrace ε ⊆ nearTrace (K j) (graphPath q w h) ε from
    fun z hz => ⟨hj hz.1, hz.2⟩)).trans (hC ε hε)⟩

end IGBlueprint.Lib.N78_Mse
