import IGBlueprint.Lib.N47_2FinWal
import IGBlueprint.Lib.N62_5FinAsm
import IGBlueprint.Lib.N63_6FinRoom

/-!
# Node 69.2: the walks for random boundary data

`Rdm P k old κ B f`: the data `B` are constant on the fibres of the record `old`, and on almost every fibre the field `f` has the law of the data.
`Rdm.transfer`: an almost sure property for fixed data holds for the random data, if its event is null-measurable. `Rdm.run`: the stages of a program are
measurable and good. **`Rdm.tri`**: the two walks and the path of the returned field satisfy the conditions of node 47.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (MO St Path ae_path atStage_succ st_initial bound ended_bound result_eq atStage_ended aem_field pullAdd_zero)
open IGBlueprint.Lib.N47_2Fin (mo_step mild_launch mild_of tipSteps tipSteps_valid tipPlan TriAt dual_flowing side_valid side_sub permits_mono)

attribute [-instance] curveTopology

/-- Random boundary data `B` with a field `f`. -/
structure Rdm {X : Type} [MeasurableSpace X] (P : Measure HField) (k : ℝ) (old : HField → X) (κ : X → Measure HField) (B : HField → Steps)
    (f : HField → HField) : Prop where
  given : Given P old id κ
  valid : ∀ᵐ g ∂P, (B g).valid
  word : AEMeasurable (fun g => (B g).word k 0 0) P
  fld : AEMeasurable f P
  same : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (old g), B g' = B g
  law : ∀ᵐ g ∂P, HasLawOn (κ (old g)) f (B g).law

variable {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {k : ℝ} {old : HField → X} {κ : X → Measure HField}
  {B : HField → Steps} {f : HField → HField} {v : BoundaryPlan}

/-- **Almost sure properties of fixed data hold for random data.** -/
theorem Rdm.transfer (h : Rdm P k old κ B f) {G : Steps → Prop} {q : Steps → HField → Prop} (hG : ∀ᵐ g ∂P, G (B g))
    (hq : ∀ b : Steps, b.valid → G b → ∀ᵐ ω ∂b.law, q b ω) (hN : NullMeasurableSet {g | q (B g) (f g)} P) : ∀ᵐ g ∂P, q (B g) (f g) := by
  have h1 := N36_2Fin.of_cond h.given hN (C := fun _ => True) (by
    filter_upwards [h.valid, h.same, h.law, hG] with g a1 a2 a3 a4 _
    have h2 := hq _ a1 a4
    rw [← a3.2] at h2
    filter_upwards [a2, ae_of_ae_map a3.1 h2] with g' b1 b2
    show q (B g') (f g')
    rw [b1]; exact b2)
  exact h1.mono fun g hg => hg trivial

omit [IsFiniteMeasure P] in
theorem Rdm.mo_zero (h : Rdm P k old κ B f) (v : BoundaryPlan) : MO (fun g => Outward.atStage k (B g) v (f g) 0) P := by
  refine ⟨aemeasurable_const, aemeasurable_const, aemeasurable_const, aemeasurable_const, h.word, aemeasurable_const,
    fun p _ => aemeasurable_const, h.fld.congr (Eventually.of_forall fun g => ?_)⟩
  show _ = pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) (f g)
  rw [pullAdd_zero]

/-- **The stages are measurable and good.** -/
theorem Rdm.run (h : Rdm P k old κ B f) (hk : flowing k) (hv : v.valid) (hG : ∀ᵐ g ∂P, (B g).permits k v) (m : ℕ) :
    MO (fun g => Outward.atStage k (B g) v (f g) m) P ∧
      ∀ᵐ g ∂P, St k (B g) v (Outward.atStage k (B g) v (f g) m) ∧ N42_1Fin.Launch k v (Outward.atStage k (B g) v (f g) m) := by
  have key : ∀ m, MO (fun g => Outward.atStage k (B g) v (f g) m) P → (∀ᵐ g ∂P, St k (B g) v (Outward.atStage k (B g) v (f g) m)) →
      ∀ᵐ g ∂P, N42_1Fin.Launch k v (Outward.atStage k (B g) v (f g) m) := fun m hm hs =>
    h.transfer (q := fun b g => N42_1Fin.Launch k v (Outward.atStage k b v g m)) hG
      (fun b hb hp => (ae_path hk hb hv hp).mono fun g hg => hg.launch m) (mild_launch hm (hs.mono fun _ e => mild_of e))
  induction m with
  | zero =>
    have h1 := h.mo_zero v
    have h2 : ∀ᵐ g ∂P, St k (B g) v (Outward.atStage k (B g) v (f g) 0) := h.valid.mono fun g e => st_initial hk e
    exact ⟨h1, h2.and (key 0 h1 h2)⟩
  | succ m ih =>
    have he : (fun g => Outward.atStage k (B g) v (f g) (m + 1)) = fun g => (Outward.atStage k (B g) v (f g) m).step k v :=
      funext fun g => atStage_succ m
    have h1 : MO (fun g => Outward.atStage k (B g) v (f g) (m + 1)) P := by
      rw [he]
      exact mo_step hk hv.2.1 ih.1 (ih.2.mono fun g e => mild_of e.1) (ih.2.mono fun g e => e.2)
    have h2 : ∀ᵐ g ∂P, St k (B g) v (Outward.atStage k (B g) v (f g) (m + 1)) := by
      filter_upwards [ih.2] with g e1
      rw [atStage_succ m]
      exact e1.1.step hk hv.2.2 fun i hi hr => (e1.2 i hi hr).ok
    exact ⟨h1, h2.and (key _ h1 h2)⟩

theorem Rdm.path (h : Rdm P k old κ B f) (hk : flowing k) (hv : v.valid) (hG : ∀ᵐ g ∂P, (B g).permits k v) : ∀ᵐ g ∂P, Path k (B g) v (f g) := by
  filter_upwards [ae_all_iff.2 fun m => (h.run hk hv hG m).2] with g e1 using ⟨fun m => (e1 m).1, fun m => (e1 m).2⟩

/-- **The trace of a program is measurable.** -/
theorem Rdm.walk (h : Rdm P k old κ B f) (hk : flowing k) (hv : v.valid) (hG : ∀ᵐ g ∂P, (B g).permits k v) :
    AEMeasurable (fun g => (Outward.result k (B g) v (f g)).state.past) P := by
  let := upgradeStandardBorel Curve
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun m => (h.run hk hv hG m).1.past) ?_
  filter_upwards [h.path hk hv hG] with g e1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (bound (B g) v)] with m hm
  show _ = (Outward.atStage k (B g) v (f g) m).state.past
  rw [atStage_ended hm (ended_bound hk hv.2.2 e1), result_eq hk hv.2.2 e1]

/-! ### The word of the counterflow -/

variable {K : ℝ}

theorem tip_value (hK : 4 < K) {b : Steps} (hb : b.valid) {y : ℝ} (h0 : y ≠ 0) (hy : y ∉ b.changes) :
    (tipSteps (dual K) (b.word (dual K) 0 0) 0).value y = b.value y := by
  have h2 := N5_2Fin.lim_eq_of_notMem hb hy
  have h1 : y ∉ (b.word (dual K) 0 0).marks := by
    rw [N5_2Fin.word_marks hb]
    rintro (h | h)
    · exact h0 h
    · rw [add_zero] at h
      exact h (h2.1.trans h2.2.symm)
  show (b.word (dual K) 0 0).heights (dual K) y + -0 * chi (dual K) = _
  rw [N5_2Fin.word_heights (dual_flowing hK).1 hb 0 0 h1, add_zero, h2.2]; ring

/-- The returned word depends on the word of the data only. -/
theorem inner_word (hK : 4 < K) {b : Steps} (hb : b.valid) : (tipSteps (dual K) (b.word (dual K) 0 0) 0).innerWord K = b.innerWord K := by
  have hS : ((↑b.changes : Set ℝ) ∪ {0}).Finite := (Finset.finite_toSet _).union (finite_singleton _)
  rw [N47_2Fin.Wal.inner_eq, N47_2Fin.Wal.inner_eq]
  refine N63_6Fin.word_congr_ae (N19_1Cor.retS_valid (tipSteps_valid _ _)) (N19_1Cor.retS_valid hb)
    (S := (fun y : ℝ => -y⁻¹) ⁻¹' (↑b.changes ∪ {0})) (hS.preimage fun a _ b _ e => inv_injective (neg_injective e)) (fun y hy => ?_) K
  have h1 : (tipSteps (dual K) (b.word (dual K) 0 0) 0).value (-y⁻¹) = b.value (-y⁻¹) :=
    tip_value hK hb (fun h => hy (Or.inr h)) fun h => hy (Or.inl h)
  show -(tipSteps (dual K) (b.word (dual K) 0 0) 0).value (-y⁻¹) + _ + _ = -b.value (-y⁻¹) + _ + _
  rw [h1]

omit [IsFiniteMeasure P] in
/-- **The path of the returned field is measurable.** -/
theorem Rdm.chord (h : Rdm P (dual K) old κ B f) (hK : 4 < K) :
    AEMeasurable (fun g => N47_2Fin.jointGraph ((K, (B g).innerWord K), signedIn (dual K) (f g))) P := by
  have h1 : AEMeasurable (fun g => (B g).innerWord K) P := by
    refine ((N47_2Fin.Wal.measurable_inner hK).comp_aemeasurable (h.word.prodMk (aemeasurable_const (b := (0 : ℝ))))).congr ?_
    exact h.valid.mono fun g e => inner_word hK e
  exact N47_2Fin.Wal.jointGraph_spec.1.comp_aemeasurable ((aemeasurable_const.prodMk h1).prodMk ((N48_1Fin.meas_in _).comp_aemeasurable h.fld))

/-- **The conditions of node 47.2 for random data.** -/
theorem Rdm.tri (h : Rdm P (dual K) old κ B f) (hK : 4 < K) (hG : ∀ᵐ g ∂P, (B g).permits (dual K) tipPlan) : ∀ᵐ g ∂P, TriAt K (B g) (f g) := by
  have hk := dual_flowing hK
  have hs : ∀ s : Side, ∀ᵐ g ∂P, (B g).permits (dual K) [foreverTurn s.θ s] := fun s => hG.mono fun g e => permits_mono e (side_sub s)
  have hT := (h.walk hk (side_valid .left) (hs .left)).prodMk ((h.walk hk (side_valid .right) (hs .right)).prodMk (h.chord hK))
  exact h.transfer (q := TriAt K) hG (fun b hb ha => N47_2Fin.Wal.tri_fixed hK hb ha) (N47_2Fin.Wal.um_tri.pre hT)

end IGBlueprint.Lib.N69_2Fin
