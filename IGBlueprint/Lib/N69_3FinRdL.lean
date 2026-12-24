import IGBlueprint.Lib.N69_3FinRdr

/-!
# Node 69.3: runs for random data and a random log

`RdmL P k old κ B f ℓ`: random boundary data `B`, a field `f` and a log `ℓ`, where `B` and `ℓ` are functions of the record `old`.
`RdmL.transfer`: an almost sure property of fixed data and of a fixed log holds for the random ones. **`RdmL.path`**: the runs of a fixed plan behind the random
log are good; `RdmL.walk`: their paths are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (after pre pre_step pre_launch after_valid after_permits after_length)
open IGBlueprint.Lib.N42_1Fin (MO St Path ae_path atStage_succ st_initial bound ended_bound result_eq atStage_ended pullAdd_zero)
open IGBlueprint.Lib.N47_2Fin (mo_step mild_launch mild_of)
open IGBlueprint.Lib.N69_2Fin (Rdm)

attribute [-instance] curveTopology

/-- Random data with a random log. -/
structure RdmL {X : Type} [MeasurableSpace X] (P : Measure HField) (k : ℝ) (old : HField → X) (κ : X → Measure HField) (B : HField → Steps)
    (f : HField → HField) (ℓ : HField → WordLog) : Prop extends Rdm P k old κ B f where
  log : AEMeasurable ℓ P
  slog : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (old g), ℓ g' = ℓ g

variable {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {k : ℝ} {old : HField → X} {κ : X → Measure HField}
  {B : HField → Steps} {f : HField → HField} {ℓ : HField → WordLog} {V : BoundaryPlan}

/-- **Almost sure properties of fixed data hold for random data.** -/
theorem RdmL.transfer (h : RdmL P k old κ B f ℓ) {G : WordLog → Steps → Prop} {q : WordLog → Steps → HField → Prop} (hG : ∀ᵐ g ∂P, G (ℓ g) (B g))
    (hq : ∀ (l : WordLog) (b : Steps), b.valid → G l b → ∀ᵐ ω ∂b.law, q l b ω) (hN : NullMeasurableSet {g | q (ℓ g) (B g) (f g)} P) :
    ∀ᵐ g ∂P, q (ℓ g) (B g) (f g) := by
  have h1 := N36_2Fin.of_cond h.given hN (C := fun _ => True) (by
    filter_upwards [h.valid, h.same, h.law, hG, h.slog] with g a1 a2 a3 a4 a5 _
    have h2 := hq _ _ a1 a4
    rw [← a3.2] at h2
    filter_upwards [a2, a5, ae_of_ae_map a3.1 h2] with g' b1 b3 b2
    show q (ℓ g') (B g') (f g')
    rw [b1, b3]; exact b2)
  exact h1.mono fun g hg => hg trivial

/-- The stage `m` with the log in front. -/
def stgL (k : ℝ) (V : BoundaryPlan) (b : Steps) (l : WordLog) (h : HField) (m : ℕ) : Outward := pre l (Outward.atStage k b (after V l) h m)

theorem stgL_succ {b : Steps} {l : WordLog} {h : HField} (m : ℕ) : stgL k V b l h (m+1) = (stgL k V b l h m).step k V := by
  unfold stgL; rw [atStage_succ, pre_step]

omit [IsFiniteMeasure P] in
theorem RdmL.mo_zero (h : RdmL P k old κ B f ℓ) (V : BoundaryPlan) : MO (fun g => stgL k V (B g) (ℓ g) (f g) 0) P := by
  refine ⟨h.log.congr (Eventually.of_forall fun g => (List.append_nil _).symm), aemeasurable_const, aemeasurable_const, aemeasurable_const, h.word,
    aemeasurable_const, fun p _ => aemeasurable_const, h.fld.congr (Eventually.of_forall fun g => ?_)⟩
  show _ = pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) (f g)
  rw [pullAdd_zero]

/-- **The stages are measurable and good.** -/
theorem RdmL.run (h : RdmL P k old κ B f ℓ) (hk : flowing k) (hv : V.valid) (hG : ∀ᵐ g ∂P, (B g).permits k V) (m : ℕ) :
    MO (fun g => stgL k V (B g) (ℓ g) (f g) m) P ∧
      ∀ᵐ g ∂P, St k (B g) (after V (ℓ g)) (Outward.atStage k (B g) (after V (ℓ g)) (f g) m) ∧
        N42_1Fin.Launch k (after V (ℓ g)) (Outward.atStage k (B g) (after V (ℓ g)) (f g) m) := by
  have hmild : ∀ m g, St k (B g) (after V (ℓ g)) (Outward.atStage k (B g) (after V (ℓ g)) (f g) m) → N47_2Fin.Mild (stgL k V (B g) (ℓ g) (f g) m) :=
    fun m g e => mild_of (N47_3Fin.st_pre (l := ℓ g) (N47_3Fin.st_after.1 e))
  have key : ∀ m, MO (fun g => stgL k V (B g) (ℓ g) (f g) m) P → (∀ᵐ g ∂P, St k (B g) (after V (ℓ g)) (Outward.atStage k (B g) (after V (ℓ g)) (f g) m)) →
      ∀ᵐ g ∂P, N42_1Fin.Launch k (after V (ℓ g)) (Outward.atStage k (B g) (after V (ℓ g)) (f g) m) := fun m hm hs => by
    have h1 := h.transfer (G := fun _ b => b.permits k V) (q := fun l b g => N42_1Fin.Launch k V (stgL k V b l g m)) hG
      (fun l b hb hp => (ae_path hk hb (after_valid hv l) (after_permits hp l)).mono fun g hg => pre_launch.2 (hg.launch m))
      (mild_launch hm (hs.mono fun g e => hmild m g e))
    exact h1.mono fun g hg => pre_launch.1 hg
  induction m with
  | zero =>
    have h1 := h.mo_zero V
    have h2 : ∀ᵐ g ∂P, St k (B g) (after V (ℓ g)) (Outward.atStage k (B g) (after V (ℓ g)) (f g) 0) := h.valid.mono fun g e => st_initial hk e
    exact ⟨h1, h2.and (key 0 h1 h2)⟩
  | succ m ih =>
    have he : (fun g => stgL k V (B g) (ℓ g) (f g) (m + 1)) = fun g => (stgL k V (B g) (ℓ g) (f g) m).step k V := funext fun g => stgL_succ m
    have h1 : MO (fun g => stgL k V (B g) (ℓ g) (f g) (m + 1)) P := by
      rw [he]
      exact mo_step hk hv.2.1 ih.1 (ih.2.mono fun g e => hmild m g e.1) (ih.2.mono fun g e => pre_launch.2 e.2)
    have h2 : ∀ᵐ g ∂P, St k (B g) (after V (ℓ g)) (Outward.atStage k (B g) (after V (ℓ g)) (f g) (m + 1)) := by
      filter_upwards [ih.2] with g e1
      rw [atStage_succ m]
      exact e1.1.step hk (after_valid hv (ℓ g)).2.2 fun i hi hr => (e1.2 i hi hr).ok
    exact ⟨h1, h2.and (key _ h1 h2)⟩

/-- **The runs behind the log are good.** -/
theorem RdmL.path (h : RdmL P k old κ B f ℓ) (hk : flowing k) (hv : V.valid) (hG : ∀ᵐ g ∂P, (B g).permits k V) :
    ∀ᵐ g ∂P, Path k (B g) (after V (ℓ g)) (f g) := by
  filter_upwards [ae_all_iff.2 fun m => (h.run hk hv hG m).2] with g e1 using ⟨fun m => (e1 m).1, fun m => (e1 m).2⟩

/-- **The final state is measurable.** -/
theorem RdmL.final (h : RdmL P k old κ B f ℓ) (hk : flowing k) (hv : V.valid) (hG : ∀ᵐ g ∂P, (B g).permits k V) {β : Type} [MeasurableSpace β]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] {φ : Outward → β}
    (hφ : ∀ m, AEMeasurable (fun g => φ (Outward.atStage k (B g) (after V (ℓ g)) (f g) m)) P) :
    AEMeasurable (fun g => φ (Outward.result k (B g) (after V (ℓ g)) (f g))) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop hφ ?_
  filter_upwards [h.path hk hv hG] with g e1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (bound (B g) (after V (ℓ g)))] with m hm
  show _ = φ (Outward.atStage k (B g) (after V (ℓ g)) (f g) m)
  rw [atStage_ended hm (ended_bound hk (after_valid hv _).2.2 e1), result_eq hk (after_valid hv _).2.2 e1]

/-- The path of the run is measurable. -/
theorem RdmL.walk (h : RdmL P k old κ B f ℓ) (hk : flowing k) (hv : V.valid) (hG : ∀ᵐ g ∂P, (B g).permits k V) :
    AEMeasurable (fun g => (Outward.result k (B g) (after V (ℓ g)) (f g)).state.past) P := by
  let := upgradeStandardBorel Curve
  exact h.final hk hv hG (φ := fun c => c.state.past) fun m => (h.run hk hv hG m).1.past

/-- The last angle of the run is measurable. -/
theorem RdmL.last (h : RdmL P k old κ B f ℓ) (hk : flowing k) (hv : V.valid) (hG : ∀ᵐ g ∂P, (B g).permits k V) :
    AEMeasurable (fun g => (Outward.result k (B g) (after V (ℓ g)) (f g)).state.last) P :=
  h.final hk hv hG (φ := fun c => c.state.last) fun m => (h.run hk hv hG m).1.last

end IGBlueprint.Lib.N69_3Fin
