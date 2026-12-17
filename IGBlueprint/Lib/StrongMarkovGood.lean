import IGBlueprint.Lib.StrongMarkovLive
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N2_3Stage
import InteractingSLE.Spec.Restart.RetLeafTraceBorel

/-!
# Almost every stage of a stage law is good

`GoodSt` (generated, infinite lifetime, continuous driver and force points, driver started at
`0`) is not known to be measurable, because `generated` asks for a generating trace. A measurable
set `goodM ⊆ GoodSt` carries every stage experiment of a word with infinite lifetime
(`ae_goodSt`). The generation clause is read by Leo's `measurableSet_isGeneratingTrace` on the
driver and the trace, patched to `0` off the measurable set where they are continuous. The
nonnegative height and the convergence to `pole` are read on rational times (`PathMeasurable.good`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The set where the driver and the force points are continuous and the driver starts at `0`. -/
def DrvGood : Set Stage := {a | a ∈ ContStage ∧ a.W 0 = 0}

theorem measurableSet_drvGood : MeasurableSet DrvGood :=
  measurableSet_contStage.inter (measurableSet_eq_fun
    ((N2_3.measurable_drive_W_at 0).comp N2_3.measurable_toDrive) measurable_const)

/-- The driver, patched to `0` off `DrvGood`. -/
def wP (t : ℝ≥0) (a : Stage) : ℝ := if a ∈ DrvGood then a.W t else 0

/-- The trace, patched to `0` where it is not continuous. -/
def ηP (a : Stage) : ℝ≥0 → ℂ := if Continuous a.η then a.η else 0

theorem measurable_wP (t : ℝ≥0) : Measurable (wP t) :=
  Measurable.ite measurableSet_drvGood ((N2_3.measurable_drive_W_at t).comp N2_3.measurable_toDrive)
    measurable_const

theorem continuous_wP (a : Stage) : Continuous fun t => wP t a := by
  by_cases h : a ∈ DrvGood
  · simp only [wP, if_pos h]
    exact h.1.1
  · simp only [wP, if_neg h]
    exact continuous_const

theorem wP_zero (a : Stage) : wP 0 a = 0 := by
  by_cases h : a ∈ DrvGood
  · simp only [wP, if_pos h]
    exact h.2
  · simp only [wP, if_neg h]

theorem measurable_ηP (t : ℝ≥0) : Measurable fun a => ηP a t := by
  have e : (fun a => ηP a t) = fun a => if Continuous a.η then a.η t else 0 := by
    funext a
    by_cases h : Continuous a.η
    · simp only [ηP, if_pos h]
    · simp only [ηP, if_neg h, Pi.zero_apply]
  rw [e]
  exact Measurable.ite PathMeasurable.measurableSet_cont (PathMeasurable.measurable_eta_at t)
    measurable_const

theorem continuous_ηP (a : Stage) : Continuous (ηP a) := by
  by_cases h : Continuous a.η
  · simp only [ηP, if_pos h]
    exact h
  · simp only [ηP, if_neg h]
    exact continuous_const

/-- **A measurable set of good stages.** -/
def goodM : Set Stage :=
  {a | a ∈ DrvGood ∧ a ∈ PathMeasurable.good ∧ a.life = ⊤ ∧
    InteractingSLE.IsGeneratingTrace (fun t => wP t a) a.life (ηP a) ∧
    ∀ q : ℚ, 0 ≤ (a.η (q : ℝ).toNNReal).im}

theorem measurableSet_goodM : MeasurableSet goodM := by
  have hgen : MeasurableSet {a : Stage |
      InteractingSLE.IsGeneratingTrace (fun t => wP t a) a.life (ηP a)} :=
    InteractingSLE.Restart.RetLeaf.measurableSet_isGeneratingTrace measurable_wP continuous_wP
      wP_zero PathMeasurable.measurable_life measurable_ηP continuous_ηP
  refine measurableSet_setOf.2 (Measurable.and (measurableSet_setOf.1 measurableSet_drvGood)
    (Measurable.and (measurableSet_setOf.1 PathMeasurable.measurableSet_good)
    (Measurable.and (measurableSet_setOf.1
      (PathMeasurable.measurable_life (measurableSet_singleton ⊤)))
    (Measurable.and (measurableSet_setOf.1 hgen) (Measurable.forall fun q => ?_)))))
  exact measurableSet_setOf.1 (measurableSet_le measurable_const
    (Complex.measurable_im.comp (PathMeasurable.measurable_eta_at _)))

theorem im_nonneg_of_rat {f : ℝ≥0 → ℂ} (hf : Continuous f) (h : ∀ q : ℚ, 0 ≤ (f (q : ℝ).toNNReal).im)
    (t : ℝ≥0) : 0 ≤ (f t).im := by
  let g : ℝ → ℝ := fun s => (f s.toNNReal).im
  have hg : Continuous g := Complex.continuous_im.comp (hf.comp continuous_real_toNNReal)
  have hC : IsClosed {s : ℝ | 0 ≤ g s} := isClosed_le continuous_const hg
  have hsub : closure (range ((↑) : ℚ → ℝ)) ⊆ {s | 0 ≤ g s} :=
    hC.closure_subset_iff.2 (by rintro _ ⟨q, rfl⟩; exact h q)
  have := hsub (Rat.denseRange_cast (t : ℝ))
  simpa [g] using this

/-- **`goodM` lies in `GoodSt`.** -/
theorem goodM_sub : goodM ⊆ GoodSt := by
  rintro a ⟨hd, hg, hl, hgen, him⟩
  have hη : Continuous a.η := hg.1
  have e1 : (fun t => wP t a) = a.W := by
    funext t
    simp only [wP, if_pos hd]
  have e2 : ηP a = a.η := by simp only [ηP, if_pos hη]
  rw [e1, e2] at hgen
  refine ⟨⟨hgen, fun t _ => im_nonneg_of_rat hη him t, fun t ht => ?_, fun _ => ?_⟩, hl, hd.1, hd.2⟩
  · rw [hl] at ht
    exact absurd ht (by simp)
  · have h := PathMeasurable.tendsto_of_good hg
    have hp : a.endPoint = pole := by simp [Stage.endPoint, hl]
    rw [hp] at h
    exact h

/-- **Every generated stage of infinite lifetime with continuous paths started at `0` is in
`goodM`.** -/
theorem mem_goodM {a : Stage} (ha : a ∈ GoodSt) : a ∈ goodM := by
  obtain ⟨hgen, hl, hc, h0⟩ := ha
  have hd : a ∈ DrvGood := ⟨hc, h0⟩
  have hg := PathMeasurable.good_of_generated hgen
  have e1 : (fun t => wP t a) = a.W := by
    funext t
    simp only [wP, if_pos hd]
  have e2 : ηP a = a.η := by simp only [ηP, if_pos hg.1]
  refine ⟨hd, hg, hl, ?_, fun q => ?_⟩
  · rw [e1, e2]
    exact hgen.1
  · refine hgen.2.1 _ ?_
    rw [hl]
    exact le_top

/-- **(G) Almost every stage of a stage law is good**, for an ordered word with infinite
lifetime. -/
theorem ae_goodSt {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∀ᵐ a ∂stageLaw K w, a ∈ GoodSt := by
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, hrun, -, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hEv⟩, hfrz⟩ := id hrun
  have hlife := N15_2.life_eq_top_of_neg hL hR hrun
  have hM : ∀ᵐ a ∂stageLaw K w, a ∈ goodM := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ goodM) hXm.aemeasurable measurableSet_goodM]
    filter_upwards [hfrz, hlife, hEv.2.2.2.2.2] with ω h1 h2 hp
    exact mem_goodM ⟨h1.2, h2, ⟨h1.1.1, h1.1.2.1⟩, hp.1⟩
  filter_upwards [hM] with a ha using goodM_sub ha

/-! ### The restart theorems without the goodness hypothesis -/

theorem bare_sumL : -2 < ∑ i, min (Word.bare.ρL i) 0 := by
  have e : ∑ i, min (Word.bare.ρL i) 0 = 0 := by
    haveI : IsEmpty (Fin Word.bare.left.length) := ⟨fun i => absurd i.2 (Nat.not_lt_zero _)⟩
    exact Finset.sum_of_isEmpty _
  rw [e]
  norm_num

theorem bare_sumR : -2 < ∑ i, min (Word.bare.ρR i) 0 := by
  have e : ∑ i, min (Word.bare.ρR i) 0 = 0 := by
    haveI : IsEmpty (Fin Word.bare.right.length) := ⟨fun i => absurd i.2 (Nat.not_lt_zero _)⟩
    exact Finset.sum_of_isEmpty _
  rw [e]
  norm_num

/-- **The restart property of a chordal law at a prefix stop**, for a word with infinite
lifetime (`restart_chordal` with (G) discharged). -/
theorem restart_chordal_of_neg {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR' : -2 < ∑ i, min (w.ρR i) 0)
    {S : PrefixStop} (hS : S.Valid) {Λ : Curve → Measure Curve}
    (hΛ : ∀ᵐ a ∂stageLaw K w, a.path ∈ S.live →
      chordal K (a.reword w (hitE S a).toNNReal) = Λ (S.cut a.path))
    {R : Curve → SphereMap → Measure Curve → Prop}
    (hR : ∀ᵐ a ∂stageLaw K w, a.path ∈ S.live →
      R (S.cut a.path) (segChart (S.cut a.path)) (Λ (S.cut a.path)))
    (hR0 : R c0 id (chordal K w)) :
    IGBlueprint.Conditional ((chordal K w).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        R c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν) :=
  restart_chordal hK hw (ae_goodSt hK hw hL hR') hS hΛ hR hR0

/-- **The restart property of the bare chordal law at every valid prefix stop.** -/
theorem restart_bare_of_pos {K : ℝ} (hK : 0 < K) {S : PrefixStop} (hS : S.Valid) :
    IGBlueprint.Conditional ((chordal K Word.bare).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        ν' = chordal K Word.bare ∧ HasLawOn ν' (fun d => d.map f) ν) :=
  restart_bare hK (ae_goodSt hK N1_3.ordered_bare bare_sumL bare_sumR) hS

/-- **The prefix Markov property** with (G) discharged. -/
theorem prefix_markov_of_neg {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) {S : PrefixStop}
    (hS : S.Valid) {N : ℝ≥0} (hN : 0 < N)
    {A₁ : Set Curve} (hA₁ : MeasurableSet A₁) {A : Set Curve} (hA : MeasurableSet A) :
    stageLaw K w {a | a ∈ hitB S N A₁ ∧ rpathAt w (hitN S N) a ∈ A} =
      ∫⁻ a in hitB S N A₁, chordal K (a.reword w (hitN S N a)) A ∂stageLaw K w :=
  prefix_markov hK hw hS (ae_goodSt hK hw hL hR) hN hA₁ hA

end IGBlueprint.Lib.StrongMarkov
