import IGBlueprint.Lib.N47_2FinTipTow
import IGBlueprint.Lib.N42_1FinFibF
import IGBlueprint.Lib.N42_1FinSampler
import IGBlueprint.Lib.N33_1FinBdWord
import IGBlueprint.Lib.N8_3FinFini
import IGBlueprint.Lib.N7_4FinI
import IGBlueprint.Lib.N8_1FinVal
import IGBlueprint.Lib.FlowLineLaw
import InteractingSLE.Spec.Exist.CanonicalLaw

/-!
# Node 47.2, the single step: flow-line drivers and the sampled strand

* `sample_congr`: ready words with equal heights have the same sampled strand, for almost every field.
* `driver_sample`: a flow-line driver of IG I is the driver of the sampled strand of its word; if the
  word is not ready, the lifetime is zero.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N42_1Fin (sampler)

variable {k : ℝ}

/-- The driver `E` (with its lifetime) is the driver of the stage `a`. -/
def Drives (E : (ℝ≥0 → ℝ) × ℝ≥0∞) (a : Stage) : Prop :=
  E.2 = a.life ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → E.1 t = a.W t

/-- **Ready words with equal heights have the same sampled strand.** -/
theorem sample_congr (hk : flowing k) {v v' : Word} (hv : v.ready) (hv' : v'.ready)
    (hh : v.heights k = v'.heights k) :
    ∀ᵐ g ∂v.field k, N8_3Fin.Same (sampleStage (k, v, g)) (sampleStage (k, v', g)) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : IsProbabilityMeasure (paired k v) := N4_5K.isProb_paired hk' hv
  have hp : paired k v = paired k v' :=
    N33_1FinBd.paired_eq_of_heights hk.1 hv.1 hv'.1 (S := ∅) finite_empty fun y _ => by rw [hh]
  have h1 := N8_1Fin.sampler_paired sampler hk' hv
  have h2 := N8_1Fin.sampler_paired sampler hk' hv'
  have h3 := (N8_1Fin.rdr_spec hk' hv).2.2.1
  have h4 := (N8_1Fin.rdr_spec hk' hv').2.2.1
  rw [← N15_6.paired_fst hk.1 hv.1] at h3
  rw [← N15_6.paired_fst hk.1 hv'.1] at h4
  rw [← hp] at h2 h4
  rw [← N4_1.paired_snd' hk.1 hv.1]
  refine AeFactor.ae_map_of_ae measurable_snd
    (p := fun g => N8_3Fin.Same (sampleStage (k, v, g)) (sampleStage (k, v', g))) ?_
  filter_upwards [h1, h2, ae_of_ae_map measurable_fst.aemeasurable h3,
    ae_of_ae_map measurable_fst.aemeasurable h4] with p a1 a2 a3 a4
  rw [a1, a2]
  exact N8_3Fin.same_of_path a3.2 a4.2 (a3.1.trans a4.1.symm)

/-- Re-indexing a coupling of plain data. -/
theorem reindexC {w : Word} {nL nR : ℕ} (hL : w.left.length = nL) (hR : w.right.length = nR)
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hxL : ∀ i, w.xL i = xL (Fin.cast hL i)) (hxR : ∀ i, w.xR i = xR (Fin.cast hR i))
    (hρL : ∀ i, w.ρL i = ρL (Fin.cast hL i)) (hρR : ∀ i, w.ρR i = ρR (Fin.cast hR i))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : IsOptionalHullCoupling k xL xR ρL ρR P 𝓕 W VL VR B ζ h) :
    IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W
      (fun i => VL (Fin.cast hL i)) (fun j => VR (Fin.cast hR j)) B ζ h := by
  subst hL
  subst hR
  have e1 : w.xL = xL := funext fun i => by rw [hxL]; rfl
  have e2 : w.xR = xR := funext fun i => by rw [hxR]; rfl
  have e3 : w.ρL = ρL := funext fun i => by rw [hρL]; rfl
  have e4 : w.ρR = ρR := funext fun i => by rw [hρR]; rfl
  rw [e1, e2, e3, e4]
  exact hC

open scoped Classical in
theorem measurable_stageOfC {w : Word} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ) :
    Measurable (stageOfC w W VL VR ζ) := by
  have hDm : Measurable (StageLaw.driveOf w W VL VR ζ) :=
    StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hηm : Measurable fun ω => (stageOfC w W VL VR ζ ω).η :=
    N2_3.measurable_ctrace_comp (measurable_pi_iff.2 fun t => (N2_3.measurable_drive_W_at t).comp hDm)
      (N2_3.measurable_drive_life.comp hDm)
  refine StageLaw.measurable_of_comap ?_
  simp only [Function.comp_def]
  refine hDm.prodMk (hηm.prodMk ?_)
  convert measurable_const (a := true) using 1
  funext ω
  exact decide_eq_true (StageLaw.continuous_creg _)

theorem eq_shift_of_translate {c : ℝ} {g g' : HField} (h : IsTranslateAddConst 0 c g g') : g' = shift g c := by
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [h φ φ fun z => by simp, N25_2Pin.shift_apply]
  rfl

/-- **A flow-line driver drives the sampled strand of its word.** -/
theorem driver_sample (hk : flowing k) {θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {h : Ω → HField} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLineDriver k b J θ Q h W ζ) :
    ∃ w : Word, w.ordered ∧ Q.map (fun ω => shift (h ω) (θ * chi k)) = w.field k ∧
      (w.ready → ∀ᵐ ω ∂Q, Drives (fun t => W t ω, ζ ω) (sampleStage (k, w, shift (h ω) (θ * chi k)))) ∧
      (¬ w.ready → ∀ᵐ ω ∂Q, ζ ω = 0) := by
  obtain ⟨h', 𝓕, VL, VR, B, ht, hC⟩ := hF
  have e : h' = fun ω => shift (h ω) (θ * chi k) := funext fun ω => eq_shift_of_translate (ht ω)
  subst e
  set w := flowWord k b J θ with hw
  have ho : w.ordered := ordered_flowWord k b J θ
  have hC' := reindexC (w := w) (wordOf_left_length _ _ _ _) (wordOf_right_length _ _ _ _)
    (wordOf_xL _ _ _ _) (wordOf_xR _ _ _ _) (wordOf_ρL _ _ _ _) (wordOf_ρR _ _ _ _) hC
  let X : Ω → Stage × HField := fun ω => (stageOfC w W
    (fun i => VL (Fin.cast (wordOf_left_length (flowLineXL b J 0) (flowLineXR b J 0) (flowLineRhoL k b J 0 θ)
      (flowLineRhoR k b J 0 θ)) i))
    (fun j => VR (Fin.cast (wordOf_right_length (flowLineXL b J 0) (flowLineXR b J 0) (flowLineRhoL k b J 0 θ)
      (flowLineRhoR k b J 0 θ)) j)) ζ ω, shift (h ω) (θ * chi k))
  have hlaw : Q.map X = coupled k w :=
    N4_1Kernel.coupled_unique hk.1 ho _ (isCoupledLaw_of_coupling hk.1 ho hC')
  have hsnd := N37_3.coupled_snd hk.1 ho
  have := N7_1F.isProb_word k w
  have hXm : AEMeasurable X Q := ((measurable_stageOfC hC'.1).prodMk hC'.2.1).aemeasurable
  refine ⟨w, ho, ?_, fun hr => ?_, fun hr => ?_⟩
  · rw [← hsnd, ← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXm]
    rfl
  · have h1 := sampler.2 k ⟨hk.1, hk.2.le⟩ w hr
    rw [← hlaw] at h1
    have hE := hC'.1
    have hgood : ∀ᵐ ω ∂Q, StageLaw.Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω)
        (fun i t => VL (Fin.cast (wordOf_left_length _ _ _ _) i) t ω)
        (fun j t => VR (Fin.cast (wordOf_right_length _ _ _ _) j) t ω) := by
      filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk.1]
        with ω hp hl
      exact StageLaw.mkDrive_good hp fun x hx hT => by
        obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
        exact ⟨a, b, c, hh⟩
    filter_upwards [ae_of_ae_map hXm h1, hgood] with ω a1 a2
    rw [show sampleStage (k, w, shift (h ω) (θ * chi k)) = (X ω).1 from a1]
    exact ⟨rfl, fun t ht => ((a2.2.2 t ht).1).symm⟩
  · have h1 : ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR := by
      by_contra hn
      exact hr ⟨ho, hn⟩
    exact Exist.ae_lifetime_eq_zero hC'.1 h1

end IGBlueprint.Lib.N47_2FinTip
