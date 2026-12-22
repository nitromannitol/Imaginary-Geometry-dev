import IGBlueprint.Lib.N22_1GivenPullAE
import IGBlueprint.Lib.N5_3MarkedCondition
import IGBlueprint.Lib.N7_4AmbientWord
import IGBlueprint.Lib.N7_4ActiveFresh
import IGBlueprint.Lib.N7_4PassCode
import IGBlueprint.Lib.N42_1NaturalEnd
import IGBlueprint.Lib.N42_1NewBank
import IGBlueprint.Lib.N42_1SurvivingRead
import IGBlueprint.Lib.N42_1SurvivingMarks
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1ConnectorRead
import IGBlueprint.Lib.N42_1RayProfile
import IGBlueprint.Lib.N42_1ConnectorProfile
import IGBlueprint.Lib.N42_1MarkOrigin
import IGBlueprint.Lib.N4_4
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N2_8Transfer
import InteractingSLE.Spec.Sec5.CrossCondGenCloseMarks
import IGBlueprint.S05

/-!
# Node 7.4, Module 32 (board draft): Ambient Cursor Step Freshness, Opposite-Side Repulsion,
# and Uniform Finite Termination

Proves strictly for ALL `ordinary k` (`0 < k ≤ 4`), every valid `endsOK` profile `p` with
`p.required s` and opposite-side repulsion `∀ r ≥ 0, avoid k < (ambientWord p k s).cum s.opp r`
(standard axioms only, zero `sorry`):
1. **`ambBegin`**, **`ambCursor`**, **`ambCodeN`**, **`ambHistCode`**, **`ambTermBound`**:
   the ambient upward cursor started from `ambientWord p k s` and `shift h (-s.sign * (2 * lp k))`
   and its jointly Borel `CursorCode` representation (reusing `stepCode` from `N7_4PassCode`).
2. **`ambStep_fresh`**: by induction on `n : ℕ`, conditional on `ambHistCode p k s n h`, on
   `{(ambCodeN p k s n h).1.2.2.1 = false}`, the active field `(ambCodeN p k s n h).2` has
   EXACT law `((ambCodeN p k s n h).1.2.1).field k` (combining `ambient_shifted_field_law`,
   `N42_1Connector.atNewRoot_field`, and `given_active_at_life`).
3. **`ae_avoid_opp_of_cum_ge`**: from `IGBlueprint.n5_1` and `IGBlueprint.n4_4`, any ready word
   `w` with `∀ r ≥ 0, avoid k ≤ w.cum s.opp r` a.s. avoids `s.opp.ray`, swallows no mark on
   `s.opp.ray`, preserves `avoid k ≤ (a.reword w T).cum s.opp r` at `T = a.life.toNNReal`, and
   strictly decreases `cardNonzeroSide w s` when `a.life ≠ ⊤`.
4. **`connect_step_decrease`**: on any unready ordered word `w` with `∀ r ≥ 0, avoid k ≤ w.cum s.opp r`,
   a finite `connect` step preserves `ordered` and `avoid k ≤ ·.cum s.opp r` and strictly decreases
   `cardNonzeroSide w s`.
5. **`ambCursor_terminates`**: for `(p.actual k).field k`-a.e. `h`, `(ambCodeN p k s n h)` matches
   `ambCursor p k s h n` at every `n`, and `(ambCursor p k s h ((p.wall s).steps.length + 1)).done = true`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Ambient cursor, Borel code, and step-by-step freshness (`ambStep_fresh`) -/

def ambBegin (p : Profile) (k : ℝ) (s : Side) (h : HField) : Cursor :=
  ⟨id, ambientWord p k s, shift h (-s.sign * (2 * lp k)), .const (pt 0), false⟩

def ambCursor (p : Profile) (k : ℝ) (s : Side) (h : HField) (n : ℕ) : Cursor :=
  (fun c : Cursor => c.step k s)^[n] (ambBegin p k s h)

def ambCodeN (p : Profile) (k : ℝ) (s : Side) (n : ℕ) (h : HField) : CursorCode × HField :=
  (stepCode k s)^[n] ((idCode, ambientWord p k s, false, .const (pt 0)), shift h (-s.sign * (2 * lp k)))

def ambHistCode (p : Profile) (k : ℝ) (s : Side) (n : ℕ) (h : HField) : Fin (n + 1) → CursorCode :=
  fun i => (ambCodeN p k s i.1 h).1

def ambTermBound (p : Profile) (s : Side) : ℕ :=
  (p.wall s).steps.length + 1

def ambArc (p : Profile) (k : ℝ) (s : Side) (h : HField) : Curve :=
  (ambCursor p k s h (ambTermBound p s)).past

def ambArcCode (p : Profile) (k : ℝ) (s : Side) (h : HField) : Curve :=
  (ambCodeN p k s (ambTermBound p s) h).1.2.2.2

theorem measurable_ambCodeN (p : Profile) {k : ℝ} (s : Side) (hsamp : Sampler sampleStage) (n : ℕ) :
    Measurable (ambCodeN p k s n) := by
  have hshift : Measurable (fun h : HField => shift h (-s.sign * (2 * lp k))) :=
    N25_2.measurable_add_fld _
  have hbase : Measurable (fun h : HField =>
      ((idCode, ambientWord p k s, false, .const (pt 0)), shift h (-s.sign * (2 * lp k))) :
      HField → CursorCode × HField) :=
    measurable_const.prodMk hshift
  induction n with
  | zero => exact hbase
  | succ n ih =>
    have heq : ambCodeN p k s (n + 1) = stepCode k s ∘ ambCodeN p k s n :=
      funext fun h => Function.iterate_succ_apply' (stepCode k s) n _
    rw [heq]
    exact (measurable_stepCode s hsamp).comp ih

theorem measurable_ambHistCode (p : Profile) {k : ℝ} (s : Side) (hsamp : Sampler sampleStage) (n : ℕ) :
    Measurable (ambHistCode p k s n) :=
  measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_ambCodeN p s hsamp i.1)

theorem measurable_ambArcCode (p : Profile) {k : ℝ} (s : Side) (hsamp : Sampler sampleStage) :
    Measurable (ambArcCode p k s) :=
  (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
    (measurable_ambCodeN p s hsamp (ambTermBound p s))

/-! #### Conditional laws of mixtures -/

theorem given_const {Ω A Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] (a : A) {G : Ω → Y} (hG : Measurable G)
    (L : Kernel A Y) [IsMarkovKernel L] (h : P.map G = L a) : Given P (fun _ => a) G L := by
  refine ⟨aemeasurable_const, hG.aemeasurable, L.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun S T hS hT => ?_⟩
  show P {ω | a ∈ S ∧ G ω ∈ T} = ∫⁻ _ in (fun _ : Ω => a) ⁻¹' S, L a T ∂P
  by_cases ha : a ∈ S
  · have h1 : {ω | a ∈ S ∧ G ω ∈ T} = G ⁻¹' T := by ext ω; simp [ha]
    have h2 : (fun _ : Ω => a) ⁻¹' S = univ := by ext ω; simp [ha]
    rw [h1, h2, Measure.restrict_univ, lintegral_const, measure_univ, mul_one, ← h,
      Measure.map_apply hG hT]
  · have h1 : {ω | a ∈ S ∧ G ω ∈ T} = ∅ := by ext ω; simp [ha]
    have h2 : (fun _ : Ω => a) ⁻¹' S = ∅ := by ext ω; simp [ha]
    rw [h1, h2, Measure.restrict_empty, lintegral_zero_measure, measure_empty]

/-- Conditional laws on an event of a mixture can be checked fiber by fiber. -/
theorem given_restrict_mix {A B H Y : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace H] [MeasurableSpace Y] {μ : Measure A} [IsFiniteMeasure μ] {κ : Kernel A B}
    [IsMarkovKernel κ] {R : A × B → H} {G : A × B → Y} (hR : Measurable R) (hG : Measurable G)
    {D : Set (A × B)} (hD : MeasurableSet D) (K : Kernel H Y) [IsMarkovKernel K]
    (h : ∀ᵐ a ∂μ, Given ((κ a).restrict {b | (a, b) ∈ D}) (fun b => R (a, b))
      (fun b => G (a, b)) K) : Given ((μ ⊗ₘ κ).restrict D) R G K := by
  refine ⟨hR.aemeasurable, hG.aemeasurable, K.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun S T hS hT => ?_⟩
  have hE : MeasurableSet {x : A × B | R x ∈ S ∧ G x ∈ T} := (hR hS).inter (hG hT)
  have hf : Measurable fun x : A × B => K (R x) T := (K.measurable_coe hT).comp hR
  have hSD : MeasurableSet (R ⁻¹' S ∩ D) := (hR hS).inter hD
  rw [Measure.restrict_apply hE, Measure.compProd_apply (hE.inter hD),
    Measure.restrict_restrict (hR hS), ← lintegral_indicator hSD,
    Measure.lintegral_compProd (hf.indicator hSD)]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with a ha
  have hDa : MeasurableSet {b | (a, b) ∈ D} := measurable_prodMk_left hD
  have hRa : Measurable fun b => R (a, b) := hR.comp measurable_prodMk_left
  have hGa : Measurable fun b => G (a, b) := hG.comp measurable_prodMk_left
  have hEa : MeasurableSet {b | R (a, b) ∈ S ∧ G (a, b) ∈ T} := (hRa hS).inter (hGa hT)
  have h1 := ha.2.2.2.2 S T hS hT
  rw [Measure.restrict_apply hEa, Measure.restrict_restrict (hRa hS),
    ← lintegral_indicator ((hRa hS).inter hDa)] at h1
  exact h1.trans (lintegral_congr fun b => rfl)

/-- The law of the field of a cursor given its code. -/
def curK (k : ℝ) (hk : 0 < k) : Kernel CursorCode HField :=
  (N5_3.orderedWordKernel k hk).comap (fun c : CursorCode => c.2.1)
    (measurable_fst.comp measurable_snd)

instance curK_markov (k : ℝ) (hk : 0 < k) : IsMarkovKernel (curK k hk) := by
  unfold curK; infer_instance

theorem curK_apply {k : ℝ} (hk : 0 < k) {c : CursorCode} (hc : c.2.1.ordered) :
    curK k hk c = c.2.1.field k :=
  (Kernel.comap_apply _ _ _).trans (N5_3.orderedWordKernel_spec hk hc)

theorem measurableSet_code_ordered : MeasurableSet {c : CursorCode | c.2.1.ordered} :=
  (measurable_fst.comp measurable_snd) measurableSet_ordered_word

theorem measurable_code_done : Measurable fun x : CursorCode × HField => x.1.2.2.1 :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))

theorem given_field_of_curK {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R] {Q : Measure Ω}
    {k : ℝ} (hk : 0 < k) {F : Ω → R} (hF : Measurable F) {c : R → CursorCode} (hc : Measurable c)
    {G : Ω → HField} (h : Given Q F G ((curK k hk).comap c hc))
    (ho : ∀ᵐ ω ∂Q, (c (F ω)).2.1.ordered) : Given Q F G (fun r => (c r).2.1.field k) := by
  refine N20_0.given_kernel_congr h ?_
  have h1 : ∀ᵐ r ∂Q.map F, (c r).2.1.ordered :=
    (ae_map_iff hF.aemeasurable (hc measurableSet_code_ordered)).2 ho
  filter_upwards [h1] with r hr
  exact (Kernel.comap_apply _ _ _).trans (curK_apply hk hr)

/-! #### One step of the cursor code -/

theorem stepCode_done {k : ℝ} {s : Side} {x : CursorCode × HField} (h : x.1.2.2.1 = true) :
    stepCode k s x = x := by
  unfold stepCode
  exact if_pos h

set_option maxHeartbeats 1000000 in
/-- One step from an ordered word with its own field: on the event that the cursor is not done,
the new field is a field of the new word given the new code. -/
theorem stepCode_one_fresh {k : ℝ} (hk : ordinary k) (s : Side) (hsamp : Sampler sampleStage)
    {c₀ : CursorCode} (hw : c₀.2.1.ordered) (hcd : c₀.2.2.1 = false) :
    Given ((c₀.2.1.field k).restrict {h | (stepCode k s (c₀, h)).1.2.2.1 = false})
      (fun h => (stepCode k s (c₀, h)).1) (fun h => (stepCode k s (c₀, h)).2) (curK k hk.1) ∧
    (∀ᵐ h ∂c₀.2.1.field k, (stepCode k s (c₀, h)).1.2.2.1 = false →
      (stepCode k s (c₀, h)).1.2.1.ordered) := by
  obtain ⟨χ, w, d, past⟩ := c₀
  change w.ordered at hw
  change d = false at hcd
  subst hcd
  haveI : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  change Given ((w.field k).restrict _) _ _ _ ∧ (∀ᵐ h ∂w.field k, _)
  have hstep : Measurable fun h : HField => stepCode k s ((χ, w, false, past), h) :=
    (measurable_stepCode s hsamp).comp measurable_prodMk_left
  have hSm : MeasurableSet {h : HField |
      (stepCode k s ((χ, w, false, past), h)).1.2.2.1 = false} :=
    (measurable_code_done.comp hstep) (measurableSet_singleton false)
  by_cases hrdy : w.ready
  · -- an active step
    let Φ : Stage → CursorCode := fun a =>
      (N42_1RecordOperations.compCode (χ, N42_1StageChartCode.chartCode a a.life.toNNReal),
        N42_1WordReads.rewordC a w a.life.toNNReal, false,
        N1_1J.joinC (past, N42_1RecordOperations.mapCurve χ (Curve.ofRaw (PathMeasurable.raw a))))
    have hΦ : Measurable Φ :=
      (N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk
        (N42_1StageChartCode.measurable_chartCode.comp
          (measurable_id.prodMk measurable_life_toNNReal)))).prodMk
        ((measurable_reword_life w).prodMk (measurable_const.prodMk
          (N1_1J.measurable_joinC.comp (measurable_const.prodMk
            (N42_1RecordOperations.measurable_mapCurve.comp
              (measurable_const.prodMk PathMeasurable.measurable_path'))))))
    let R : HField → Stage × HField := fun h => (sampleStage (k, w, h), h)
    have hR : Measurable R :=
      (hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk
        measurable_id
    have hcpl : (w.field k).map R = coupled k w := by
      have hae : (fun q : Stage × HField => R q.2) =ᵐ[coupled k w] id := by
        filter_upwards [hsamp.2 k hk w hrdy] with q hq
        exact Prod.ext hq rfl
      calc (w.field k).map R = ((coupled k w).map Prod.snd).map R := by
            rw [N4_1.coupled_snd' hk.1 hw]
        _ = (coupled k w).map fun q => R q.2 := Measure.map_map hR measurable_snd
        _ = coupled k w := by rw [Measure.map_congr hae, Measure.map_id]
    have hfin : MeasurableSet {q : Stage × HField | q.1.life ≠ ⊤} :=
      ((PathMeasurable.measurable_life.comp measurable_fst) (measurableSet_singleton ⊤)).compl
    have hset : {h : HField | (stepCode k s ((χ, w, false, past), h)).1.2.2.1 = false} =
        R ⁻¹' {q | q.1.life ≠ ⊤} := by
      ext h
      by_cases hl : (sampleStage (k, w, h)).life = ⊤ <;> simp [stepCode, hrdy, hl, R]
    have hact : ∀ h, (sampleStage (k, w, h)).life ≠ ⊤ →
        stepCode k s ((χ, w, false, past), h) = (Φ (R h).1,
          N62_4.activeCode k (R h).1 (R h).2 (R h).1.life.toNNReal) := fun h hl => by
      simp [stepCode, hrdy, hl, Φ, R]
    have hreg := ae_coupled_regular hk.1 hrdy
    have h2 : Given ((coupled k w).restrict {q | q.1.life ≠ ⊤}) Prod.fst
        (fun q => N62_4.activeCode k q.1 q.2 q.1.life.toNNReal)
        (fun a => (a.reword w a.life.toNNReal).field k) := by
      refine RMk.given_congr (given_active_at_life hk.1 hrdy) Filter.EventuallyEq.rfl ?_
      filter_upwards [ae_restrict_of_ae hreg] with q hq
      exact (N62_4.activeCode_eq hq.1.1 hq.2.1).symm
    have h3 : Given ((coupled k w).restrict {q | q.1.life ≠ ⊤}) (fun q => Φ q.1)
        (fun q => N62_4.activeCode k q.1 q.2 q.1.life.toNNReal) (curK k hk.1) := by
      refine given_coarse h2 hΦ (curK k hk.1) ?_
      filter_upwards [ae_restrict_of_ae hreg, ae_restrict_mem hfin] with q hq hl
      rw [curK_apply hk.1 (show (Φ q.1).2.1.ordered from hq.2.2 hl)]
      show _ = (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).field k
      rw [rewordC_of_continuous hq.1]
    have hrest : (coupled k w).restrict {q | q.1.life ≠ ⊤} = ((w.field k).restrict
        {h | (stepCode k s ((χ, w, false, past), h)).1.2.2.1 = false}).map R := by
      rw [hset, ← hcpl, Measure.restrict_map hR hfin]
    rw [hrest] at h3
    have h4 := N22_1.given_pull_ae hR (curK k hk.1) h3
    have hmem : ∀ h, (stepCode k s ((χ, w, false, past), h)).1.2.2.1 = false →
        (sampleStage (k, w, h)).life ≠ ⊤ := fun h hh => by
      have h5 : h ∈ R ⁻¹' {q | q.1.life ≠ ⊤} := hset ▸ (show h ∈ {h : HField | _} from hh)
      exact h5
    refine ⟨RMk.given_congr h4 ?_ ?_, ?_⟩
    · filter_upwards [ae_restrict_mem hSm] with h hh
      exact (congrArg Prod.fst (hact h (hmem h hh))).symm
    · filter_upwards [ae_restrict_mem hSm] with h hh
      exact (congrArg Prod.snd (hact h (hmem h hh))).symm
    · have h5 := hreg
      rw [← hcpl] at h5
      filter_upwards [ae_of_ae_map hR.aemeasurable h5] with h hh hf
      rw [hact h (hmem h hf)]
      exact hh.2.2 (hmem h hf)
  · by_cases hd : forwardDist s w = ⊤
    · -- the pass finishes
      have hS : {h : HField | (stepCode k s ((χ, w, false, past), h)).1.2.2.1 = false} = ∅ := by
        ext h; simp [stepCode, hrdy, hd]
      rw [hS, Measure.restrict_empty]
      refine ⟨⟨aemeasurable_zero_measure, aemeasurable_zero_measure,
        (curK k hk.1).measurable.aemeasurable, ae_of_all _ fun _ => inferInstance,
        fun A B _ _ => by simp⟩, ae_of_all _ fun h hf => ?_⟩
      exact ((Set.eq_empty_iff_forall_notMem.1 hS h) hf).elim
    · -- a deterministic advance
      set x := s.sign * (forwardDist s w).toReal with hx
      have hroot : N42_1RootCode.root k w x = w.atNewRoot k x := by
        rw [N42_1RootCode.root_eq_steps hw k x]
        unfold Word.atNewRoot N7_1H.stepsOf
        rw [N42_1Connector.breaks_eq_marksF]
      have hord : (N42_1RootCode.root k w x).ordered := by
        rw [hroot]
        unfold Word.atNewRoot
        exact N5_2.word_ordered _ _ _ _
      let c₁ : CursorCode :=
        (N42_1RecordOperations.compCode (χ, N42_1RecordOperations.translateCode x),
          N42_1RootCode.root k w x, false, N1_1J.joinC (past, N42_1RecordOperations.mapCurve χ
            (Curve.ofRaw (N42_1RecordOperations.rawLine x))))
      have hst : ∀ h : HField, stepCode k s ((χ, w, false, past), h) =
          (c₁, InteractingSLE.Exist.flowField x 0 h) := fun h => by
        simp [stepCode, hrdy, hd, c₁, hx]
      have hS : {h : HField | (stepCode k s ((χ, w, false, past), h)).1.2.2.1 = false} = univ := by
        ext h; simp [hst, c₁]
      have hlaw : (w.field k).map (fun h => InteractingSLE.Exist.flowField x 0 h) =
          curK k hk.1 c₁ := by
        have heq : (fun h => InteractingSLE.Exist.flowField x 0 h) =
            pullAdd hWin (fun z => z + x) (fun _ => 0) :=
          funext fun h => (N42_1Translation.pullAdd_translate x 0 h).symm
        rw [curK_apply hk.1 (show c₁.2.1.ordered from hord), heq]
        show _ = (N42_1RootCode.root k w x).field k
        rw [hroot]
        exact N42_1Connector.atNewRoot_field hk.1 w x
      rw [hS, Measure.restrict_univ]
      simp only [hst]
      exact ⟨given_const c₁ (InteractingSLE.Exist.measurable_flowField x 0) (curK k hk.1) hlaw,
        ae_of_all _ fun _ _ => hord⟩

/-- One step of the cursor code, conditionally on a record that determines the present code. -/
theorem step_fresh {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℝ} (hk : ordinary k) (s : Side) (hsamp : Sampler sampleStage)
    {F : Ω → R} {X : Ω → CursorCode × HField} (hF : Measurable F) (hX : Measurable X)
    {c : R → CursorCode} (hc : Measurable c) (hcF : ∀ ω, (X ω).1 = c (F ω))
    (hord : ∀ᵐ ω ∂P, (X ω).1.2.1.ordered ∧ (X ω).1.2.2.1 = false)
    (hG : Given P F (fun ω => (X ω).2) ((curK k hk.1).comap c hc)) :
    Given (P.restrict {ω | (stepCode k s (X ω)).1.2.2.1 = false})
      (fun ω => (F ω, (stepCode k s (X ω)).1)) (fun ω => (stepCode k s (X ω)).2)
      ((curK k hk.1).comap (fun q : R × CursorCode => q.2)
        (show Measurable (fun q : R × CursorCode => q.2) from measurable_snd)) ∧
    (∀ᵐ ω ∂P, (stepCode k s (X ω)).1.2.2.1 = false → (stepCode k s (X ω)).1.2.1.ordered) := by
  have hstep : Measurable fun q : R × HField => stepCode k s (c q.1, q.2) :=
    (measurable_stepCode s hsamp).comp ((hc.comp measurable_fst).prodMk measurable_snd)
  have hFX : Measurable fun ω => (F ω, (X ω).2) := hF.prodMk (measurable_snd.comp hX)
  have hXe : ∀ ω, (c (F ω), (X ω).2) = X ω := fun ω => Prod.ext (hcF ω).symm rfl
  obtain ⟨κ, hκ, hae, hp⟩ := N1_1.map_pair_eq_compProd hG
  haveI := hκ
  have hgood : ∀ᵐ r ∂P.map F, (c r).2.1.ordered ∧ (c r).2.2.1 = false := by
    have hm : MeasurableSet {r | (c r).2.1.ordered ∧ (c r).2.2.1 = false} :=
      (hc measurableSet_code_ordered).inter
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hc)))
          (measurableSet_singleton false))
    refine (ae_map_iff hF.aemeasurable hm).2 (hord.mono fun ω h => ?_)
    show (c (F ω)).2.1.ordered ∧ (c (F ω)).2.2.1 = false
    rw [← hcF ω]
    exact h
  have hκ' : ∀ᵐ r ∂P.map F, κ r = (c r).2.1.field k ∧ (c r).2.1.ordered ∧
      (c r).2.2.1 = false := by
    filter_upwards [hae, hgood] with r h1 h2
    exact ⟨h1.trans ((Kernel.comap_apply _ _ _).trans (curK_apply hk.1 h2.1)), h2⟩
  have hD : MeasurableSet {q : R × HField | (stepCode k s (c q.1, q.2)).1.2.2.1 = false} :=
    (measurable_code_done.comp hstep) (measurableSet_singleton false)
  have hO : MeasurableSet {q : R × HField | (stepCode k s (c q.1, q.2)).1.2.1.ordered} :=
    (measurable_fst.comp hstep) measurableSet_code_ordered
  constructor
  · have h1 : Given (((P.map F) ⊗ₘ κ).restrict
        {q : R × HField | (stepCode k s (c q.1, q.2)).1.2.2.1 = false})
        (fun q => (q.1, (stepCode k s (c q.1, q.2)).1)) (fun q => (stepCode k s (c q.1, q.2)).2)
        ((curK k hk.1).comap (fun q : R × CursorCode => q.2)
        (show Measurable (fun q : R × CursorCode => q.2) from measurable_snd)) := by
      refine given_restrict_mix (measurable_fst.prodMk (measurable_fst.comp hstep))
        (measurable_snd.comp hstep) hD _ ?_
      filter_upwards [hκ'] with r hr
      rw [hr.1]
      exact given_coarse (stepCode_one_fresh hk s hsamp hr.2.1 hr.2.2).1
        (g := fun x => (r, x)) measurable_prodMk_left _ (ae_of_all _ fun _ => rfl)
    rw [← hp, Measure.restrict_map hFX hD] at h1
    have h2 := N22_1.given_pull_ae hFX _ h1
    have e : (fun ω => (F ω, (X ω).2)) ⁻¹'
        {q : R × HField | (stepCode k s (c q.1, q.2)).1.2.2.1 = false} =
        {ω | (stepCode k s (X ω)).1.2.2.1 = false} := by
      ext ω
      show (stepCode k s (c (F ω), (X ω).2)).1.2.2.1 = false ↔ _
      rw [hXe ω]
      rfl
    rw [e] at h2
    refine RMk.given_congr h2 (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · show (F ω, (stepCode k s (c (F ω), (X ω).2)).1) = _
      rw [hXe ω]
    · show (stepCode k s (c (F ω), (X ω).2)).2 = _
      rw [hXe ω]
  · have h1 : ∀ᵐ q ∂(P.map F) ⊗ₘ κ, (stepCode k s (c q.1, q.2)).1.2.2.1 = false →
        (stepCode k s (c q.1, q.2)).1.2.1.ordered := by
      have hI : MeasurableSet {q : R × HField | (stepCode k s (c q.1, q.2)).1.2.2.1 = false →
          (stepCode k s (c q.1, q.2)).1.2.1.ordered} := by
        have e : {q : R × HField | (stepCode k s (c q.1, q.2)).1.2.2.1 = false →
            (stepCode k s (c q.1, q.2)).1.2.1.ordered} =
            {q : R × HField | (stepCode k s (c q.1, q.2)).1.2.2.1 = false}ᶜ ∪
              {q : R × HField | (stepCode k s (c q.1, q.2)).1.2.1.ordered} := by
          ext q
          exact imp_iff_not_or
        rw [e]
        exact hD.compl.union hO
      refine Measure.ae_compProd_of_ae_ae hI ?_
      filter_upwards [hκ'] with r hr
      rw [hr.1]
      exact (stepCode_one_fresh hk s hsamp hr.2.1 hr.2.2).2
    rw [← hp] at h1
    filter_upwards [ae_of_ae_map hFX.aemeasurable h1] with ω hω
    have h2 : (stepCode k s (c (F ω), (X ω).2)).1.2.2.1 = false →
        (stepCode k s (c (F ω), (X ω).2)).1.2.1.ordered := hω
    rwa [hXe ω] at h2

/-! #### All steps of the cursor code -/

def histCode {Ω : Type} (k : ℝ) (s : Side) (X : Ω → CursorCode × HField) (n : ℕ) (ω : Ω) :
    Fin (n + 1) → CursorCode := fun i => ((stepCode k s)^[i.1] (X ω)).1

theorem measurable_histCode {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (s : Side)
    (hsamp : Sampler sampleStage) {X : Ω → CursorCode × HField} (hX : Measurable X) (n : ℕ) :
    Measurable (histCode k s X n) :=
  measurable_pi_iff.2 fun i =>
    measurable_fst.comp (((measurable_stepCode s hsamp).iterate i.1).comp hX)

theorem measurable_last_code {E : Type} [MeasurableSpace E] (n : ℕ) :
    Measurable fun r : E × (Fin (n + 1) → CursorCode) => r.2 (Fin.last n) :=
  (measurable_pi_apply _).comp measurable_snd

/-- From a start whose field is a field of its word, every step is fresh: on the event that the
`n`-th cursor is not done, its field is a field of its word given the initial record and all
codes so far. -/
theorem iterate_fresh_kernel {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℝ} (hk : ordinary k) (s : Side) (hsamp : Sampler sampleStage)
    {Z : Ω → E} {X : Ω → CursorCode × HField} (hZ : Measurable Z) (hX : Measurable X)
    (hd : ∀ ω, (X ω).1.2.2.1 = false) (hord : ∀ᵐ ω ∂P, (X ω).1.2.1.ordered)
    {K : E × CursorCode → Measure HField}
    (hK : ∀ᵐ ω ∂P, K (Z ω, (X ω).1) = (X ω).1.2.1.field k)
    (hG : Given P (fun ω => (Z ω, (X ω).1)) (fun ω => (X ω).2) K) (n : ℕ) :
    Given (P.restrict {ω | ((stepCode k s)^[n] (X ω)).1.2.2.1 = false})
      (fun ω => (Z ω, histCode k s X n ω)) (fun ω => ((stepCode k s)^[n] (X ω)).2)
      ((curK k hk.1).comap (fun r : E × (Fin (n + 1) → CursorCode) => r.2 (Fin.last n))
        (measurable_last_code n)) ∧
    (∀ᵐ ω ∂P, ((stepCode k s)^[n] (X ω)).1.2.2.1 = false →
      ((stepCode k s)^[n] (X ω)).1.2.1.ordered) := by
  induction n with
  | zero =>
    have hS : {ω | ((stepCode k s)^[0] (X ω)).1.2.2.1 = false} = univ :=
      Set.eq_univ_of_forall hd
    rw [hS, Measure.restrict_univ]
    refine ⟨?_, hord.mono fun _ h _ => h⟩
    have hg : Measurable fun r : E × CursorCode => (r.1, fun _ : Fin 1 => r.2) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)
    have h1 := given_coarse hG hg ((curK k hk.1).comap
      (fun r : E × (Fin (0 + 1) → CursorCode) => r.2 (Fin.last 0)) (measurable_last_code 0)) (by
        filter_upwards [hK, hord] with ω h1 h2
        exact h1.trans (curK_apply hk.1 h2).symm)
    refine RMk.given_congr h1 (ae_of_all _ fun ω => ?_) Filter.EventuallyEq.rfl
    refine Prod.ext rfl (funext fun i => ?_)
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  | succ n ih =>
    have hXn : Measurable fun ω => (stepCode k s)^[n] (X ω) :=
      ((measurable_stepCode s hsamp).iterate n).comp hX
    have hS : MeasurableSet {ω | ((stepCode k s)^[n] (X ω)).1.2.2.1 = false} :=
      (measurable_code_done.comp hXn) (measurableSet_singleton false)
    have hS' : MeasurableSet
        {ω | (stepCode k s ((stepCode k s)^[n] (X ω))).1.2.2.1 = false} :=
      (measurable_code_done.comp ((measurable_stepCode s hsamp).comp hXn))
        (measurableSet_singleton false)
    obtain ⟨h1, h2⟩ := step_fresh (P := P.restrict {ω | ((stepCode k s)^[n] (X ω)).1.2.2.1 = false})
      hk s hsamp (hZ.prodMk (measurable_histCode s hsamp hX n)) hXn (measurable_last_code n)
      (fun ω => rfl) ((ae_restrict_iff' hS).2 (ih.2.mono fun ω h hs => ⟨h hs, hs⟩)) ih.1
    have e : ∀ ω, (stepCode k s)^[n + 1] (X ω) = stepCode k s ((stepCode k s)^[n] (X ω)) :=
      fun ω => Function.iterate_succ_apply' _ n _
    have hsub : {ω | (stepCode k s ((stepCode k s)^[n] (X ω))).1.2.2.1 = false} ⊆
        {ω | ((stepCode k s)^[n] (X ω)).1.2.2.1 = false} := fun ω hω => by
      by_contra hne
      have ht : ((stepCode k s)^[n] (X ω)).1.2.2.1 = true := Bool.eq_true_of_not_eq_false hne
      have hω' : (stepCode k s ((stepCode k s)^[n] (X ω))).1.2.2.1 = false := hω
      rw [stepCode_done ht] at hω'
      exact hne hω'
    simp only [e]
    rw [Measure.restrict_restrict hS', inter_eq_self_of_subset_left hsub] at h1
    refine ⟨?_, ((ae_restrict_iff' hS).1 h2).mono fun ω h hf => h (hsub hf) hf⟩
    have hg : Measurable fun q : (E × (Fin (n + 1) → CursorCode)) × CursorCode =>
        (q.1.1, (Fin.snoc (α := fun _ => CursorCode) q.1.2 q.2 : Fin (n + 2) → CursorCode)) := by
      refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact measurable_snd
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    have h3 := given_coarse h1 hg ((curK k hk.1).comap
      (fun r : E × (Fin (n + 1 + 1) → CursorCode) => r.2 (Fin.last (n + 1)))
      (measurable_last_code (n + 1))) (ae_of_all _ fun ω =>
        congrArg (curK k hk.1) (Fin.snoc_last (α := fun _ => CursorCode) _ _).symm)
    refine RMk.given_congr h3 (ae_of_all _ fun ω => ?_) Filter.EventuallyEq.rfl
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · show (Fin.snoc (α := fun _ => CursorCode) _ _ : Fin (n + 2) → CursorCode) (Fin.last (n + 1)) =
        ((stepCode k s)^[n + 1] (X ω)).1
      rw [Fin.snoc_last, e]
    · show (Fin.snoc (α := fun _ => CursorCode) _ _ : Fin (n + 2) → CursorCode) j.castSucc =
        ((stepCode k s)^[j.1] (X ω)).1
      rw [Fin.snoc_castSucc]
      rfl

theorem iterate_fresh {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℝ} (hk : ordinary k) (s : Side) (hsamp : Sampler sampleStage)
    {Z : Ω → E} {X : Ω → CursorCode × HField} (hZ : Measurable Z) (hX : Measurable X)
    (hd : ∀ ω, (X ω).1.2.2.1 = false) (hord : ∀ᵐ ω ∂P, (X ω).1.2.1.ordered)
    {K : E × CursorCode → Measure HField}
    (hK : ∀ᵐ ω ∂P, K (Z ω, (X ω).1) = (X ω).1.2.1.field k)
    (hG : Given P (fun ω => (Z ω, (X ω).1)) (fun ω => (X ω).2) K) (n : ℕ) :
    Given (P.restrict {ω | ((stepCode k s)^[n] (X ω)).1.2.2.1 = false})
      (fun ω => (Z ω, histCode k s X n ω)) (fun ω => ((stepCode k s)^[n] (X ω)).2)
      (fun r => (r.2 (Fin.last n)).2.1.field k) ∧
    (∀ᵐ ω ∂P, ((stepCode k s)^[n] (X ω)).1.2.2.1 = false →
      ((stepCode k s)^[n] (X ω)).1.2.1.ordered) := by
  obtain ⟨h1, h2⟩ := iterate_fresh_kernel hk s hsamp hZ hX hd hord hK hG n
  have hS : MeasurableSet {ω | ((stepCode k s)^[n] (X ω)).1.2.2.1 = false} :=
    (measurable_code_done.comp (((measurable_stepCode s hsamp).iterate n).comp hX))
      (measurableSet_singleton false)
  exact ⟨given_field_of_curK hk.1 (hZ.prodMk (measurable_histCode s hsamp hX n))
    (measurable_last_code n) h1 ((ae_restrict_iff' hS).2 h2), h2⟩

/-- **Step-by-step ambient freshness** (`ambStep_fresh`): for EVERY `n : ℕ`, conditional on
the history `ambHistCode p k s n h`, on `{(ambCodeN p k s n h).1.2.2.1 = false}`, the active
field `(ambCodeN p k s n h).2` has exact law `((ambCodeN p k s n h).1.2.1).field k`, and
`((ambCodeN p k s n h).1.2.1).ordered` holds a.s. -/
theorem ambStep_fresh {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hs : p.required s) (hsamp : Sampler sampleStage) (n : ℕ) :
    let P := (p.actual k).field k
    let S_n : Set HField := {h | (ambCodeN p k s n h).1.2.2.1 = false}
    Given (P.restrict S_n) (ambHistCode p k s n) (fun h => (ambCodeN p k s n h).2)
      (fun z => (z (Fin.last n)).2.1.field k) ∧
    (∀ᵐ h ∂P, h ∈ S_n → (ambCodeN p k s n h).1.2.1.ordered) := by
  intro P S_n
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k (p.actual k)
  have hw := ambientWord_ordered hp k s
  have hsh : Measurable fun h : HField => shift h (-s.sign * (2 * lp k)) :=
    N25_2.measurable_add_fld _
  let c₀ : CursorCode := (idCode, ambientWord p k s, false, .const (pt 0))
  have hX : Measurable fun h : HField => (c₀, shift h (-s.sign * (2 * lp k))) :=
    measurable_const.prodMk hsh
  have hG : Given P (fun _ => ((), c₀)) (fun h => shift h (-s.sign * (2 * lp k)))
      ((curK k hk.1).comap Prod.snd measurable_snd) :=
    given_const ((), c₀) hsh _ ((ambient_shifted_field_law hk.1 hp hs).trans
      (curK_apply hk.1 (show c₀.2.1.ordered from hw)).symm)
  obtain ⟨h1, h2⟩ := iterate_fresh_kernel (Z := fun _ : HField => ()) hk s hsamp measurable_const
    hX (fun _ => rfl) (ae_of_all _ fun _ => hw)
    (ae_of_all _ fun _ => curK_apply hk.1 (show c₀.2.1.ordered from hw)) hG n
  have hSm : MeasurableSet S_n :=
    (measurable_code_done.comp (measurable_ambCodeN p s hsamp n)) (measurableSet_singleton false)
  have h3 := given_coarse h1 measurable_snd ((curK k hk.1).comap
    (fun z : Fin (n + 1) → CursorCode => z (Fin.last n)) (measurable_pi_apply _))
    (ae_of_all _ fun _ => rfl)
  exact ⟨given_field_of_curK hk.1 (measurable_ambHistCode p s hsamp n) (measurable_pi_apply _) h3
    ((ae_restrict_iff' hSm).2 h2), h2⟩

/-! ### 2. Opposite-side repulsion and strict decrease of distinct nonzero `s`-sites -/

/-- Number of distinct nonzero sites strictly on side `s` of a word `w`. -/
def cardSitesSide (w : Word) (s : Side) : ℕ :=
  (((w.atSide s).map Prod.fst).toFinset.filter (· ≠ 0)).card

theorem cardSitesSide_ambientWord (p : Profile) (k : ℝ) (s : Side) :
    cardSitesSide (ambientWord p k s) s ≤ (p.wall s).steps.length := by
  have h : (ambientWord p k s).atSide s = ((p.wall s).change (fun x => -2 + x)).marks s := by
    have h1 : (ambientWord p k s).atSide s = ambientMarks p k s s := by cases s <;> rfl
    exact h1.trans (if_pos rfl)
  have hlen : ((p.wall s).change (fun x => -2 + x)).steps.length = (p.wall s).steps.length := by
    simp [Wall.change]
  unfold cardSitesSide
  rw [h, ← hlen]
  generalize (p.wall s).change (fun x => -2 + x) = v
  have hsub : ((v.marks s).map Prod.fst).toFinset.filter (· ≠ 0) ⊆
      (v.steps.map fun x => s.sign * x.1).toFinset := by
    intro x hx
    rw [Finset.mem_filter, List.mem_toFinset] at hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx.1
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (hx.2 rfl).elim
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩)
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans_eq (List.length_map _))

/-- The cumulative weight as a sum over the list of marks. -/
theorem cum_eq_list (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun q => if |q.1| ≤ r then q.2 else 0).sum := by
  unfold Word.cum
  exact Fin.sum_univ_fun_getElem (w.atSide s) fun q : ℝ × ℝ => if |q.1| ≤ r then q.2 else 0

theorem cum_congr_radius {v : Word} {d : Side} {r r' : ℝ} (hr : r ≤ r')
    (h : ∀ q ∈ v.atSide d, |q.1| ≤ r' → |q.1| ≤ r) : v.cum d r' = v.cum d r := by
  rw [cum_eq_list, cum_eq_list]
  exact congrArg List.sum (List.map_congr_left fun q hq =>
    if_congr ⟨h q hq, fun h' => h'.trans hr⟩ rfl rfl)

/-- Just above a radius a finite set has no point. -/
theorem exists_radius_above {S : Set ℝ} (hS : S.Finite) (r : ℝ) :
    ∃ r', r < r' ∧ ∀ m ∈ S, |m| ≤ r' → |m| ≤ r := by
  let T : Finset ℝ := (hS.toFinset.image abs).filter (r < ·)
  have hT : ∀ m ∈ S, r < |m| → |m| ∈ T := fun m hm h =>
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hS.mem_toFinset.2 hm, rfl⟩, h⟩
  by_cases hne : T.Nonempty
  · have hb : r < T.min' hne := (Finset.mem_filter.1 (Finset.min'_mem T hne)).2
    refine ⟨(r + T.min' hne) / 2, by linarith, fun m hm h => ?_⟩
    by_contra hlt
    have := Finset.min'_le T _ (hT m hm (not_le.1 hlt))
    linarith
  · refine ⟨r + 1, by linarith, fun m hm _ => ?_⟩
    by_contra hlt
    exact hne ⟨_, hT m hm (not_le.1 hlt)⟩

/-- If the sites on one side move monotonically and their weight at the origin drops from above
`-2` to at most `-2`, then a nonzero site has reached the origin, and the number of nonzero sites
decreases. -/
theorem cardSites_decrease {w v : Word} {s : Side} (φ : ℝ → ℝ)
    (hv : v.atSide s = (w.atSide s).map fun q => (φ q.1, q.2)) (hvo : v.ordered)
    (hmono : ∀ q ∈ w.atSide s, s.sign * φ 0 ≤ s.sign * φ q.1)
    (h1 : v.cum s 0 ≤ -2) (h2 : -2 < w.cum s 0) : cardSitesSide v s < cardSitesSide w s := by
  have h0 : ∀ q ∈ w.atSide s, φ q.1 = 0 → ∀ q' ∈ w.atSide s, q'.1 = 0 → φ q'.1 = 0 := by
    intro q hq hφ q' hq' hz
    have h3 : (φ q'.1, q'.2) ∈ v.atSide s := by
      rw [hv]; exact List.mem_map.2 ⟨q', hq', rfl⟩
    have h4 : 0 ≤ s.sign * φ q'.1 := (N61_1.entry_props hvo h3).2
    have h5 := hmono q hq
    rw [hφ, mul_zero] at h5
    rw [hz] at h4 ⊢
    exact (mul_eq_zero.1 (le_antisymm h5 h4)).resolve_left (N4_5G.sign_ne s)
  have hcv : v.cum s 0 = ((w.atSide s).map fun q => if φ q.1 = 0 then q.2 else 0).sum := by
    rw [cum_eq_list, hv, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun q _ => if_congr abs_nonpos_iff rfl rfl)
  have hcw : w.cum s 0 = ((w.atSide s).map fun q => if q.1 = 0 then q.2 else 0).sum := by
    rw [cum_eq_list]
    exact congrArg List.sum (List.map_congr_left fun q _ => if_congr abs_nonpos_iff rfl rfl)
  obtain ⟨q₀, hq₀, hφ₀, hne⟩ : ∃ q ∈ w.atSide s, φ q.1 = 0 ∧ q.1 ≠ 0 := by
    by_contra hno
    have hno' : ∀ q ∈ w.atSide s, φ q.1 = 0 → q.1 = 0 := fun q hq h => by
      by_contra h'
      exact hno ⟨q, hq, h, h'⟩
    by_cases h : ∃ q ∈ w.atSide s, φ q.1 = 0
    · obtain ⟨q, hq, hφ⟩ := h
      have h3 : v.cum s 0 = w.cum s 0 := by
        rw [hcv, hcw]
        exact congrArg List.sum (List.map_congr_left fun q' hq' =>
          if_congr ⟨hno' q' hq', h0 q hq hφ q' hq'⟩ rfl rfl)
      linarith
    · have h3 : v.cum s 0 = 0 := by
        rw [hcv]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact if_neg fun e => h ⟨q, hq, e⟩
      linarith
  have hsub : ((v.atSide s).map Prod.fst).toFinset.filter (· ≠ 0) ⊆
      ((((w.atSide s).map Prod.fst).toFinset.filter (· ≠ 0)).erase q₀.1).image φ := by
    intro y hy
    rw [Finset.mem_filter, List.mem_toFinset, hv, List.map_map] at hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy.1
    have hy' : φ q.1 ≠ 0 := hy.2
    exact Finset.mem_image.2 ⟨q.1, Finset.mem_erase.2 ⟨fun e => hy' (e ▸ hφ₀),
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩),
        fun e => hy' (h0 q₀ hq₀ hφ₀ q hq e)⟩⟩, rfl⟩
  have hmem : q₀.1 ∈ ((w.atSide s).map Prod.fst).toFinset.filter (· ≠ 0) :=
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨q₀, hq₀, rfl⟩), hne⟩
  exact (Finset.card_le_card hsub).trans_lt
    (Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hmem))

theorem forall_get_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (P : α → Prop) :
    (∀ i : Fin (List.ofFn f).length, P ((List.ofFn f).get i)) ↔ ∀ i, P (f i) := by
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 (List.mem_ofFn.2 ⟨i, rfl⟩ : f i ∈ List.ofFn f)
    exact hj ▸ h j
  · exact fun h j => List.forall_mem_ofFn_iff.2 h _ (List.get_mem _ _)

theorem measurableSet_disjoint_realTrace_ray (s : Side) :
    MeasurableSet {c : Curve | Disjoint c.realTrace s.ray} := by
  have heq : {c : Curve | Disjoint c.realTrace s.ray} =
      ⋂ n : ℕ, {c : Curve | Disjoint c.trace (realPt '' ((fun r : ℝ => s.sign * r) ''
        Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)))} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter, Set.disjoint_left]
    constructor
    · rintro hd n _ htr ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr.1
      have hray : s.sign * r ∈ s.ray := by
        show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hrp
      exact hd htr hray
    · intro hall x htr hray
      have hx_pos : 0 < s.sign * x := hray
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (s.sign * x)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (s.sign * x)⁻¹
      let n := max n₁ n₂
      have hhi : s.sign * x ≤ (n : ℝ) + 1 := by
        have : (n₁ : ℝ) ≤ n := Nat.cast_le.2 (le_max_left _ _)
        linarith
      have hlo : 1 / ((n : ℝ) + 1) ≤ s.sign * x := by
        have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have : (s.sign * x)⁻¹ < (n : ℝ) + 1 := by
          have : (n₂ : ℝ) ≤ n := Nat.cast_le.2 (le_max_right _ _)
          linarith
        rw [div_le_iff₀ hnp]
        have h1 := mul_lt_mul_of_pos_left this hx_pos
        rw [mul_inv_cancel₀ hx_pos.ne'] at h1
        linarith
      have hx_eq : s.sign * (s.sign * x) = x := by rw [← mul_assoc, N4_5G.sign_sq, one_mul]
      exact hall n htr ⟨x, ⟨s.sign * x, ⟨hlo, hhi⟩, hx_eq⟩, rfl⟩
  rw [heq]
  exact MeasurableSet.iInter fun n => N4_1.measurableSet_disjoint_trace
    ((isCompact_Icc.image (continuous_const.mul continuous_id)).image
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal))

theorem measurableSet_oppCum_ge (k : ℝ) (s : Side) :
    MeasurableSet {w : Word | ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s r} := by
  have hiff : ∀ w : Word, (∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s r) ↔
      (avoid k ≤ w.cum s 0 ∧ ∀ i : Fin (w.atSide s).length, avoid k ≤ w.cum s |((w.atSide s).get i).1|) := by
    intro w
    constructor
    · intro h; exact ⟨h 0 le_rfl, fun i => h _ (abs_nonneg _)⟩
    · rintro ⟨h0, hi⟩ r hr
      let S := Finset.univ.filter fun i : Fin (w.atSide s).length => |((w.atSide s).get i).1| ≤ r
      by_cases hne : S.Nonempty
      · obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image (fun i => |((w.atSide s).get i).1|) hne
        have hle_r : |((w.atSide s).get i₀).1| ≤ r := (Finset.mem_filter.1 hi₀).2
        have hcum_eq : w.cum s r = w.cum s |((w.atSide s).get i₀).1| := by
          unfold Word.cum
          refine Finset.sum_congr rfl fun j _ => if_congr ⟨fun hj => ?_, fun hj => hj.trans hle_r⟩ rfl rfl
          exact hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
        rw [hcum_eq]; exact hi i₀
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hcum_eq : w.cum s r = w.cum s 0 := by
          unfold Word.cum
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : ¬ |((w.atSide s).get j).1| ≤ r := fun h => by
            have : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩
            rw [hne] at this; exact Finset.notMem_empty _ this
          have hj0 : ¬ |((w.atSide s).get j).1| ≤ 0 := fun h => hj (h.trans hr)
          exact (if_neg hj).trans (if_neg hj0).symm
        rw [hcum_eq]; exact h0
  let f : Unit × Word → Bool := fun p => decide (∀ r : ℝ, 0 ≤ r → avoid k ≤ p.2.cum s r)
  have hf_m : Measurable f := by
    apply N42_1WordReads.measurable_of_fixed_counts
    intro nL nR
    have hset : {p : Unit × InteractingSLE.Exist.Staged.WordData nL nR |
        ∀ r : ℝ, 0 ≤ r → avoid k ≤ (N2_3KK.wordOf p.2).cum s r} =
        {p | avoid k ≤ (N2_3KK.wordOf p.2).cum s 0} ∩
          (match s with
          | .left => ⋂ i : Fin nL, {p | avoid k ≤ (N2_3KK.wordOf p.2).cum .left |p.2.1.1 i|}
          | .right => ⋂ i : Fin nR, {p | avoid k ≤ (N2_3KK.wordOf p.2).cum .right |p.2.1.2 i|}) := by
      ext p; simp only [mem_setOf_eq, mem_inter_iff]
      rw [hiff]
      cases s with
      | left =>
        simp only [mem_iInter, mem_setOf_eq, N2_3KK.wordOf, Word.atSide, Side.select]
        exact and_congr_right fun _ => forall_get_ofFn (fun i => (p.2.1.1 i, p.2.2.1 i))
          fun q => avoid k ≤ (N2_3KK.wordOf p.2).cum .left |q.1|
      | right =>
        simp only [mem_iInter, mem_setOf_eq, N2_3KK.wordOf, Word.atSide, Side.select]
        exact and_congr_right fun _ => forall_get_ofFn (fun i => (p.2.1.2 i, p.2.2.2 i))
          fun q => avoid k ≤ (N2_3KK.wordOf p.2).cum .right |q.1|
    have hm_set : MeasurableSet {p : Unit × InteractingSLE.Exist.Staged.WordData nL nR |
        ∀ r : ℝ, 0 ≤ r → avoid k ≤ (N2_3KK.wordOf p.2).cum s r} := by
      rw [hset]
      have hm_w : Measurable (fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR => N2_3KK.wordOf p.2) :=
        N4_6.measurable_wordOf.comp measurable_snd
      refine (measurableSet_le measurable_const
        ((N42_1WordReads.measurable_cum s).comp (measurable_const.prodMk hm_w))).inter ?_
      cases s with
      | left =>
        exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
          ((N42_1WordReads.measurable_cum .left).comp
            ((((measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).abs).prodMk hm_w))
      | right =>
        exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
          ((N42_1WordReads.measurable_cum .right).comp
            ((((measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).abs).prodMk hm_w))
    have hfeq : (fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR => f (p.1, N2_3KK.wordOf p.2)) =
        fun p => if ∀ r : ℝ, 0 ≤ r → avoid k ≤ (N2_3KK.wordOf p.2).cum s r then true else false := by
      funext p; simp [f]
    rw [hfeq]; exact Measurable.ite hm_set measurable_const measurable_const
  have heq : {w : Word | ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s r} =
      (fun w : Word => f ((), w)) ⁻¹' {true} := by
    ext w; simp [f]
  rw [heq]; exact (hf_m.comp (measurable_const.prodMk measurable_id)) (MeasurableSet.singleton true)

theorem measurable_cardSitesSide (s : Side) : Measurable (fun w : Word => cardSitesSide w s) := by
  let f : Unit × Word → ℕ := fun p => cardSitesSide p.2 s
  suffices hf : Measurable f by
    have h1 : Measurable fun w : Word => ((), w) := measurable_const.prodMk measurable_id
    exact hf.comp h1
  apply N42_1WordReads.measurable_of_fixed_counts
  intro nL nR
  -- On fixed counts, `cardSitesSide (wordOf p.2) s` equals the number of indices `i` that are nonzero
  -- AND are the FIRST occurrence of their coordinate value! That's a finite sum of measurable `0/1` indicators!
  have hfirst_card : ∀ (n : ℕ) (x : Fin n → ℝ),
      (((List.ofFn x).toFinset).filter (· ≠ 0)).card =
      ∑ i : Fin n, if (x i ≠ 0 ∧ ∀ j : Fin n, j < i → x j ≠ x i) then (1 : ℕ) else 0 := by
    intro n x
    rw [← Finset.card_filter]
    have himg : ((List.ofFn x).toFinset).filter (· ≠ 0) =
        (Finset.univ.filter fun i : Fin n =>
          x i ≠ 0 ∧ ∀ j : Fin n, j < i → x j ≠ x i).image x := by
      ext y
      rw [Finset.mem_filter, List.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨hy, hy0⟩
        obtain ⟨i, hi⟩ := List.mem_ofFn.1 hy
        obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := Fin n)).has_min {i : Fin n | x i = y} ⟨i, hi⟩
        have hm' : x m = y := hm
        exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm'.symm ▸ hy0,
          fun j hj hxj => hmin j (hxj.trans hm') hj⟩, hm'⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨List.mem_ofFn.2 ⟨i, rfl⟩, (Finset.mem_filter.1 hi).2.1⟩
    rw [himg]
    refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
    have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    have hj' := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
    rcases lt_trichotomy i j with h | h | h
    · exact (hj'.2 i h hij).elim
    · exact h
    · exact (hi'.2 j h hij.symm).elim
  cases s with
  | left =>
    have heq : (fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR => f (p.1, N2_3KK.wordOf p.2)) =
        fun p => ∑ i : Fin nL, if (p.2.1.1 i ≠ 0 ∧ ∀ j : Fin nL, j < i → p.2.1.1 j ≠ p.2.1.1 i) then 1 else 0 := by
      funext p
      have hmap : ((N2_3KK.wordOf p.2).atSide .left).map Prod.fst = List.ofFn p.2.1.1 := by
        simp [N2_3KK.wordOf, Word.atSide, Side.select, List.map_ofFn]; rfl
      unfold f cardSitesSide; rw [hmap]; exact hfirst_card nL p.2.1.1
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    have hcoord : ∀ j : Fin nL, Measurable (fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR => p.2.1.1 j) :=
      fun j => (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
    have h1 : Measurable fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR => p.2.1.1 i ≠ 0 :=
      measurableSet_setOf.1 ((hcoord i) (MeasurableSet.singleton 0)).compl
    have h2 : ∀ j : Fin nL, Measurable fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR =>
        j < i → p.2.1.1 j ≠ p.2.1.1 i := fun j =>
      measurable_const.imp (measurableSet_setOf.1 (measurableSet_eq_fun (hcoord j) (hcoord i)).compl)
    exact measurableSet_setOf.2 (h1.and (Measurable.forall h2))
  | right =>
    have heq : (fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR => f (p.1, N2_3KK.wordOf p.2)) =
        fun p => ∑ i : Fin nR, if (p.2.1.2 i ≠ 0 ∧ ∀ j : Fin nR, j < i → p.2.1.2 j ≠ p.2.1.2 i) then 1 else 0 := by
      funext p
      have hmap : ((N2_3KK.wordOf p.2).atSide .right).map Prod.fst = List.ofFn p.2.1.2 := by
        simp [N2_3KK.wordOf, Word.atSide, Side.select, List.map_ofFn]; rfl
      unfold f cardSitesSide; rw [hmap]; exact hfirst_card nR p.2.1.2
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    have hcoord : ∀ j : Fin nR, Measurable (fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR => p.2.1.2 j) :=
      fun j => (measurable_pi_apply j).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
    have h1 : Measurable fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR => p.2.1.2 i ≠ 0 :=
      measurableSet_setOf.1 ((hcoord i) (MeasurableSet.singleton 0)).compl
    have h2 : ∀ j : Fin nR, Measurable fun p : Unit × InteractingSLE.Exist.Staged.WordData nL nR =>
        j < i → p.2.1.2 j ≠ p.2.1.2 i := fun j =>
      measurable_const.imp (measurableSet_setOf.1 (measurableSet_eq_fun (hcoord j) (hcoord i)).compl)
    exact measurableSet_setOf.2 (h1.and (Measurable.forall h2))

/-- On any killed active step (`a.life ≠ ⊤`) of an ordered ready word `w` satisfying
`∀ r ≥ 0, avoid k ≤ w.cum s.opp r`, if `a` avoids `s.opp.ray`, then:
1. `(a.reword w T).cum s.opp r ≥ avoid k` for all `r ≥ 0` (hence `> -2` at `r = 0`),
2. `cardSitesSide (a.reword w T) s < cardSitesSide w s`! -/
theorem reword_step_decrease {k : ℝ} {w : Word} {s : Side} {a : Stage} {β : ℝ≥0 → ℝ}
    (hk : ordinary k) (hw : w.ready) (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r)
    (hg : a.generated) (hf : a.toDrive.frozen w)
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) β a.life)
    (hfin : a.life ≠ ⊤) :
    let T := a.life.toNNReal
    (a.reword w T).ordered ∧
    (∀ r : ℝ, 0 ≤ r → avoid k ≤ (a.reword w T).cum s.opp r) ∧
    cardSitesSide (a.reword w T) s < cardSitesSide w s := by
  intro T
  have hTl : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
  have hTpos : 0 < T := ENNReal.toNNReal_pos (life_pos_of_path hw hp).ne' hfin
  have hord := (N4_1.terminal_force_order hf hp hTpos hTl.le).1
  have hW := hf.1
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  obtain ⟨hL, hR⟩ := N4_1.stopped_force_read hp hW (fun i => hf.2.1 _ _) (fun j => hf.2.1 _ _)
    hTpos hTl.le hW (fun _ _ => rfl)
  -- Step 1: Show `∀ r ≥ 0, avoid k ≤ (a.reword w T).cum s.opp r`!
  -- First prove it for every unmarked `x ∈ s.opp.ray` (then extend to all `r ≥ 0` by right-continuity!).
  have hcum_unmarked : ∀ x ∈ s.opp.ray, x ∉ (a.reword w T).marks → avoid k ≤ (a.reword w T).cum s.opp |x| := by
    intro x hx hxm
    by_cases hbank : extendFrom QuantumZipper.H (a.unzip T) (x : ℂ) ∈ a.track T
    · -- On the new active flank: every mark on `s.opp` has `|x_j'| ≥ edge > |x|`, so `(a.reword w T).cum s.opp |x| = 0 ≥ avoid k`!
      have hzero_cum : (a.reword w T).cum s.opp |x| = 0 := by
        cases hs : s.opp with
        | left =>
          have hx' : x < 0 := by simpa [Side.ray, Side.sign, hs] using hx
          have hle : -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T - a.W T ≤ x :=
            le_of_not_gt fun he => N42_1NewBank.left_edge_off hg hW hp.1 hTpos hTl.le he hbank
          change (∑ j : Fin (a.reword w T).left.length,
            if |(a.reword w T).xL j| ≤ |x| then (a.reword w T).ρL j else 0) = 0
          refine Finset.sum_eq_zero fun j _ => if_neg ?_
          rw [abs_of_nonpos (hord.2.1 j), abs_of_neg hx']
          have hposj := hL (Fin.cast N15_1M.length_left_rw j) ⟨bot_le, le_rfl⟩
          change a.toDrive.left w (Fin.cast N15_1M.length_left_rw j) T =
            -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r)
              (-w.xL (Fin.cast N15_1M.length_left_rw j)) T at hposj
          rw [N15_1M.xL_rw, hposj]
          have hmono : InteractingSLE.MartChar.RealFlow.rightImg
              (fun r => -a.toDrive.realDriver r) 0 T ≤
              InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r)
                (-w.xL (Fin.cast N15_1M.length_left_rw j)) T :=
            InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
              (neg_nonneg.2 (hw.1.2.1 (Fin.cast N15_1M.length_left_rw j)))
          have hne : (a.reword w T).xL j ≠ x := fun heq => hxm (Or.inr (Or.inl ⟨j, heq⟩))
          rw [N15_1M.xL_rw, hposj] at hne
          exact fun h => hne (le_antisymm (by linarith) (by linarith))
        | right =>
          have hx' : 0 < x := by simpa [Side.ray, Side.sign, hs] using hx
          have hle : x ≤ InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T - a.W T :=
            le_of_not_gt fun he => N42_1NewBank.right_edge_off hg hW hp.1 hTpos hTl.le he hbank
          change (∑ j : Fin (a.reword w T).right.length,
            if |(a.reword w T).xR j| ≤ |x| then (a.reword w T).ρR j else 0) = 0
          refine Finset.sum_eq_zero fun j _ => if_neg ?_
          rw [abs_of_nonneg (hord.2.2.2 j), abs_of_pos hx']
          have hposj := hR (Fin.cast N15_1M.length_right_rw j) ⟨bot_le, le_rfl⟩
          change a.toDrive.right w (Fin.cast N15_1M.length_right_rw j) T =
            InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver
              (w.xR (Fin.cast N15_1M.length_right_rw j)) T at hposj
          rw [N15_1M.xR_rw, hposj]
          have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg
            (hw.1.2.2.2 (Fin.cast N15_1M.length_right_rw j))
          have hne : (a.reword w T).xR j ≠ x := fun heq => hxm (Or.inr (Or.inr ⟨j, heq⟩))
          rw [N15_1M.xR_rw, hposj] at hne
          exact fun h => hne (le_antisymm (by linarith) (by linarith))
      rw [hzero_cum]; unfold avoid; linarith [hk.2]
    · -- Off the new track: surviving real point `y ∈ s.opp.ray` with `w.cum s.opp |y| = (a.reword w T).cum s.opp |x|`!
      obtain ⟨y, hy, -, u, hu, hux⟩ := N42_1InverseOrder.inverse_live hg hW hp.1 hTpos hTl.le hx hbank
      have hym : y ∉ w.marks := fun hm =>
        hxm (by simpa [hux] using N42_1SurvivingMarks.marked_image hw.1 hf hp hTpos hTl.le hm hu)
      have hsurv := N42_1SurvivingRead.surviving_cum hk.1 hw.1 hf hp hTpos hTl.le hym hy hu
      rw [hux, Complex.ofReal_re] at hsurv
      rw [hsurv.2.2]
      exact hopp |y| (abs_nonneg y)
  -- Right-continuity extends `avoid k ≤ (a.reword w T).cum s.opp r` to ALL `r ≥ 0`!
  have hcum_all : ∀ r : ℝ, 0 ≤ r → avoid k ≤ (a.reword w T).cum s.opp r := by
    intro r hr
    obtain ⟨r', hrr', hr'⟩ := exists_radius_above (N4_1.marks_finite (a.reword w T)) r
    have hpos : 0 < r' := hr.trans_lt hrr'
    have habs : |s.opp.sign * r'| = r' := by
      rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hpos]
    have hx : s.opp.sign * r' ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * r')
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]
      exact hpos
    have hnm : s.opp.sign * r' ∉ (a.reword w T).marks := fun hm => by
      have h1 := hr' _ hm habs.le
      rw [habs] at h1
      exact absurd h1 (not_le.2 hrr')
    have h1 := hcum_unmarked _ hx hnm
    rwa [habs, cum_congr_radius hrr'.le fun q hq => hr' q.1 (N61_1.entry_props hord hq).1] at h1
  -- Step 2: `¬ (a.reword w T).ready` implies `(a.reword w T).cum s 0 ≤ -2 < w.cum s 0`,
  -- so some nonzero `s`-mark becomes `0`, while all `0`-marks on side `s` stay `0`!
  have hnot_rdy : ¬ (a.reword w T).ready := N42_1NaturalEnd.not_ready_terminal hf hp hTpos hTl
  have hopp_gt : -2 < (a.reword w T).cum s.opp 0 := by
    have h1 := hcum_all 0 le_rfl
    unfold avoid at h1; linarith [hk.1]
  have hs_le : (a.reword w T).cum s 0 ≤ -2 := by
    by_contra hgt; push_neg at hgt
    apply hnot_rdy
    refine N61_1.ready_of hord fun d => ?_
    by_cases hds : d = s
    · rw [hds]; exact hgt
    · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
      rw [hdo]; exact hopp_gt
  have hw_s_gt : -2 < w.cum s 0 := by
    by_contra hle; push_neg at hle
    apply hw.2
    rw [N15_1.threshold_iff_cum]
    cases s <;> [exact Or.inl hle; exact Or.inr hle]
  refine ⟨hord, hcum_all, ?_⟩
  cases s with
  | left =>
    refine cardSites_decrease (fun x => -InteractingSLE.MartChar.RealFlow.rightImg
      (fun r => -a.toDrive.realDriver r) (-x) T - a.W T) ?_ hord (fun q hq => ?_) hs_le hw_s_gt
    · let G : ℝ × ℝ → ℝ × ℝ := fun q =>
        (-InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r)
          (-q.1) T - a.W T, q.2)
      have h : (List.ofFn w.left.get).map G = List.ofFn (G ∘ w.left.get) := List.map_ofFn
      rw [List.ofFn_get] at h
      refine Eq.trans ?_ h.symm
      refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
      have h1 := hL i ⟨bot_le, le_rfl⟩
      show a.toDrive.left w i T - a.W T = _
      rw [h1]
      rfl
    · have hq0 : 0 ≤ -q.1 := by
        have h1 := (N61_1.entry_props hw.1 hq).2
        simpa [Side.sign] using h1
      have h1 : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T ≤
          InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-q.1) T :=
        InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg hq0
      simp only [Side.sign, neg_zero]
      linarith
  | right =>
    refine cardSites_decrease (fun x => InteractingSLE.MartChar.RealFlow.rightImg
      a.toDrive.realDriver x T - a.W T) ?_ hord (fun q hq => ?_) hs_le hw_s_gt
    · let G : ℝ × ℝ → ℝ × ℝ := fun q =>
        (InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver q.1 T - a.W T, q.2)
      have h : (List.ofFn w.right.get).map G = List.ofFn (G ∘ w.right.get) := List.map_ofFn
      rw [List.ofFn_get] at h
      refine Eq.trans ?_ h.symm
      refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
      have h1 := hR i ⟨bot_le, le_rfl⟩
      show a.toDrive.right w i T - a.W T = _
      rw [h1]
      rfl
    · have hq0 : 0 ≤ q.1 := by
        have h1 := (N61_1.entry_props hw.1 hq).2
        simpa [Side.sign] using h1
      have h1 : InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T ≤
          InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver q.1 T :=
        InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg hq0
      simp only [Side.sign]
      linarith

/-- On any unready ordered word `w` with `∀ r ≥ 0, avoid k ≤ w.cum s.opp r` and a nonempty set of
forward sites `w.sites s ∩ s.ray`, the finite `connect` step to the nearest site `x₀ ∈ w.sites s ∩ s.ray`
produces an ordered word `v = w.atNewRoot k (s.sign * d)` that STILL satisfies `∀ r ≥ 0, avoid k ≤ v.cum s.opp r`
and STRICTLY decreases `cardSitesSide · s`! -/
theorem connect_step_decrease {k : ℝ} {w : Word} {s : Side}
    (hk : ordinary k) (hw : w.ordered) (hnr : ¬ w.ready)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r)
    (hne : (w.sites s ∩ s.ray).Nonempty) :
    let d := (sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray))).toReal
    let v := w.atNewRoot k (s.sign * d)
    0 < d ∧
    ENNReal.ofReal d = sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) ∧
    v.ordered ∧
    (∀ r : ℝ, 0 ≤ r → avoid k ≤ v.cum s.opp r) ∧
    cardSitesSide v s < cardSitesSide w s := by
  obtain ⟨x₀, hx₀, hinf, hd0, hmin⟩ := N42_1ForwardGeometry.nearest_vertex hw s hne
  intro d v
  have hd_eq : d = |x₀| := by
    show (sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray))).toReal = |x₀|
    rw [hinf, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hd_pos : 0 < d := by rw [hd_eq]; exact hd0
  have hofReal_d : ENNReal.ofReal d = sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) := by
    rw [hd_eq, hinf]
  have hx₀_eq : s.sign * d = x₀ := by
    rw [hd_eq]
    cases s with
    | left =>
      have hneg : x₀ < 0 := by simpa [Side.ray, Side.sign] using hx₀.2
      simp [Side.sign, abs_of_neg hneg]
    | right =>
      have hpos : 0 < x₀ := by simpa [Side.ray, Side.sign] using hx₀.2
      simp [Side.sign, abs_of_pos hpos]
  have hv_ord : v.ordered := N5_2.word_ordered _ _ _ _
  -- Since `¬ w.ready` and `w.cum s.opp 0 ≥ avoid k > -2`, we have `w.cum s 0 ≤ -2`!
  have hw_s_le : w.cum s 0 ≤ -2 := by
    have hopp0 : -2 < w.cum s.opp 0 := by
      have h1 := hopp 0 le_rfl; unfold avoid at h1; linarith [hk.1]
    by_contra hgt; push_neg at hgt
    apply hnr; refine N61_1.ready_of hw fun t => ?_
    by_cases hts : t = s
    · rw [hts]; exact hgt
    · have hto : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
      rw [hto]; exact hopp0
  -- 1. Opposite-side cumulative bound `∀ r ≥ 0, avoid k ≤ v.cum s.opp r`!
  have hv_opp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ v.cum s.opp r := by
    intro r hr
    let S_bad : Set ℝ := v.marks ∪ (fun m => m - s.sign * d) '' w.marks ∪ {s.opp.sign * d, -s.opp.sign * d}
    have hfin_bad : S_bad.Finite :=
      ((N4_1.marks_finite v).union ((N4_1.marks_finite w).image _)).union (Set.toFinite _)
    obtain ⟨r', hrr', hr'⟩ := exists_radius_above hfin_bad r
    have hr'_pos : 0 < r' := lt_of_le_of_lt hr hrr'
    set x := s.opp.sign * r'
    have hx_abs : |x| = r' := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'_pos]
    have hx_ray : x ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * r'); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr'_pos
    have hx_not_bad : x ∉ S_bad := fun hm => by
      have h1 := hr' x hm hx_abs.le
      rw [hx_abs] at h1
      exact absurd h1 (not_le.2 hrr')
    have hx_nm_v : x ∉ v.marks := fun hm => hx_not_bad (Or.inl (Or.inl hm))
    have hxy_nm_w : x + s.sign * d ∉ w.marks := fun hm =>
      hx_not_bad (Or.inl (Or.inr ⟨x + s.sign * d, hm, by ring⟩))
    have hr'_ne_d : r' ≠ d := fun heq => hx_not_bad (Or.inr (Or.inl (by simp [x, heq])))
    have hcum_eq : v.cum s.opp r' = v.cum s.opp r :=
      cum_congr_radius hrr'.le fun q hq =>
        hr' q.1 (Or.inl (Or.inl (N61_1.entry_props hv_ord hq).1))
    rw [← hcum_eq, ← hx_abs]
    rcases lt_or_gt_of_ne hr'_ne_d with hlt | hgt
    · -- `|x| < d`: `rear_cum_of_advance` gives `-2 - w.cum s 0 ≥ 0 ≥ avoid k`!
      rw [N42_1ConnectorRead.rear_cum_of_advance hk.1 hw s hd_pos hx_ray (hx_abs.symm ▸ hlt) hofReal_d.le hx_nm_v]
      unfold avoid; linarith [hk.2, hw_s_le]
    · -- `d < |x|`: `x + s.sign * d ∈ s.opp.ray`, so `atNewRoot_heights` gives `v.cum s.opp |x| = w.cum s.opp |x + s.sign * d| ≥ avoid k`!
      have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx_ray; simp [Side.ray] at hx_ray
      have hxy_ray : x + s.sign * d ∈ s.opp.ray := by
        have hsign : s.sign = -s.opp.sign := by cases s <;> simp [Side.opp, Side.sign]
        show 0 < s.opp.sign * (s.opp.sign * r' + s.sign * d)
        rw [hsign, mul_add, ← mul_assoc, N4_5G.sign_sq, one_mul, neg_mul, mul_neg, ← mul_assoc,
          N4_5G.sign_sq, one_mul]
        linarith
      have he := N42_1ConnectorRead.atNewRoot_heights hk.1 w x (s.sign * d) hx0 hxy_nm_w
      rw [N42_1ConnectorRead.heights_side hv_ord k hx_ray hx_nm_v,
          N42_1ConnectorRead.heights_side hw k hxy_ray hxy_nm_w] at he
      have hlam : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne'
      have hsig : s.opp.sign ≠ 0 := by cases s <;> simp [Side.opp, Side.sign]
      have hcum' : v.cum s.opp |x| = w.cum s.opp |x + s.sign * d| :=
        add_left_cancel (mul_left_cancel₀ (mul_ne_zero hsig hlam) he)
      rw [hcum']; exact hopp _ (abs_nonneg _)
  -- 2. Strict decrease of `cardSitesSide · s`: `r ↦ x₀ + r` injects `S_new` into `S_old.erase x₀`!
  let S_old := ((w.atSide s).map Prod.fst).toFinset.filter (· ≠ 0)
  let S_new := ((v.atSide s).map Prod.fst).toFinset.filter (· ≠ 0)
  have hx₀_old : x₀ ∈ S_old := by
    obtain ⟨b, hb⟩ := hx₀.1
    refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨(x₀, b), hb, rfl⟩), ?_⟩
    exact fun h0 => by rw [h0] at hx₀; simp [Side.ray] at hx₀
  have hcard_lt : cardSitesSide v s < cardSitesSide w s := by
    change S_new.card < S_old.card
    have hle : S_new.card ≤ (S_old.erase x₀).card := by
      refine Finset.card_le_card_of_injOn (fun r => x₀ + r) (fun r hr => ?_)
        (fun r₁ _ r₂ _ h => add_left_cancel h)
      have hr1 := Finset.mem_filter.1 (show r ∈ S_new from hr)
      obtain ⟨⟨r', b'⟩, hmem, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hr1.1)
      have hr0 : r' ≠ 0 := hr1.2
      show x₀ + r' ∈ S_old.erase x₀
      have hr_ray : r' ∈ s.ray := by
        have hside := (N61_1.entry_props hv_ord hmem).2
        exact lt_of_le_of_ne hside (fun h => hr0 (by cases s <;> simp [Side.sign] at h <;> linarith))
      have hr_m : r' ∈ v.marks := (N61_1.entry_props hv_ord hmem).1
      have hphys : x₀ + r' ∈ w.marks := by
        rw [← hx₀_eq]; exact N42_1PhysicalMarks.connector_mark_physical hr_m hr0
      have hsum_ray : x₀ + r' ∈ s.ray := by
        show 0 < s.sign * (x₀ + r'); rw [mul_add]; exact add_pos hx₀.2 hr_ray
      have hsite : x₀ + r' ∈ w.sites s := N42_1ConnectorRead.mem_sites_of_mem_marks hw hsum_ray hphys
      obtain ⟨b, hb⟩ := hsite
      refine Finset.mem_erase.2 ⟨fun heq => hr0 (by linarith), Finset.mem_filter.2
        ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨(x₀ + r', b), hb, rfl⟩),
          fun h0 => by rw [h0] at hsum_ray; simp [Side.ray] at hsum_ray⟩⟩
    exact lt_of_le_of_lt hle (Finset.card_erase_lt_of_mem hx₀_old)
  exact ⟨hd_pos, hofReal_d, hv_ord, hv_opp, hcard_lt⟩

/-- A property of the positions of a list given by a function. -/
theorem forall_fst_ofFn {n : ℕ} (f : Fin n → ℝ × ℝ) (P : ℕ → ℝ → Prop) :
    (∀ i : Fin (List.ofFn f).length, P i ((List.ofFn f).get i).1) ↔ ∀ i : Fin n, P i (f i).1 := by
  constructor
  · intro h i
    have h1 := h (Fin.cast List.length_ofFn.symm i)
    have h2 : (List.ofFn f).get (Fin.cast List.length_ofFn.symm i) = f i := by simp
    rw [h2] at h1
    exact h1
  · intro h i
    have h2 : (List.ofFn f).get i = f (Fin.cast List.length_ofFn i) := by
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rfl
    rw [h2]
    exact h (Fin.cast List.length_ofFn i)

/-- Measurable good-step event for the ambient cursor on `Word × HField`: whenever `w.ready` and
`∀ r ≥ 0, avoid k ≤ w.cum s.opp r`, the sampled stage `a` is in `N4_6Gen.Gen` and simple, it avoids
`s.opp.ray`, and if `a.life ≠ ⊤` the reworded word is ordered, unready, retains the opposite
repulsion, has strictly fewer sites, and its force points are the closed positions. -/
def ambGoodStep (k : ℝ) (s : Side) : Set (Word × HField) :=
  {q | q.1.ready → (∀ r : ℝ, 0 ≤ r → avoid k ≤ q.1.cum s.opp r) →
    let a := sampleStage (k, q.1, q.2)
    a ∈ N4_6Gen.Gen ∧
    a ∈ N2_8Transfer.G8 ∧
    0 < a.life ∧
    Disjoint (Curve.ofRaw (PathMeasurable.raw a)).realTrace s.opp.ray ∧
    (a.life ≠ ⊤ →
      let T := a.life.toNNReal
      let w' := N42_1WordReads.rewordC a q.1 T
      w'.ordered ∧
      ¬ w'.ready ∧
      (∀ r : ℝ, 0 ≤ r → avoid k ≤ w'.cum s.opp r) ∧
      cardSitesSide w' s < cardSitesSide q.1 s ∧
      (∀ i : Fin q.1.left.length,
        StageLaw.reg (a.V .left i) T - StageLaw.reg a.W T =
          InteractingSLE.Exist.StagedLaw.markPosL
            (fun r : ℝ => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0) T (q.1.xL i)) ∧
      (∀ j : Fin q.1.right.length,
        StageLaw.reg (a.V .right j) T - StageLaw.reg a.W T =
          InteractingSLE.Exist.StagedLaw.markPos
            (fun r : ℝ => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0) T (q.1.xR j)))}

theorem measurableSet_marks_read {s1 : Word × HField → Stage} (hs1 : Measurable s1) :
    MeasurableSet {q : Word × HField |
      (∀ i : Fin q.1.left.length,
        StageLaw.reg ((s1 q).V .left i) (s1 q).life.toNNReal - StageLaw.reg (s1 q).W (s1 q).life.toNNReal =
          InteractingSLE.Exist.StagedLaw.markPosL
            (fun r : ℝ => StageLaw.reg (s1 q).W r.toNNReal - StageLaw.reg (s1 q).W 0) (s1 q).life.toNNReal (q.1.xL i)) ∧
      (∀ j : Fin q.1.right.length,
        StageLaw.reg ((s1 q).V .right j) (s1 q).life.toNNReal - StageLaw.reg (s1 q).W (s1 q).life.toNNReal =
          InteractingSLE.Exist.StagedLaw.markPos
            (fun r : ℝ => StageLaw.reg (s1 q).W r.toNNReal - StageLaw.reg (s1 q).W 0) (s1 q).life.toNNReal (q.1.xR j))} := by
  let fM : HField × Word → Prop := fun p =>
      (∀ i : Fin p.2.left.length,
        StageLaw.reg ((s1 (p.2, p.1)).V .left i) (s1 (p.2, p.1)).life.toNNReal - StageLaw.reg (s1 (p.2, p.1)).W (s1 (p.2, p.1)).life.toNNReal =
          InteractingSLE.Exist.StagedLaw.markPosL
            (fun r : ℝ => StageLaw.reg (s1 (p.2, p.1)).W r.toNNReal - StageLaw.reg (s1 (p.2, p.1)).W 0) (s1 (p.2, p.1)).life.toNNReal (p.2.xL i)) ∧
      (∀ j : Fin p.2.right.length,
        StageLaw.reg ((s1 (p.2, p.1)).V .right j) (s1 (p.2, p.1)).life.toNNReal - StageLaw.reg (s1 (p.2, p.1)).W (s1 (p.2, p.1)).life.toNNReal =
          InteractingSLE.Exist.StagedLaw.markPos
            (fun r : ℝ => StageLaw.reg (s1 (p.2, p.1)).W r.toNNReal - StageLaw.reg (s1 (p.2, p.1)).W 0) (s1 (p.2, p.1)).life.toNNReal (p.2.xR j))
  have hfM : Measurable fM := by
    apply N42_1WordReads.measurable_of_fixed_counts
    intro nL nR
    let g : HField × InteractingSLE.Exist.Staged.WordData nL nR → Stage :=
      fun p => s1 (N2_3KK.wordOf p.2, p.1)
    have hg : Measurable g :=
      hs1.comp ((N4_6.measurable_wordOf.comp measurable_snd).prodMk measurable_fst)
    have hT : Measurable fun p => (g p).life.toNNReal :=
      ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp hg)
    have hT' : Measurable fun p => ((g p).life.toNNReal : ℝ) := measurable_coe_nnreal_real.comp hT
    have hWm : ∀ t : ℝ, Measurable fun p =>
        StageLaw.reg (g p).W t.toNNReal - StageLaw.reg (g p).W 0 := fun t =>
      (N42_1WordReads.measurable_Wtime.comp (hg.prodMk measurable_const)).sub
        (N42_1WordReads.measurable_Wtime.comp (hg.prodMk measurable_const))
    have hWc : ∀ p, Continuous fun r : ℝ =>
        StageLaw.reg (g p).W r.toNNReal - StageLaw.reg (g p).W 0 := fun p =>
      ((StageLaw.continuous_reg (g p).W).comp continuous_real_toNNReal).sub continuous_const
    have hW0 : ∀ p, StageLaw.reg (g p).W (0 : ℝ).toNNReal - StageLaw.reg (g p).W 0 = 0 :=
      fun p => by simp
    have hV : ∀ (d : Side) (i : ℕ), Measurable fun p =>
        StageLaw.reg ((g p).V d i) (g p).life.toNNReal -
          StageLaw.reg (g p).W (g p).life.toNNReal := fun d i => by
      have hVreg : Measurable (fun a : Stage => fun t : ℝ≥0 => StageLaw.reg (a.V d i) t) :=
        StageLaw.measurable_reg fun r =>
          (measurable_pi_apply r).comp ((measurable_pi_apply i).comp
            ((measurable_pi_apply d).comp
              ((measurable_fst.comp measurable_snd).comp N42_1WordReads.measurable_drive_obs)))
      have hVt : Measurable (fun p : Stage × ℝ≥0 => StageLaw.reg (p.1.V d i) p.2) :=
        (measurable_uncurry_of_continuous_of_measurable
          (fun a : Stage => StageLaw.continuous_reg (a.V d i))
          (fun r => (measurable_pi_apply r).comp hVreg)).comp measurable_swap
      exact (hVt.comp (hg.prodMk hT)).sub (N42_1WordReads.measurable_Wtime.comp (hg.prodMk hT))
    have e : (fun p : HField × InteractingSLE.Exist.Staged.WordData nL nR =>
        fM (p.1, N2_3KK.wordOf p.2)) = fun p =>
        (∀ i : Fin nL, StageLaw.reg ((g p).V .left i) (g p).life.toNNReal -
            StageLaw.reg (g p).W (g p).life.toNNReal =
          InteractingSLE.Exist.StagedLaw.markPosL
            (fun r : ℝ => StageLaw.reg (g p).W r.toNNReal - StageLaw.reg (g p).W 0)
            (g p).life.toNNReal (p.2.1.1 i)) ∧
        (∀ j : Fin nR, StageLaw.reg ((g p).V .right j) (g p).life.toNNReal -
            StageLaw.reg (g p).W (g p).life.toNNReal =
          InteractingSLE.Exist.StagedLaw.markPos
            (fun r : ℝ => StageLaw.reg (g p).W r.toNNReal - StageLaw.reg (g p).W 0)
            (g p).life.toNNReal (p.2.1.2 j)) := by
      funext p
      refine propext (and_congr ?_ ?_)
      · exact forall_fst_ofFn (fun i => (p.2.1.1 i, p.2.2.1 i)) fun i x =>
          StageLaw.reg ((g p).V .left i) (g p).life.toNNReal -
            StageLaw.reg (g p).W (g p).life.toNNReal =
          InteractingSLE.Exist.StagedLaw.markPosL
            (fun r : ℝ => StageLaw.reg (g p).W r.toNNReal - StageLaw.reg (g p).W 0)
            (g p).life.toNNReal x
      · exact forall_fst_ofFn (fun i => (p.2.1.2 i, p.2.2.2 i)) fun i x =>
          StageLaw.reg ((g p).V .right i) (g p).life.toNNReal -
            StageLaw.reg (g p).W (g p).life.toNNReal =
          InteractingSLE.Exist.StagedLaw.markPos
            (fun r : ℝ => StageLaw.reg (g p).W r.toNNReal - StageLaw.reg (g p).W 0)
            (g p).life.toNNReal x
    rw [e]
    refine Measurable.and (Measurable.forall fun i => measurableSet_setOf.1
      (measurableSet_eq_fun (hV .left i) ?_)) (Measurable.forall fun j => measurableSet_setOf.1
      (measurableSet_eq_fun (hV .right j) ?_))
    · exact InteractingSLE.Exist.StagedLaw.measurable_markPosL hWc hWm hW0
        hT' (fun p => NNReal.coe_nonneg _)
        ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    · exact InteractingSLE.Exist.StagedLaw.measurable_markPos hWc hWm hW0
        hT' (fun p => NNReal.coe_nonneg _)
        ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  exact measurableSet_setOf.2 (hfM.comp measurable_swap)

theorem measurableSet_ambGoodStep {k : ℝ} (s : Side) (hsamp : Sampler sampleStage) :
    MeasurableSet (ambGoodStep k s) := by
  let s1 : Word × HField → Stage := fun q => sampleStage (k, q.1, q.2)
  have hs1 : Measurable s1 := hsamp.1.comp (measurable_const.prodMk measurable_id)
  have hT : Measurable fun q => (s1 q).life := PathMeasurable.measurable_life.comp hs1
  let v : Word × HField → Word := fun q =>
    N42_1WordReads.rewordC (s1 q) q.1 (s1 q).life.toNNReal
  have hv : Measurable v := N42_1WordReads.measurable_rewordC.comp
    ((hs1.prodMk (ENNReal.measurable_toNNReal.comp hT)).prodMk measurable_fst)
  have m1 : Measurable fun q : Word × HField => q.1.ready :=
    measurableSet_setOf.1 (measurable_fst N62_4.measurableSet_ready_word)
  have m2 : Measurable fun q : Word × HField => ∀ r : ℝ, 0 ≤ r → avoid k ≤ q.1.cum s.opp r :=
    measurableSet_setOf.1 (measurable_fst (measurableSet_oppCum_ge k s.opp))
  have m3 : Measurable fun q => s1 q ∈ N4_6Gen.Gen :=
    measurableSet_setOf.1 (hs1 N4_6Gen.measurableSet_gen)
  have m4 : Measurable fun q => s1 q ∈ N2_8Transfer.G8 :=
    measurableSet_setOf.1 (hs1 N2_8Transfer.measurableSet_G8)
  have m5 : Measurable fun q => (0 : ℝ≥0∞) < (s1 q).life :=
    measurableSet_setOf.1 (hT measurableSet_Ioi)
  have m6 : Measurable fun q =>
      Disjoint (Curve.ofRaw (PathMeasurable.raw (s1 q))).realTrace s.opp.ray :=
    measurableSet_setOf.1 ((PathMeasurable.measurable_path'.comp hs1)
      (measurableSet_disjoint_realTrace_ray s.opp))
  have m7 : Measurable fun q => (s1 q).life ≠ ⊤ :=
    measurableSet_setOf.1 (hT (measurableSet_singleton ⊤)).compl
  have m8 : Measurable fun q => (v q).ordered :=
    measurableSet_setOf.1 (hv measurableSet_ordered_word)
  have m9 : Measurable fun q => ¬ (v q).ready :=
    measurableSet_setOf.1 (hv N62_4.measurableSet_ready_word).compl
  have m10 : Measurable fun q => ∀ r : ℝ, 0 ≤ r → avoid k ≤ (v q).cum s.opp r :=
    measurableSet_setOf.1 (hv (measurableSet_oppCum_ge k s.opp))
  have m11 : Measurable fun q => cardSitesSide (v q) s < cardSitesSide q.1 s :=
    measurableSet_setOf.1 (measurableSet_lt ((measurable_cardSitesSide s).comp hv)
      ((measurable_cardSitesSide s).comp measurable_fst))
  have m12 := measurableSet_setOf.1 (measurableSet_marks_read hs1)
  exact measurableSet_setOf.2 (m1.imp (m2.imp (m3.and (m4.and (m5.and (m6.and
    (m7.imp (m8.and (m9.and (m10.and (m11.and m12)))))))))))

/-- For EVERY word `w : Word`, `w.field k`-a.e. `h₀` satisfies `(w, h₀) ∈ ambGoodStep k s`! -/
theorem ae_ambGoodStep {k : ℝ} (hk : ordinary k) (s : Side) (hsamp : Sampler sampleStage) (w : Word) :
    ∀ᵐ h₀ ∂w.field k, (w, h₀) ∈ ambGoodStep k s := by
  by_cases hcond : w.ready ∧ ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r
  · obtain ⟨hwr, hopp⟩ := hcond
    have hwo : w.ordered := hwr.1
    have hGw_m : MeasurableSet {h₀ : HField | (w, h₀) ∈ ambGoodStep k s} :=
      (measurable_const.prodMk measurable_id) (measurableSet_ambGoodStep s hsamp)
    obtain ⟨e, X, H, hCC, -, hlaw⟩ := N4_1.coupled_spec hk.1 hwo
    obtain ⟨hXm, ⟨F, B, hP, hC, -⟩, hfg⟩ := hCC
    haveI : IsProbabilityMeasure e.law := hP
    have hR : Runs k w e.law X := ⟨hXm, ⟨F, B, hP, hC.1⟩, hfg⟩
    have hmeas_c : Measurable (fun ω => (X ω, H ω)) := hXm.prodMk hC.2.1
    suffices hmain : ∀ᵐ ω ∂e.law, (w, H ω) ∈ ambGoodStep k s by
      have h1 : ∀ᵐ q ∂coupled k w, (w, q.2) ∈ ambGoodStep k s := by
        rw [← hlaw]
        exact (ae_map_iff hmeas_c.aemeasurable (measurable_snd hGw_m)).2 hmain
      have h2 : ∀ᵐ h₀ ∂(coupled k w).map Prod.snd, (w, h₀) ∈ ambGoodStep k s :=
        (ae_map_iff measurable_snd.aemeasurable hGw_m).2 h1
      rwa [N4_1.coupled_snd' hk.1 hwo] at h2
    have hs1_e : ∀ᵐ ω ∂e.law, sampleStage (k, w, H ω) = X ω :=
      ae_of_ae_map hmeas_c.aemeasurable (hlaw.symm ▸ hsamp.2 k hk w hwr)
    have hgen_e : ∀ᵐ ω ∂e.law, X ω ∈ N4_6Gen.Gen :=
      ae_of_ae_map hmeas_c.aemeasurable (hlaw.symm ▸ N4_6Gen.ae_gen_of_coupled (N4_1.coupled_spec hk.1 hwo))
    -- 1. Unmarked avoidance on `s.opp.ray` via `IGBlueprint.n5_1`:
    have hmiss_rat : ∀ pq : ℚ × ℚ, ∀ᵐ c ∂chordal k w,
        (∃ r, OpenReading w s.opp (Ioo (pq.1 : ℝ) pq.2) r ∧ avoid k ≤ r) →
        Disjoint c.realTrace (Ioo (pq.1 : ℝ) pq.2) := fun pq => by
      by_cases h : ∃ r, OpenReading w s.opp (Ioo (pq.1 : ℝ) pq.2) r ∧ avoid k ≤ r
      · obtain ⟨r, hOR, har⟩ := h
        exact (IGBlueprint.n5_1 k w s.opp (Ioo (pq.1 : ℝ) pq.2) r hk hwr hOR har).mono fun _ hc _ => hc
      · exact Filter.Eventually.of_forall fun _ he => absurd he h
    have hmiss_unm_ch : ∀ᵐ c ∂chordal k w, ∀ x ∈ s.opp.ray, x ∉ w.marks → x ∉ c.realTrace := by
      filter_upwards [ae_all_iff.2 hmiss_rat] with c hc x hxs hxm htr
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((N14_1.eventually_cum_abs hwo s.opp hxs hxm).and
          ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hxs))
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
      have hsub : ∀ y ∈ Ioo (p : ℝ) q, dist y x < ε := fun y hy => by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
      have hOR : OpenReading w s.opp (Ioo (p : ℝ) q) (w.cum s.opp |x|) :=
        ⟨isOpen_Ioo, isConnected_Ioo (by linarith),
          fun y hy => (hball (hsub y hy)).2, fun y hy => (hball (hsub y hy)).1⟩
      exact disjoint_left.1 (hc (p, q) ⟨_, hOR, hopp |x| (abs_nonneg x)⟩) htr ⟨hp2, hq1⟩
    have hXlaw : e.law.map X = stageLaw k w :=
      (N2_3.existsUnique_isStageLaw hk.1 hwo).unique ⟨e, X, hR, hXm.aemeasurable, rfl⟩
        (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hwo))
    have hmiss_unm_e : ∀ᵐ ω ∂e.law, ∀ x ∈ s.opp.ray, x ∉ w.marks → x ∉ (X ω).path.realTrace :=
      ae_of_ae_map hXm.aemeasurable (hXlaw.symm ▸ ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hwo) hmiss_unm_ch)
    -- 2. Mark avoidance on `s.opp.ray` via `N4_4.ae_ne_of_runs_covered` + `N2_5.ae_ne_of_runs_uncovered_good`!
    have hcrit_lt_avoid : crit k < avoid k := by unfold crit avoid; linarith [hk.1, hk.2]
    have hmiss_marks_e : ∀ᵐ ω ∂e.law, ∀ x ∈ w.sites s.opp, x ∈ s.opp.ray →
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := by
      have hfin : (w.sites s.opp ∩ s.opp.ray).Finite :=
        (N42_1ForwardGeometry.finite_sites hwo s.opp).inter_of_left _
      haveI : Countable ↥(w.sites s.opp ∩ s.opp.ray) := hfin.countable.to_subtype
      have h1 : ∀ x : ↥(w.sites s.opp ∩ s.opp.ray), ∀ᵐ ω ∂e.law,
          ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x.1 : ℂ) := fun x => by
        have hcr : crit k < w.cum s.opp |x.1| := lt_of_lt_of_le hcrit_lt_avoid (hopp |x.1| (abs_nonneg _))
        by_cases hcov : ∃ y ∈ w.sites s.opp, |y| < |x.1|
        · exact N4_4.ae_ne_of_runs_covered hk hwo x.2.1 x.2.2 hcov hcr hR
        · exact N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hk.1 hwo x.2.2 hcov hcr hR
      filter_upwards [ae_all_iff.2 h1] with ω hω x hx hxr t ht
      exact hω ⟨x, hx, hxr⟩ t ht
    have hinj_e : ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} := by
      rcases lt_or_eq_of_le hk.2 with hlt | heq
      · exact N2_8.ae_inj_of_runs hk.1 hlt hwo hR
      · subst heq; exact N2_8Four.injAtFour w e X hR
    filter_upwards [hs1_e, hgen_e, hinj_e, hfg, hC.1.2.2.2.2, hmiss_unm_e, hmiss_marks_e] with
      ω h1e hge hinj ⟨hfr, hgn⟩ hp hunm hmk
    have hg8_e : X ω ∈ N2_8Transfer.G8 := N2_8Transfer.mem_G8 hfr hgn hp.1 hinj
    have hpos_e : (0 : ℝ≥0∞) < (X ω).life := life_pos_of_path hwr hp
    have hgood : X ω ∈ PathMeasurable.good := PathMeasurable.good_of_generated hgn
    have hpath_eq : Curve.ofRaw (PathMeasurable.raw (X ω)) = (X ω).path :=
      (PathMeasurable.path_eq_raw hgood).symm
    have hdisj_e : Disjoint (Curve.ofRaw (PathMeasurable.raw (X ω))).realTrace s.opp.ray := by
      rw [hpath_eq, Set.disjoint_left]
      intro x htr hxr
      by_cases hxm : x ∈ w.marks
      · have hxsite : x ∈ w.sites s.opp := N42_1ConnectorRead.mem_sites_of_mem_marks hwo hxr hxm
        -- Since `realPt x ∈ (X ω).path.trace` and `hgn : (X ω).generated`, `∃ t ≤ life, (X ω).η t = x`!
        have htr' : realPt x ∈ (Curve.ofRaw (PathMeasurable.raw (X ω))).trace := by rwa [hpath_eq]
        rw [N4_1.trace_ofRaw] at htr'
        obtain ⟨u, hu⟩ := htr'
        rw [PathMeasurable.raw_apply, if_pos hgood] at hu
        unfold Stage.fromTime at hu
        by_cases hu1 : (u : ℝ) < 1
        · rw [if_pos hu1] at hu
          have hη : (X ω).η ((u : ℝ) / (1 - (u : ℝ))).toNNReal = (x : ℂ) :=
            OnePoint.coe_injective hu
          by_cases htl : ((((u : ℝ) / (1 - (u : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ (X ω).life
          · exact hmk x hxsite hxr _ htl hη
          · have hlt : (X ω).life ≤ ((((u : ℝ) / (1 - (u : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) := le_of_not_ge htl
            have hfin : (X ω).life ≠ ⊤ := fun htop => htl (htop ▸ le_top)
            have hη' : (X ω).η (X ω).life.toNNReal = (x : ℂ) := by
              rw [← hgn.2.2.1 _ hlt]; exact hη
            exact hmk x hxsite hxr _ (le_of_eq (ENNReal.coe_toNNReal hfin)) hη'
        · rw [if_neg hu1] at hu
          unfold Stage.endPoint at hu
          by_cases htop : (X ω).life = ⊤
          · rw [if_pos htop] at hu
            exact OnePoint.coe_ne_infty (x : ℂ) hu.symm
          · rw [if_neg htop] at hu
            exact hmk x hxsite hxr _ (le_of_eq (ENNReal.coe_toNNReal htop)) (OnePoint.coe_injective hu)
      · exact hunm x hxr hxm htr
    refine fun _ _ => ?_
    show sampleStage (k, w, H ω) ∈ N4_6Gen.Gen ∧ _
    dsimp only
    rw [h1e]
    refine ⟨hge, hg8_e, hpos_e, hdisj_e, fun hfin => ?_⟩
    have hTl : ((X ω).life.toNNReal : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hfin
    have hTpos : 0 < (X ω).life.toNNReal :=
      ENNReal.toNNReal_pos (life_pos_of_path hwr hp).ne' hfin
    obtain ⟨hord_rw, hopp_rw, hcard_rw⟩ := reword_step_decrease hk hwr hopp hgn hfr hp hfin
    have hnot_rdy : ¬ ((X ω).reword w (X ω).life.toNNReal).ready :=
      N42_1NaturalEnd.not_ready_terminal hfr hp hTpos hTl
    have hW := hfr.1
    have hWc : Continuous (X ω).toDrive.realDriver := hW.comp continuous_real_toNNReal
    have hW0 : (X ω).toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hp.1
    have hWreg_eq : (fun r : ℝ => StageLaw.reg (X ω).W r.toNNReal - StageLaw.reg (X ω).W 0) =
        (X ω).toDrive.realDriver := by
      funext r
      rw [StageLaw.reg_eq hW, show (X ω).W 0 = 0 from hp.1, sub_zero]
      rfl
    have hWT : (X ω).toDrive.realDriver (X ω).life.toNNReal = (X ω).W (X ω).life.toNNReal := by
      simp [Drive.realDriver]
    obtain ⟨hL, hR⟩ := N4_1.stopped_force_read hp hW (fun i => hfr.2.1 _ _) (fun j => hfr.2.1 _ _)
      hTpos hTl.le hW (fun _ _ => rfl)
    rw [N42_1WordReads.rewordC_eq hfr]
    refine ⟨hord_rw, hnot_rdy, hopp_rw, hcard_rw, fun i => ?_, fun j => ?_⟩
    · rw [hWreg_eq, InteractingSLE.Sec5.CrossCond.Gen.markPosL_eq_rightImg_of_nonpos hWc hW0
        (NNReal.coe_nonneg _) (hwo.2.1 i), StageLaw.reg_eq (hfr.2.1 _ _), StageLaw.reg_eq hW, hWT]
      exact congrArg (· - (X ω).W (X ω).life.toNNReal) (hL i ⟨bot_le, le_rfl⟩)
    · rw [hWreg_eq, InteractingSLE.Sec5.CrossCond.Gen.markPos_eq_rightImg_of_nonneg hWc hW0
        (NNReal.coe_nonneg _) (hwo.2.2.2 j), StageLaw.reg_eq (hfr.2.1 _ _), StageLaw.reg_eq hW, hWT]
      exact congrArg (· - (X ω).W (X ω).life.toNNReal) (hR j ⟨bot_le, le_rfl⟩)
  · exact Filter.Eventually.of_forall fun _ h1 h2 => (hcond ⟨h1, h2⟩).elim

/-- What a good step gives for an active cursor. -/
theorem ambGood_active {k : ℝ} {s : Side} {w : Word} {h' : HField}
    (hwo : w.ordered) (hrdy : w.ready) (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r)
    (hg : (w, h') ∈ ambGoodStep k s) :
    let a := sampleStage (k, w, h')
    a ∈ N4_6Gen.Gen ∧ a ∈ N2_8Transfer.G8 ∧ 0 < a.life ∧ Disjoint a.path.realTrace s.opp.ray ∧
    (a.life ≠ ⊤ →
      let T := a.life.toNNReal
      ¬ (a.reword w T).ready ∧
      (∀ i : Fin w.left.length,
        a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
          (fun r => -a.toDrive.realDriver r) (-w.xL i) T) ∧
      (∀ j : Fin w.right.length,
        a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
          a.toDrive.realDriver (w.xR j) T)) := by
  intro a
  obtain ⟨hge, hg8, hpos, hdisj, hfin_all⟩ := hg hrdy hopp
  have hW : Continuous a.W := hge.1.1.1
  have hV : ∀ d i, Continuous (a.V d i) := hge.1.1.2.1
  have hW0 : a.W 0 = 0 := hge.1.2.1
  have hgood := PathMeasurable.good_of_generated (N4_6Gen.generated_of_mem hge)
  have hdisj' : Disjoint a.path.realTrace s.opp.ray := by
    rw [PathMeasurable.path_eq_raw hgood]
    exact hdisj
  refine ⟨hge, hg8, hpos, hdisj', fun hfin => ?_⟩
  obtain ⟨-, hnr, -, -, hML, hMR⟩ := hfin_all hfin
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hWreg_eq : (fun r : ℝ => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0) =
      a.toDrive.realDriver := by
    funext r
    rw [StageLaw.reg_eq hW, hW0, sub_zero]
    rfl
  have hWT : a.toDrive.realDriver a.life.toNNReal = a.W a.life.toNNReal := by
    simp [Drive.realDriver]
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · intro hr
    refine hnr ?_
    show (N42_1WordReads.rewordC a w a.life.toNNReal).ready
    rwa [rewordC_of_continuous ⟨hW, hV⟩]
  · have h1 : StageLaw.reg (a.V .left i) a.life.toNNReal - StageLaw.reg a.W a.life.toNNReal =
        InteractingSLE.Exist.StagedLaw.markPosL
          (fun r : ℝ => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0) a.life.toNNReal
          (w.xL i) := hML i
    rw [hWreg_eq, InteractingSLE.Sec5.CrossCond.Gen.markPosL_eq_rightImg_of_nonpos hWc hW0'
      (NNReal.coe_nonneg _) (hwo.2.1 i), StageLaw.reg_eq (hV _ _), StageLaw.reg_eq hW, hWT] at h1
    exact sub_left_injective h1
  · have h1 : StageLaw.reg (a.V .right j) a.life.toNNReal - StageLaw.reg a.W a.life.toNNReal =
        InteractingSLE.Exist.StagedLaw.markPos
          (fun r : ℝ => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0) a.life.toNNReal
          (w.xR j) := hMR j
    rw [hWreg_eq, InteractingSLE.Sec5.CrossCond.Gen.markPos_eq_rightImg_of_nonneg hWc hW0'
      (NNReal.coe_nonneg _) (hwo.2.2.2 j), StageLaw.reg_eq (hV _ _), StageLaw.reg_eq hW, hWT] at h1
    exact sub_left_injective h1

/-! ### 3. Full ambient cursor match and uniform finite termination (`ambCursor_terminates`) -/

/-- The code `q` describes the cursor `c`. -/
def CodeMatch (q : CursorCode × HField) (c : Cursor) : Prop :=
  q.1.2.2.1 = c.done ∧ q.1.2.1 = c.w ∧ q.2 = c.h ∧ q.1.2.2.2 = c.past ∧ c.w.ordered ∧
  ContinuousOn c.chart (closure half) ∧ MapsTo c.chart (closure half) (closure half) ∧
  (∀ z : N42_1ChartRead.K, q.1.1 z = c.chart z) ∧
  (c.done = false → c.past.finish = c.chart (pt 0))

theorem codeMatch_step {k : ℝ} {s : Side} {q : CursorCode × HField} {c : Cursor}
    (hm : CodeMatch q c)
    (hg : c.done = false → c.w.ready → sampleStage (k, c.w, c.h) ∈ N4_6Gen.Gen ∧
      ((sampleStage (k, c.w, c.h)).life ≠ ⊤ → (N42_1WordReads.rewordC (sampleStage (k, c.w, c.h))
        c.w (sampleStage (k, c.w, c.h)).life.toNNReal).ordered)) :
    CodeMatch (stepCode k s q) (c.step k s) := by
  have htr_line : ∀ x : ℝ, (linePiece 0 x).trace ⊆ closure half := fun x => by
    have hc1 : ContinuousOn (fun t : ℝ => realPt (0 + t * (x - 0))) unitInterval :=
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    rw [show linePiece 0 x = Curve.ofRaw (N1_1.rawOf hc1) from N1_1.ofFun_eq_rawOf hc1, N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩; exact N9_8.realPt_mem_closure_half _
  have htr_ray : (alongRay s).trace ⊆ closure half := by
    rw [N14_1.alongRay_eq, N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    change N14_1.rayFun s u ∈ closure half
    unfold N14_1.rayFun; split_ifs
    · exact N9_8.realPt_mem_closure_half _
    · exact N17_2Chart.pole_mem
  obtain ⟨hdone, hw, hh, hpast, hword, hch_c, hch_m, hch_eq, hfin⟩ := hm
  unfold CodeMatch
  by_cases hd : c.done = true
  · have h1 : c.step k s = c := by unfold Cursor.step; rw [if_pos hd]
    have h2 : stepCode k s q = q := by unfold stepCode; exact if_pos (hdone.trans hd)
    rw [h1, h2]
    exact ⟨hdone, hw, hh, hpast, hword, hch_c, hch_m, hch_eq, hfin⟩
  · have hdf : c.done = false := Bool.eq_false_iff.2 hd
    unfold Cursor.step stepCode
    simp only [hdone, hw, hh, hpast, hd, Bool.false_eq_true, ↓reduceIte]
    have hfin_n : c.past.finish = c.chart (pt 0) := hfin hdf
    by_cases hrdy : c.w.ready
    · simp only [hrdy, ↓reduceIte]
      unfold Cursor.activeStep
      set a : Stage := sampleStage (k, c.w, c.h)
      obtain ⟨hgen_m, hrew_ord_m⟩ := hg hdf hrdy
      have hgen : a.generated := N4_6Gen.generated_of_mem hgen_m
      have hW : Continuous a.W := hgen_m.1.1.1
      have hV : ∀ d i, Continuous (a.V d i) := hgen_m.1.1.2.1
      have hηc : Continuous a.η := hgen_m.1.1.2.2
      have hW0 : a.W 0 = 0 := hgen_m.1.2.1
      have hgood : a ∈ PathMeasurable.good := hgen_m.1.2.2
      have hpath_eq : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
        (PathMeasurable.path_eq_raw hgood).symm
      have ha_tr : a.path.trace ⊆ closure half := by
        rw [← hpath_eq, N4_1.trace_ofRaw]
        rintro _ ⟨u, rfl⟩
        rw [PathMeasurable.raw_apply, if_pos hgood]
        have hη_ge : ∀ t : ℝ≥0, 0 ≤ (a.η t).im := N2_3.eta_im_nonneg hgen
        unfold Stage.fromTime; split_ifs
        · exact N1_1.pt_mem_cl (hη_ge _)
        · unfold Stage.endPoint; split_ifs
          · exact N17_2Chart.pole_mem
          · exact N1_1.pt_mem_cl (hη_ge _)
      have hmap_eq : N42_1RecordOperations.mapCurve q.1.1 (Curve.ofRaw (PathMeasurable.raw a)) =
          a.path.map c.chart := by
        rw [hpath_eq]
        exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq ha_tr
      have ha_start : (a.path.map c.chart).start = c.chart (pt 0) := by
        have hK : IsCompact (closure half) := isClosed_closure.isCompact
        rw [N17_2Chart.map_eq hK ha_tr hch_c, N4_3Rep.start_ofRaw]
        change c.chart (a.path.rep 0) = _
        have ha0 : a.path.start = pt 0 := by
          rw [← hpath_eq, N4_3Rep.start_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
          simp [Stage.fromTime, N4_1.eta_zero hgen]
        have hrep0 : a.path.rep 0 = a.path.start := by simp [Curve.start, Curve.run]
        rw [hrep0, ha0]
      have hjoin_eq : N1_1J.joinC (c.past, N42_1RecordOperations.mapCurve q.1.1 (Curve.ofRaw (PathMeasurable.raw a))) =
          c.past.join (a.path.map c.chart) := by
        rw [hmap_eq]
        exact N1_1J.joinC_eq_join (hfin_n.trans ha_start.symm)
      by_cases hl : a.life = ⊤
      · simp only [hl, ↓reduceIte, Cursor.complete]
        exact ⟨(by first | trivial | rfl), (by first | trivial | rfl), (by first | trivial | rfl), hjoin_eq, hword, hch_c, hch_m, hch_eq,
          fun hf => Bool.noConfusion (show true = false from hf)⟩
      · simp only [hl, ↓reduceIte]
        set t : ℝ≥0 := a.life.toNNReal
        have htl : (t : ℝ≥0∞) ≤ a.life := le_of_eq (ENNReal.coe_toNNReal hl)
        have hzc_props : ContinuousOn (a.zipChart t) (closure half) ∧
            MapsTo (a.zipChart t) (closure half) (closure half) ∧
            (∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z)) ∧
            a.zipChart t (pt 0) = pt (a.η t) := by
          by_cases ht0 : t = 0
          · rw [ht0]
            have h0 := N42_1Origin.zipChart_zero hW hW0
            refine ⟨continuousOn_id.congr h0, fun z hz => by rw [h0 hz]; exact hz, fun z hz => ?_, ?_⟩
            · rw [h0 (subset_closure ⟨z, hz, rfl⟩)]
              have hz0 := QuantumZipper.E6.fwdMapInv_zero_eq_self
                (W := a.toDrive.realDriver) (hW.comp continuous_real_toNNReal)
                (by simpa [Drive.realDriver] using hW0) hz
              exact (congrArg pt hz0).symm
            · rw [h0 N6_6.pt_zero_mem_closure_half]
              exact (congrArg pt (N4_1.eta_zero hgen)).symm
          · have h := N42_1ClosedChart.zipChart_closed hgen hW hW0 (pos_iff_ne_zero.2 ht0) htl
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        have hcc_eq : ∀ z : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t z = a.zipChart t z :=
          N42_1StageChartCode.chartCode_eq hW hW0 t hzc_props.1 hzc_props.2.2.1
        have hcomp_eq : ∀ z : N42_1ChartRead.K,
            N42_1RecordOperations.compCode (q.1.1, N42_1StageChartCode.chartCode a t) z =
              (c.chart ∘ a.zipChart t) z := fun z => by
          have hmaps_z : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t w ∈ closure half :=
            fun w => by rw [hcc_eq w]; exact hzc_props.2.1 w.2
          rw [N42_1RecordOperations.compCode_eq hmaps_z z, hch_eq]
          show c.chart (N42_1StageChartCode.chartCode a t z) = c.chart (a.zipChart t z)
          rw [hcc_eq z]
        have hreword_eq : N42_1WordReads.rewordC a c.w t = a.reword c.w t := by
          unfold N42_1WordReads.rewordC Stage.reword
          simp_rw [StageLaw.reg_eq hW, StageLaw.reg_eq (hV _ _)]
          rfl
        have hact_eq : N62_4.activeCode k a c.h t = a.active k c.h t :=
          N62_4.activeCode_eq hW hW0
        have hrew_ord : (a.reword c.w t).ordered := by
          rw [← hreword_eq]
          exact hrew_ord_m hl
        have hfin_next : (c.past.join (a.path.map c.chart)).finish =
            (c.chart ∘ a.zipChart t) (pt 0) := by
          rw [← hjoin_eq]
          have ha_fin : (a.path.map c.chart).finish = c.chart (pt (a.η t)) := by
            have hK : IsCompact (closure half) := isClosed_closure.isCompact
            rw [N17_2Chart.map_eq hK ha_tr hch_c, N4_3Rep.finish_ofRaw]
            change c.chart (a.path.rep 1) = _
            have ha1 : a.path.finish = pt (a.η t) := by
              rw [← hpath_eq, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
              simp [Stage.fromTime, Stage.endPoint, hl, t]
            have hrep1 : a.path.rep 1 = a.path.finish := by simp [Curve.finish, Curve.run]
            rw [hrep1, ha1]
          have hconc_fin := finish_joinC (hfin_n.trans ha_start.symm)
          rw [hmap_eq, hconc_fin, ha_fin, Function.comp_apply, hzc_props.2.2.2]
        exact ⟨(by first | trivial | rfl), hreword_eq, hact_eq, hjoin_eq, hrew_ord,
          hch_c.comp hzc_props.1 hzc_props.2.1, hch_m.comp hzc_props.2.1, hcomp_eq, fun _ => hfin_next⟩
    · -- `connect` branch!
      simp only [hrdy, ↓reduceIte]
      unfold Cursor.connect
      by_cases hemp : c.w.sites s ∩ s.ray = ∅
      · have hd_top : forwardDist s c.w = ⊤ := (forwardDist_eq_top_iff s c.w).2 hemp
        simp only [hemp, hd_top, ↓reduceIte, Cursor.complete]
        have hmap_r : N42_1RecordOperations.mapCurve q.1.1 (alongRay s) =
            (alongRay s).map c.chart :=
          N42_1RecordOperations.mapCurve_eq hch_c hch_eq htr_ray
        have hr_st : ((alongRay s).map c.chart).start = c.chart (pt 0) := by
          have hK : IsCompact (closure half) := isClosed_closure.isCompact
          rw [N17_2Chart.map_eq hK htr_ray hch_c, N4_3Rep.start_ofRaw]
          have hrep0 : (alongRay s).rep 0 = (alongRay s).start := by simp [Curve.start, Curve.run]
          change c.chart ((alongRay s).rep 0) = _
          rw [hrep0, alongRay_start s]
        have hjoin_r : N1_1J.joinC (c.past, N42_1RecordOperations.mapCurve q.1.1 (alongRay s)) =
            c.past.join ((alongRay s).map c.chart) := by
          rw [hmap_r]; exact N1_1J.joinC_eq_join (hfin_n.trans hr_st.symm)
        exact ⟨(by first | trivial | rfl), (by first | trivial | rfl), (by first | trivial | rfl), hjoin_r, hword, hch_c, hch_m, hch_eq,
          fun hf => Bool.noConfusion (show true = false from hf)⟩
      · have hd_ne : forwardDist s c.w ≠ ⊤ := fun h => hemp ((forwardDist_eq_top_iff s c.w).1 h)
        simp only [hemp, hd_ne, ↓reduceIte]
        set x : ℝ := s.sign * sInf (abs '' (c.w.sites s ∩ s.ray))
        have hx_eq : s.sign * (forwardDist s c.w).toReal = x := by
          rw [forwardDist_toReal_eq hemp]
        rw [hx_eq]
        have htr_aff : translate x = N17_2Chart.aff 1 x := translate_eq_aff x
        have htr_c : ContinuousOn (translate x) (closure half) := by
          rw [htr_aff]; exact (N17_2Chart.continuous_aff one_pos x).continuousOn
        have htr_m : MapsTo (translate x) (closure half) (closure half) := by
          rw [htr_aff]; exact N17_2Chart.mapsTo_aff one_pos x
        have hcomp_eq : ∀ z : N42_1ChartRead.K,
            N42_1RecordOperations.compCode (q.1.1, N42_1RecordOperations.translateCode x) z =
              (c.chart ∘ translate x) z := fun z => by
          rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps x) z, hch_eq]
          rfl
        have hroot_eq : N42_1RootCode.root k c.w x = c.w.atNewRoot k x := by
          rw [N42_1RootCode.root_eq_steps hword k x]
          unfold Word.atNewRoot N7_1H.stepsOf
          rw [N42_1Connector.breaks_eq_marksF]
        have hflow_eq : InteractingSLE.Exist.flowField x 0 c.h =
            pullAdd hWin (fun z : ℂ => z + (x : ℂ)) (fun _ => 0) c.h :=
          (N42_1Translation.pullAdd_translate x 0 c.h).symm
        have hline_map : N42_1RecordOperations.mapCurve q.1.1
            (Curve.ofRaw (N42_1RecordOperations.rawLine x)) = (linePiece 0 x).map c.chart := by
          rw [N42_1RecordOperations.linePiece_eq x]
          exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq (htr_line x)
        have hl_st : ((linePiece 0 x).map c.chart).start = c.chart (pt 0) := by
          have hK : IsCompact (closure half) := isClosed_closure.isCompact
          rw [N17_2Chart.map_eq hK (htr_line x) hch_c, N4_3Rep.start_ofRaw]
          have hrep0 : (linePiece 0 x).rep 0 = (linePiece 0 x).start := by simp [Curve.start, Curve.run]
          have hst0 : (linePiece 0 x).start = pt 0 := by
            rw [← N42_1RecordOperations.linePiece_eq x, N4_3Rep.start_ofRaw]; simp [N42_1RecordOperations.rawLine, realPt]
          change c.chart ((linePiece 0 x).rep 0) = _
          rw [hrep0, hst0]
        have hjoin_l : N1_1J.joinC (c.past, N42_1RecordOperations.mapCurve q.1.1
            (Curve.ofRaw (N42_1RecordOperations.rawLine x))) =
            c.past.join ((linePiece 0 x).map c.chart) := by
          rw [hline_map]; exact N1_1J.joinC_eq_join (hfin_n.trans hl_st.symm)
        have hfin_next : (c.past.join ((linePiece 0 x).map c.chart)).finish =
            (c.chart ∘ translate x) (pt 0) := by
          rw [← hjoin_l]
          have hl_fin : ((linePiece 0 x).map c.chart).finish = c.chart (realPt x) := by
            have hK : IsCompact (closure half) := isClosed_closure.isCompact
            rw [N17_2Chart.map_eq hK (htr_line x) hch_c, N4_3Rep.finish_ofRaw]
            have hrep1 : (linePiece 0 x).rep 1 = (linePiece 0 x).finish := by simp [Curve.finish, Curve.run]
            have hfn1 : (linePiece 0 x).finish = realPt x := by
              rw [← N42_1RecordOperations.linePiece_eq x, N4_3Rep.finish_ofRaw]
              show realPt (((1 : unitInterval) : ℝ) * x) = realPt x
              rw [Set.Icc.coe_one, one_mul]
            change c.chart ((linePiece 0 x).rep 1) = _
            rw [hrep1, hfn1]
          have hconc_fin := finish_joinC (hfin_n.trans hl_st.symm)
          rw [hline_map, hconc_fin, hl_fin]
          change c.chart (realPt x) = c.chart (translate x (pt 0))
          rw [translate_pt_zero]
        have hnew_ord : (c.w.atNewRoot k x).ordered := by
          unfold Word.atNewRoot; exact N5_2.word_ordered _ _ _ _
        exact ⟨(by first | trivial | rfl), hroot_eq, hflow_eq, hjoin_l, hnew_ord,
          hch_c.comp htr_c htr_m, hch_m.comp htr_m, hcomp_eq, fun _ => hfin_next⟩

/-- A good step keeps the opposite repulsion and removes a site. -/
theorem ambStep_word {k : ℝ} {s : Side} {c : Cursor} (hk : ordinary k) (hd : c.done = false)
    (hwo : c.w.ordered) (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c.w.cum s.opp r)
    (hg : (c.w, c.h) ∈ ambGoodStep k s) :
    (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c.step k s).w.cum s.opp r) ∧
    ((c.step k s).done = false → cardSitesSide (c.step k s).w s < cardSitesSide c.w s) := by
  have hd' : ¬ c.done = true := by rw [hd]; decide
  by_cases hrdy : c.w.ready
  · obtain ⟨hge, -, -, -, hrew⟩ := hg hrdy hopp
    have hst : c.step k s = c.activeStep k := by
      unfold Cursor.step
      rw [if_neg hd', if_pos hrdy]
    rw [hst]
    by_cases hl : (sampleStage (k, c.w, c.h)).life = ⊤
    · have h1 : c.activeStep k = c.complete (sampleStage (k, c.w, c.h)).path := by
        unfold Cursor.activeStep
        exact if_pos hl
      rw [h1]
      exact ⟨hopp, fun hf => Bool.noConfusion (show true = false from hf)⟩
    · obtain ⟨-, -, h3, h4, -, -⟩ := hrew hl
      have h1 : (c.activeStep k).w = N42_1WordReads.rewordC (sampleStage (k, c.w, c.h)) c.w
          (sampleStage (k, c.w, c.h)).life.toNNReal := by
        rw [rewordC_of_continuous ⟨hge.1.1.1, hge.1.1.2.1⟩]
        unfold Cursor.activeStep
        exact congrArg Cursor.w (if_neg hl)
      rw [h1]
      exact ⟨h3, fun _ => h4⟩
  · have hst : c.step k s = c.connect k s := by
      unfold Cursor.step
      rw [if_neg hd', if_neg hrdy]
    rw [hst]
    by_cases hemp : c.w.sites s ∩ s.ray = ∅
    · have h1 : c.connect k s = c.complete (alongRay s) := by
        unfold Cursor.connect
        exact if_pos hemp
      rw [h1]
      exact ⟨hopp, fun hf => Bool.noConfusion (show true = false from hf)⟩
    · obtain ⟨-, -, -, h3, h4⟩ := connect_step_decrease hk hwo hrdy hopp
        (Set.nonempty_iff_ne_empty.2 hemp)
      have h5 : (sInf (ENNReal.ofReal ∘ abs '' (c.w.sites s ∩ s.ray))).toReal =
          sInf (abs '' (c.w.sites s ∩ s.ray)) := by
        rw [← forwardDist_eq, forwardDist_toReal_eq hemp]
      have h1 : (c.connect k s).w = c.w.atNewRoot k (s.sign *
          (sInf (ENNReal.ofReal ∘ abs '' (c.w.sites s ∩ s.ray))).toReal) := by
        rw [h5]
        unfold Cursor.connect
        exact congrArg Cursor.w (if_neg hemp)
      rw [h1]
      exact ⟨h3, fun _ => h4⟩

/-- For `(p.actual k).field k`-a.e. `h` (when `p` is valid, `endsOK`, `p.required s`, and satisfies
opposite-side repulsion `∀ r ≥ 0, avoid k < (ambientWord p k s).cum s.opp r`):
- At EVERY step `n : ℕ`, `ambCodeN p k s n h` matches `ambCursor p k s h n` (word, field, chart on
  `closure half`, done flag, past curve);
- Every active step avoids `s.opp.ray` and lies in `N4_6Gen.Gen`;
- `cardSitesSide (ambCursor p k s h n).w s + n ≤ (p.wall s).steps.length` whenever `done = false`;
- Hence `(ambCursor p k s h (ambTermBound p s)).done = true` and `ambArc p k s h = ambArcCode p k s h`! -/
theorem ambCursor_terminates {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    ∀ᵐ h ∂(p.actual k).field k,
      (∀ n : ℕ,
        (ambCodeN p k s n h).1.2.2.1 = (ambCursor p k s h n).done ∧
        (ambCodeN p k s n h).1.2.1 = (ambCursor p k s h n).w ∧
        (ambCodeN p k s n h).2 = (ambCursor p k s h n).h ∧
        (ambCodeN p k s n h).1.2.2.2 = (ambCursor p k s h n).past ∧
        (ambCursor p k s h n).w.ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s h n).w.cum s.opp r) ∧
        ((ambCursor p k s h n).done = false →
          cardSitesSide (ambCursor p k s h n).w s + n ≤ (p.wall s).steps.length) ∧
        ContinuousOn (ambCursor p k s h n).chart (closure half) ∧
        MapsTo (ambCursor p k s h n).chart (closure half) (closure half) ∧
        (∀ z : N42_1ChartRead.K, (ambCodeN p k s n h).1.1 z = (ambCursor p k s h n).chart z) ∧
        ((ambCursor p k s h n).done = false →
          (ambCursor p k s h n).past.finish = (ambCursor p k s h n).chart (pt 0)) ∧
        ((ambCursor p k s h n).done = false → (ambCursor p k s h n).w.ready →
          let a := sampleStage (k, (ambCursor p k s h n).w, (ambCursor p k s h n).h)
          a ∈ N4_6Gen.Gen ∧
          a ∈ N2_8Transfer.G8 ∧
          0 < a.life ∧
          Disjoint a.path.realTrace s.opp.ray ∧
          (a.life ≠ ⊤ →
            let T := a.life.toNNReal
            let w := (ambCursor p k s h n).w
            ¬ (a.reword w T).ready ∧
            (∀ i : Fin w.left.length,
              a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
                (fun r => -a.toDrive.realDriver r) (-w.xL i) T) ∧
            (∀ j : Fin w.right.length,
              a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
                a.toDrive.realDriver (w.xR j) T)))) ∧
      (ambCursor p k s h (ambTermBound p s)).done = true ∧
      ambArc p k s h = ambArcCode p k s h := by
  let P := (p.actual k).field k
  haveI : IsProbabilityMeasure ((p.actual k).field k) := N7_1F.isProb_word k _
  have hstep_ae : ∀ n : ℕ, ∀ᵐ h ∂P,
      (ambCodeN p k s n h).1.2.2.1 = false →
      ((ambCodeN p k s n h).1.2.1, (ambCodeN p k s n h).2) ∈ ambGoodStep k s := by
    intro n
    have hGn := ambStep_fresh hk hp hreq hsamp n
    have hS_m : MeasurableSet {h : HField | (ambCodeN p k s n h).1.2.2.1 = false} :=
      (measurable_code_done.comp (measurable_ambCodeN p s hsamp n)) (MeasurableSet.singleton false)
    have hlast : Measurable fun q : (Fin (n + 1) → CursorCode) × HField => q.1 (Fin.last n) :=
      (measurable_pi_apply _).comp measurable_fst
    have hE_m : MeasurableSet {q : (Fin (n + 1) → CursorCode) × HField |
        ((q.1 (Fin.last n)).2.1, q.2) ∈ ambGoodStep k s} :=
      ((measurable_fst.comp (measurable_snd.comp hlast)).prodMk measurable_snd)
        (measurableSet_ambGoodStep s hsamp)
    have hae := N1_1.ae_of_given hGn.1 hE_m (Filter.Eventually.of_forall fun z =>
      ae_ambGoodStep hk s hsamp (z (Fin.last n)).2.1)
    exact (ae_restrict_iff' hS_m).1 hae
  filter_upwards [ae_all_iff.2 hstep_ae] with h hall
  have hgood : ∀ n, CodeMatch (ambCodeN p k s n h) (ambCursor p k s h n) →
      (ambCursor p k s h n).done = false →
      ((ambCursor p k s h n).w, (ambCursor p k s h n).h) ∈ ambGoodStep k s := fun n hm hd => by
    have h1 := hall n (hm.1.trans hd)
    rwa [hm.2.1, hm.2.2.1] at h1
  have hinv : ∀ n : ℕ, CodeMatch (ambCodeN p k s n h) (ambCursor p k s h n) ∧
      (∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambCursor p k s h n).w.cum s.opp r) ∧
      ((ambCursor p k s h n).done = false →
        cardSitesSide (ambCursor p k s h n).w s + n ≤ (p.wall s).steps.length) := by
    intro n
    induction n with
    | zero =>
      have h0_fin : (Curve.const (pt 0)).finish = pt 0 := by
        have hconst : Curve.const (pt 0) =
            Curve.ofRaw (N1_1.rawOf (continuousOn_const (c := pt 0))) :=
          N1_1.ofFun_eq_rawOf continuousOn_const
        rw [hconst, N4_3Rep.finish_ofRaw]; rfl
      exact ⟨⟨rfl, rfl, rfl, rfl, ambientWord_ordered hp k s, continuousOn_id, mapsTo_id _,
        fun _ => rfl, fun _ => h0_fin⟩, fun r hr => (hopp r hr).le,
        fun _ => cardSitesSide_ambientWord p k s⟩
    | succ n ih =>
      obtain ⟨hm, hopp_n, hcard⟩ := ih
      have hc_step : ambCursor p k s h (n + 1) = (ambCursor p k s h n).step k s :=
        Function.iterate_succ_apply' _ n _
      have hcc_step : ambCodeN p k s (n + 1) h = stepCode k s (ambCodeN p k s n h) :=
        Function.iterate_succ_apply' _ n _
      rw [hc_step, hcc_step]
      refine ⟨codeMatch_step hm fun hd hr => ?_, ?_⟩
      · obtain ⟨g1, -, -, -, g2⟩ := hgood n hm hd hr hopp_n
        exact ⟨g1, fun hl => (g2 hl).1⟩
      · by_cases hd : (ambCursor p k s h n).done = true
        · have h1 : (ambCursor p k s h n).step k s = ambCursor p k s h n := by
            unfold Cursor.step
            rw [if_pos hd]
          rw [h1]
          exact ⟨hopp_n, fun hf => Bool.noConfusion (hd.symm.trans hf)⟩
        · have hdf := Bool.eq_false_iff.2 hd
          obtain ⟨h1, h2⟩ := ambStep_word hk hdf hm.2.2.2.2.1 hopp_n (hgood n hm hdf)
          exact ⟨h1, fun hf => (Nat.add_lt_add_right (h2 hf) n).trans_le (hcard hdf)⟩
  have hdone_T : (ambCursor p k s h (ambTermBound p s)).done = true := by
    by_contra hf
    have hle := (hinv (ambTermBound p s)).2.2 (Bool.eq_false_iff.2 hf)
    unfold ambTermBound at hle
    omega
  refine ⟨fun n => ?_, hdone_T, (hinv (ambTermBound p s)).1.2.2.2.1.symm⟩
  obtain ⟨hm, h2, h3⟩ := hinv n
  have hg := hgood n hm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hm
  exact ⟨m1, m2, m3, m4, m5, h2, h3, m6, m7, m8, m9,
    fun hd hr => ambGood_active m5 hr h2 (hg hd)⟩

end IGBlueprint.Lib.N7_4
