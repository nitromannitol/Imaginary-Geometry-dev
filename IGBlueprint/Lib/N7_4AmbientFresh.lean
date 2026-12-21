import IGBlueprint.Lib.N7_4ActiveFresh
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

theorem measurableSet_ordered_word : MeasurableSet {w : Word | w.ordered} := by
  have hm : ∀ nL nR : ℕ, MeasurableSet {p : InteractingSLE.Exist.Staged.WordData nL nR |
      (N2_3KK.wordOf p).ordered} := fun nL nR => by
    have he : {p : InteractingSLE.Exist.Staged.WordData nL nR | (N2_3KK.wordOf p).ordered} =
        Prod.fst ⁻¹' {q : (Fin nL → ℝ) × (Fin nR → ℝ) | InteractingSLE.IsOrderedForceWord q.1 q.2} := by
      ext p; simp [N2_3KK.wordOf, Word.ordered, Word.xL, Word.xR]
    rw [he]; exact measurable_fst N15_1M.measurableSet_ordered
  have he : {w : Word | w.ordered} =
      ⋃ n : ℕ × ℕ, {w | (w.left.length, w.right.length) = n} ∩
        (N2_3KK.encN n.1 n.2) ⁻¹' {p : InteractingSLE.Exist.Staged.WordData n.1 n.2 |
          (N2_3KK.wordOf p).ordered} := by
    ext w; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · intro h; refine ⟨(w.left.length, w.right.length), rfl, ?_⟩; rwa [N4_6.wordOf_encN rfl rfl]
    · rintro ⟨⟨nL, nR⟩, hlen, hord⟩
      have hL : w.left.length = nL := congrArg Prod.fst hlen
      have hR : w.right.length = nR := congrArg Prod.snd hlen
      subst hL; subst hR; rwa [N4_6.wordOf_encN rfl rfl] at hord
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (N42_1WordReads.measurable_lengths (MeasurableSet.singleton n)).inter
      ((N2_3KK.measurable_encN n.1 n.2) (hm n.1 n.2))

/-- One-step Borel freshness of `stepCode k s` on a single ordered word `w` with field `h ~ w.field k`! -/
theorem stepCode_one_fresh {k : ℝ} (hk : ordinary k) (s : Side) (hsamp : Sampler sampleStage)
    {w : Word} (hw : w.ordered) (c₀ : CursorCode) (hcw : c₀.2.1 = w) (hcd : c₀.2.2.1 = false) :
    let P := w.field k
    let S : Set HField := {h | (stepCode k s (c₀, h)).1.2.2.1 = false}
    Given (P.restrict S) (fun h => (stepCode k s (c₀, h)).1) (fun h => (stepCode k s (c₀, h)).2)
      (fun c => c.2.1.field k) ∧
    (∀ᵐ h ∂P, (stepCode k s (c₀, h)).1.2.2.1 = false → (stepCode k s (c₀, h)).1.2.1.ordered) := by
  intro P S
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k w
  have hm_step : Measurable (fun h : HField => stepCode k s (c₀, h)) :=
    (measurable_stepCode s hsamp).comp (measurable_const.prodMk measurable_id)
  have hSm : MeasurableSet S :=
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp hm_step)
      (MeasurableSet.singleton false)
  by_cases hrdy : w.ready
  · -- Active step!
    let aOf : HField → Stage := fun h => sampleStage (k, w, h)
    have haOf_m : Measurable aOf := hsamp.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hcpl_map : P.map (fun h => (aOf h, h)) = coupled k w := by
      have hsnd := N4_1.coupled_snd' hk.1 hw
      have hsamp_ae := hsamp.2 k hk w hrdy
      have h1 : (coupled k w).map (fun q : Stage × HField => (sampleStage (k, w, q.2), q.2)) = coupled k w := by
        have hm : (fun q : Stage × HField => (sampleStage (k, w, q.2), q.2)) =ᵐ[coupled k w] id := by
          filter_upwards [hsamp_ae] with q hq; exact Prod.ext hq rfl
        rw [Measure.map_congr hm, Measure.map_id]
      rw [← hsnd, Measure.map_map (haOf_m.prodMk measurable_id) measurable_snd]
      exact h1
    have hS_eq : S = {h | (aOf h).life ≠ ⊤} := by
      ext h; simp only [S, mem_setOf_eq, stepCode, hcd, hcw, hrdy, ↓reduceIte, aOf]
      by_cases hl : (sampleStage (k, w, h)).life = ⊤ <;> simp [hl]
    have hact := given_active_at_life hk.1 hrdy
    -- On `S`, `(stepCode k s (c₀, h)).1` is a measurable function `Φ_code (aOf h)`,
    -- and `(stepCode k s (c₀, h)).2 = N62_4.activeCode k (aOf h) h (aOf h).life.toNNReal`!
    let Φ_code : Stage → CursorCode := fun a =>
      let piece := Curve.ofRaw (PathMeasurable.raw a)
      let past' := N1_1J.joinC (c₀.2.2.2, N42_1RecordOperations.mapCurve c₀.1 piece)
      let t := a.life.toNNReal
      (N42_1RecordOperations.compCode (c₀.1, N42_1StageChartCode.chartCode a t),
        N42_1WordReads.rewordC a w t, false, past')
    have hΦ_m : Measurable Φ_code := by
      have hm_t : Measurable (fun a : Stage => a.life.toNNReal) :=
        ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
      have hm_ch : Measurable (fun a : Stage => N42_1RecordOperations.compCode (c₀.1, N42_1StageChartCode.chartCode a a.life.toNNReal)) :=
        N42_1RecordOperations.measurable_compCode.comp
          (measurable_const.prodMk (N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk hm_t)))
      have hm_w' : Measurable (fun a : Stage => N42_1WordReads.rewordC a w a.life.toNNReal) :=
        N42_1WordReads.measurable_rewordC.comp ((measurable_id.prodMk hm_t).prodMk measurable_const)
      have hm_p' : Measurable (fun a : Stage => N1_1J.joinC (c₀.2.2.2,
          N42_1RecordOperations.mapCurve c₀.1 (Curve.ofRaw (PathMeasurable.raw a)))) :=
        N1_1J.measurable_joinC.comp (measurable_const.prodMk
          (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk PathMeasurable.measurable_path')))
      exact hm_ch.prodMk (hm_w'.prodMk (measurable_const.prodMk hm_p'))
    have hrest_cpl : (P.restrict S).map (fun h => (aOf h, h)) =
        (coupled k w).restrict {q : Stage × HField | q.1.life ≠ ⊤} := by
      have hfin_m : MeasurableSet {q : Stage × HField | q.1.life ≠ ⊤} :=
        ((PathMeasurable.measurable_life.comp measurable_fst) (MeasurableSet.singleton ⊤)).compl
      rw [← hcpl_map, Measure.restrict_map (haOf_m.prodMk measurable_id) hfin_m, hS_eq]; rfl
    -- Transfer `hact` back along `h ↦ (aOf h, h)` using `N62_4.activeCode_eq`!
    have hord_ae : ∀ᵐ h ∂P, h ∈ S → (N42_1WordReads.rewordC (aOf h) w (aOf h).life.toNNReal).ordered ∧
        N42_1WordReads.rewordC (aOf h) w (aOf h).life.toNNReal = (aOf h).reword w (aOf h).life.toNNReal ∧
        N62_4.activeCode k (aOf h) h (aOf h).life.toNNReal = (aOf h).active k h (aOf h).life.toNNReal := by
      have hcpl : IsCoupledLaw k w (coupled k w) :=
        Classical.epsilon_spec (N2_3.existsUnique_isCoupledLaw hk.1 hw).exists
      obtain ⟨e, X, hg, F, B, hP', hXm, hC, hreg, hlaw⟩ := N2_3.isCoupledLaw_data hcpl
      have hreg_cpl : ∀ᵐ q : Stage × HField ∂coupled k w, q.1.life ≠ ⊤ →
          (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).ordered ∧
          N42_1WordReads.rewordC q.1 w q.1.life.toNNReal = q.1.reword w q.1.life.toNNReal ∧
          N62_4.activeCode k q.1 q.2 q.1.life.toNNReal = q.1.active k q.2 q.1.life.toNNReal := by
        have hcont_m : MeasurableSet {q : Stage × HField |
            (Continuous q.1.W ∧ ∀ d i, Continuous (q.1.V d i)) ∧ q.1.W 0 = 0 ∧
            (q.1.life ≠ ⊤ → (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).ordered)} := by
          have h1 : MeasurableSet {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} := by
            have hm : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i)) :=
              (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp N2_3.measurable_driveObs))).comp
                N2_3.measurable_toDrive
            rw [show {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} =
              (fun a : Stage => decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i))) ⁻¹' {true} by ext a; simp]
            exact hm (measurableSet_singleton _)
          have h2 : MeasurableSet {q : Stage × HField | q.1.W 0 = 0} :=
            measurableSet_eq_fun ((N4_1Stage.measurable_W_at 0).comp measurable_fst) measurable_const
          have h3 : MeasurableSet {a : Stage | (N42_1WordReads.rewordC a w a.life.toNNReal).ordered} := by
            let rewordB : Stage → Word := fun a => N42_1WordReads.rewordC a w a.life.toNNReal
            have hreB_m : Measurable rewordB :=
              N42_1WordReads.measurable_rewordC.comp
                ((measurable_id.prodMk (ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life)).prodMk measurable_const)
            let D := N2_3KK.encN w.left.length w.right.length ∘ rewordB
            have hDm := (N2_3KK.measurable_encN w.left.length w.right.length).comp hreB_m
            have heq : {a : Stage | (rewordB a).ordered} = D ⁻¹' {v | InteractingSLE.IsOrderedForceWord v.1.1 v.1.2} := by
              ext a; change (rewordB a).ordered ↔ _
              have hL : (rewordB a).left.length = w.left.length := List.length_ofFn
              have hR : (rewordB a).right.length = w.right.length := List.length_ofFn
              rw [← hL, ← hR, N2_3KK.encN_self]; rfl
            rw [heq]; exact hDm (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _)
          have hfin_m : MeasurableSet {q : Stage × HField | q.1.life ≠ ⊤} :=
            ((PathMeasurable.measurable_life.comp measurable_fst) (MeasurableSet.singleton ⊤)).compl
          have himp : {q : Stage × HField | q.1.life ≠ ⊤ → (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).ordered} =
              {q | q.1.life ≠ ⊤}ᶜ ∪ {q | (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).ordered} := by
            ext q; simp [imp_iff_not_or]
          rw [himp]
          exact (measurable_fst h1).inter (h2.inter (hfin_m.compl.union (measurable_fst h3)))
        have hae_good : ∀ᵐ q : Stage × HField ∂coupled k w,
            (Continuous q.1.W ∧ ∀ d i, Continuous (q.1.V d i)) ∧ q.1.W 0 = 0 ∧
            (q.1.life ≠ ⊤ → (N42_1WordReads.rewordC q.1 w q.1.life.toNNReal).ordered) := by
          rw [hlaw]
          refine (ae_map_iff (hXm.prodMk hC.2.1).aemeasurable hcont_m).2 ?_
          filter_upwards [hreg, hC.1.2.2.2.2] with ω hr hp
          refine ⟨⟨hr.1.1, fun d i => hr.1.2.1 d i⟩, hr.2.2.1, fun hfin => ?_⟩
          have hre_eq : N42_1WordReads.rewordC (X ω) w (X ω).life.toNNReal =
              (X ω).reword w (X ω).life.toNNReal := by
            unfold N42_1WordReads.rewordC Stage.reword
            simp_rw [StageLaw.reg_eq hr.1.1, StageLaw.reg_eq (hr.1.2.1 _ _)]; rfl
          rw [hre_eq]
          have hTpos : 0 < (X ω).life.toNNReal := ENNReal.toNNReal_pos hp.life_pos.ne' hfin
          exact (N4_1.terminal_force_order hr.1 hp hTpos (ENNReal.coe_toNNReal hfin).le).1
        filter_upwards [hae_good] with q ⟨hc, h0, ho⟩ hfin
        have hre_eq : N42_1WordReads.rewordC q.1 w q.1.life.toNNReal = q.1.reword w q.1.life.toNNReal := by
          unfold N42_1WordReads.rewordC Stage.reword
          simp_rw [StageLaw.reg_eq hc.1, StageLaw.reg_eq (hc.2 _ _)]; rfl
        exact ⟨ho hfin, hre_eq, N62_4.activeCode_eq hc.1 h0 q.2 q.1.life.toNNReal⟩
      have hreg_P := ae_of_ae_map (haOf_m.prodMk measurable_id).aemeasurable (hcpl_map.symm ▸ hreg_cpl)
      filter_upwards [hreg_P] with h hh hS
      exact hh (hS_eq ▸ hS)
    have hstep_on_S : ∀ h ∈ S, stepCode k s (c₀, h) =
        (Φ_code (aOf h), N62_4.activeCode k (aOf h) h (aOf h).life.toNNReal) := fun h hS => by
      have hfin : (aOf h).life ≠ ⊤ := hS_eq ▸ hS
      simp [stepCode, hcd, hcw, hrdy, hfin, Φ_code, aOf]
    obtain ⟨L, hLm, hLe⟩ := N5_3.exists_word_field_kernel k hk.1
    have hK_am : AEMeasurable (fun c : CursorCode => c.2.1.field k)
        ((P.restrict S).map (fun h => (stepCode k s (c₀, h)).1)) := by
      refine (hLm.comp (measurable_fst.comp measurable_snd)).aemeasurable.congr ?_
      have hord_c_m : MeasurableSet {c : CursorCode | c.2.1.ordered} :=
        (measurable_fst.comp measurable_snd) measurableSet_ordered_word
      have hae_o : ∀ᵐ c ∂(P.restrict S).map (fun h => (stepCode k s (c₀, h)).1), c.2.1.ordered := by
        refine (ae_map_iff (measurable_fst.comp hm_step).aemeasurable hord_c_m).2 ?_
        rw [ae_restrict_iff' hSm]
        filter_upwards [hord_ae] with h hh hS
        rw [hstep_on_S h hS]; exact (hh hS).1
      filter_upwards [hae_o] with c hc; exact hLe _ hc
    refine ⟨⟨(measurable_fst.comp hm_step).aemeasurable, (measurable_snd.comp hm_step).aemeasurable,
      hK_am, Filter.Eventually.of_forall fun c => N7_1F.isProb_word k c.2.1, fun U V hU hV => ?_⟩, ?_⟩
    · have hactC_m : Measurable (fun q : Stage × HField => N62_4.activeCode k q.1 q.2 q.1.life.toNNReal) :=
        N62_4.measurable_activeCode.comp
          ((measurable_fst.prodMk measurable_snd).prodMk (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp measurable_fst)))
      have h1 : (P.restrict S) ((fun h => (stepCode k s (c₀, h)).1) ⁻¹' U ∩
            (fun h => (stepCode k s (c₀, h)).2) ⁻¹' V) =
          ((coupled k w).restrict {q | q.1.life ≠ ⊤})
            (Prod.fst ⁻¹' (Φ_code ⁻¹' U) ∩ (fun q : Stage × HField => N62_4.activeCode k q.1 q.2 q.1.life.toNNReal) ⁻¹' V) := by
        rw [← hrest_cpl, Measure.map_apply (haOf_m.prodMk measurable_id)
          ((measurable_fst (hΦ_m hU)).inter (hactC_m hV))]
        refine measure_congr ?_
        rw [ae_restrict_iff' hSm]
        filter_upwards with h hS
        simp only [mem_inter_iff, mem_preimage, hstep_on_S h hS]
      have h2 : ((coupled k w).restrict {q | q.1.life ≠ ⊤})
            (Prod.fst ⁻¹' (Φ_code ⁻¹' U) ∩ (fun q : Stage × HField => N62_4.activeCode k q.1 q.2 q.1.life.toNNReal) ⁻¹' V) =
          ((coupled k w).restrict {q | q.1.life ≠ ⊤})
            (Prod.fst ⁻¹' (Φ_code ⁻¹' U) ∩ (fun q : Stage × HField => q.1.active k q.2 q.1.life.toNNReal) ⁻¹' V) := by
        refine measure_congr ?_
        have h3 : ∀ᵐ q ∂(coupled k w).restrict {q | q.1.life ≠ ⊤},
            N62_4.activeCode k q.1 q.2 q.1.life.toNNReal = q.1.active k q.2 q.1.life.toNNReal := by
          have hcpl : IsCoupledLaw k w (coupled k w) :=
            Classical.epsilon_spec (N2_3.existsUnique_isCoupledLaw hk.1 hw).exists
          obtain ⟨e, X, hg, F, B, -, hXm, hC, hreg, hlaw⟩ := N2_3.isCoupledLaw_data hcpl
          have h1' : MeasurableSet {q : Stage × HField | (Continuous q.1.W ∧ ∀ d i, Continuous (q.1.V d i)) ∧ q.1.W 0 = 0} := by
            have hcw' : MeasurableSet {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} := by
              have hm : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i)) :=
                (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp N2_3.measurable_driveObs))).comp
                  N2_3.measurable_toDrive
              rw [show {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} =
                (fun a : Stage => decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i))) ⁻¹' {true} by ext a; simp]
              exact hm (measurableSet_singleton _)
            exact (measurable_fst hcw').inter
              (measurableSet_eq_fun ((N4_1Stage.measurable_W_at 0).comp measurable_fst) measurable_const)
          have hae_c : ∀ᵐ q ∂coupled k w, (Continuous q.1.W ∧ ∀ d i, Continuous (q.1.V d i)) ∧ q.1.W 0 = 0 := by
            rw [hlaw]; refine (ae_map_iff (hXm.prodMk hC.2.1).aemeasurable h1').2 ?_
            filter_upwards [hreg] with ω hr; exact ⟨⟨hr.1.1, fun d i => hr.1.2.1 d i⟩, hr.2.2.1⟩
          filter_upwards [ae_restrict_of_ae hae_c] with q ⟨hc, h0⟩
          exact N62_4.activeCode_eq hc.1 h0 q.2 q.1.life.toNNReal
        filter_upwards [h3] with q hq
        change (q.1 ∈ Φ_code ⁻¹' U ∧ N62_4.activeCode k q.1 q.2 q.1.life.toNNReal ∈ V) =
          (q.1 ∈ Φ_code ⁻¹' U ∧ q.1.active k q.2 q.1.life.toNNReal ∈ V)
        rw [hq]
      rw [h1, h2, hact.2.2.2.2 (Φ_code ⁻¹' U) V (hΦ_m hU) hV]
      have hmap_c : (P.restrict S).map (fun h => (stepCode k s (c₀, h)).1) =
          (((coupled k w).restrict {q | q.1.life ≠ ⊤}).map Prod.fst).map Φ_code := by
        rw [← hrest_cpl, Measure.map_map measurable_fst (haOf_m.prodMk measurable_id),
          Measure.map_map hΦ_m haOf_m]
        refine Measure.map_congr ?_
        rw [ae_restrict_iff' hSm]
        filter_upwards with h hS; exact congrArg Prod.fst (hstep_on_S h hS)
      rw [hmap_c, setLIntegral_map_aem hU ((Measure.measurable_coe hV).comp_aemeasurable (hmap_c ▸ hK_am)) hΦ_m.aemeasurable]
      refine setLIntegral_congr_fun (hΦ_m hU) ?_
      rw [← hrest_cpl, Measure.map_map measurable_fst (haOf_m.prodMk measurable_id)]
      have hcont_m' : MeasurableSet {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} := by
        have hm : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i)) :=
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp N2_3.measurable_driveObs))).comp
            N2_3.measurable_toDrive
        rw [show {a : Stage | Continuous a.W ∧ ∀ d i, Continuous (a.V d i)} =
          (fun a : Stage => decide (Continuous a.W ∧ ∀ d i, Continuous (a.V d i))) ⁻¹' {true} by ext a; simp]
        exact hm (measurableSet_singleton _)
      have hae_a : ∀ᵐ a ∂(P.restrict S).map aOf, Continuous a.W ∧ ∀ d i, Continuous (a.V d i) := by
        refine (ae_map_iff haOf_m.aemeasurable hcont_m').2 ?_
        have hcpl : IsCoupledLaw k w (coupled k w) :=
          Classical.epsilon_spec (N2_3.existsUnique_isCoupledLaw hk.1 hw).exists
        obtain ⟨e, X, hg, F, B, -, hXm, hC, hreg, hlaw⟩ := N2_3.isCoupledLaw_data hcpl
        have hae_c : ∀ᵐ q ∂coupled k w, Continuous q.1.W ∧ ∀ d i, Continuous (q.1.V d i) := by
          rw [hlaw]; refine (ae_map_iff (hXm.prodMk hC.2.1).aemeasurable (measurable_fst hcont_m')).2 ?_
          filter_upwards [hreg] with ω hr; exact ⟨hr.1.1, fun d i => hr.1.2.1 d i⟩
        exact ae_restrict_of_ae (ae_of_ae_map (haOf_m.prodMk measurable_id).aemeasurable (hcpl_map.symm ▸ hae_c))
      filter_upwards [hae_a] with a hc _
      change (a.reword w a.life.toNNReal).field k V = (N42_1WordReads.rewordC a w a.life.toNNReal).field k V
      unfold N42_1WordReads.rewordC Stage.reword
      simp_rw [StageLaw.reg_eq hc.1, StageLaw.reg_eq (hc.2 _ _)]
    · filter_upwards [hord_ae] with h hh hS
      rw [hstep_on_S h hS]; exact (hh hS).1
  · -- Connect step (`¬ w.ready`)!
    by_cases hd : forwardDist s w = ⊤
    · -- Completes immediately (`S = ∅`)!
      have hS_emp : S = ∅ := by
        ext h; simp [S, stepCode, hcd, hcw, hrdy, hd]
      rw [hS_emp, Measure.restrict_empty]
      refine ⟨⟨aemeasurable_zero_measure _, aemeasurable_zero_measure _, aemeasurable_zero_measure _,
        Filter.Eventually.of_forall fun c => N7_1F.isProb_word k c.2.1, fun U V _ _ => by simp⟩,
        Filter.Eventually.of_forall fun h hf => by
          have : h ∈ S := hf; rw [hS_emp] at this; exact this.elim⟩
    · -- Finite deterministic advance by `x := s.sign * (forwardDist s w).toReal`!
      set x := s.sign * (forwardDist s w).toReal
      set c₁ : CursorCode := (N42_1RecordOperations.compCode (c₀.1, N42_1RecordOperations.translateCode x),
        N42_1RootCode.root k w x, false,
        N1_1J.joinC (c₀.2.2.2, N42_1RecordOperations.mapCurve c₀.1 (Curve.ofRaw (N42_1RecordOperations.rawLine x))))
      have hstep_eq : ∀ h : HField, stepCode k s (c₀, h) = (c₁, InteractingSLE.Exist.flowField x 0 h) := fun h => by
        simp [stepCode, hcd, hcw, hrdy, hd, c₁, x]
      have hS_univ : S = univ := by ext h; simp [S, hstep_eq]
      have hroot_eq : N42_1RootCode.root k w x = w.atNewRoot k x := by
        rw [N42_1RootCode.root_eq_steps hw k x]
        unfold Word.atNewRoot N7_1H.stepsOf
        rw [N42_1Connector.breaks_eq_marksF]
      have hord' : (w.atNewRoot k x).ordered := by
        unfold Word.atNewRoot; exact N5_2.word_ordered _ _ _ _
      have hlaw' : P.map (fun h => InteractingSLE.Exist.flowField x 0 h) = (w.atNewRoot k x).field k := by
        have heq : (fun h => InteractingSLE.Exist.flowField x 0 h) = pullAdd hWin (fun z => z + x) (fun _ => 0) :=
          funext fun h => (N42_1Translation.pullAdd_translate x 0 h).symm
        rw [heq]; exact N42_1Connector.atNewRoot_field hk.1 w x
      rw [hS_univ, Measure.restrict_univ]
      refine ⟨⟨(measurable_fst.comp hm_step).aemeasurable, (measurable_snd.comp hm_step).aemeasurable,
        aemeasurable_const.congr (by
          rw [show P.map (fun h => (stepCode k s (c₀, h)).1) = Measure.dirac c₁ by
            simp_rw [hstep_eq]; exact Measure.map_const P c₁ |>.trans (by simp [measure_univ])]
          simp),
        Filter.Eventually.of_forall fun c => N7_1F.isProb_word k c.2.1, fun U V hU hV => ?_⟩,
        Filter.Eventually.of_forall fun h _ => by rw [hstep_eq]; exact hroot_eq ▸ hord'⟩
      have hmap1 : P.map (fun h => (stepCode k s (c₀, h)).1) = Measure.dirac c₁ := by
        simp_rw [hstep_eq]; rw [Measure.map_const, measure_univ, one_smul]
      rw [hmap1]
      by_cases hc1U : c₁ ∈ U
      · rw [setLIntegral_dirac' hU, Set.indicator_of_mem hc1U]
        have hpre : (fun h => (stepCode k s (c₀, h)).1) ⁻¹' U ∩ (fun h => (stepCode k s (c₀, h)).2) ⁻¹' V =
            (fun h => InteractingSLE.Exist.flowField x 0 h) ⁻¹' V := by
          ext h; simp [hstep_eq, hc1U]
        rw [hpre, ← Measure.map_apply (InteractingSLE.Exist.measurable_flowField x 0) hV, hlaw']
        simp [c₁, hroot_eq]
      · rw [setLIntegral_dirac' hU, Set.indicator_of_notMem hc1U]
        have hpre : (fun h => (stepCode k s (c₀, h)).1) ⁻¹' U ∩ (fun h => (stepCode k s (c₀, h)).2) ⁻¹' V = ∅ := by
          ext h; simp [hstep_eq, hc1U]
        rw [hpre, measure_empty]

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
  intro P
  haveI : IsProbabilityMeasure P := N7_1F.isProb_word k (p.actual k)
  obtain ⟨L, hLm, hLe⟩ := N5_3.exists_word_field_kernel k hk.1
  induction n with
  | zero =>
    have hS0 : {h : HField | (ambCodeN p k s 0 h).1.2.2.1 = false} = univ := by
      ext h; simp [ambCodeN]
    rw [hS0, Measure.restrict_univ]
    have hm_hist : Measurable (ambHistCode p k s 0) := measurable_ambHistCode p s hsamp 0
    have hm_fld : Measurable (fun h : HField => (ambCodeN p k s 0 h).2) :=
      measurable_snd.comp (measurable_ambCodeN p s hsamp 0)
    set z₀ : Fin 1 → CursorCode := fun _ => (idCode, ambientWord p k s, false, .const (pt 0))
    have hhist_eq : ambHistCode p k s 0 = fun _ => z₀ := by
      funext h i; fin_cases i; rfl
    have hmap_hist : P.map (ambHistCode p k s 0) = Measure.dirac z₀ := by
      rw [hhist_eq, Measure.map_const, measure_univ, one_smul]
    refine ⟨⟨hm_hist.aemeasurable, hm_fld.aemeasurable,
      (hLm.comp ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last 0)))).aemeasurable.congr
        (by rw [hmap_hist]; simp [z₀, hLe _ (ambientWord_ordered hp k s)]),
      Filter.Eventually.of_forall fun z => N7_1F.isProb_word k _, fun U V hU hV => ?_⟩,
      Filter.Eventually.of_forall fun _ _ => ambientWord_ordered hp k s⟩
    rw [hmap_hist]
    by_cases hz : z₀ ∈ U
    · rw [setLIntegral_dirac' hU, Set.indicator_of_mem hz]
      have hpre : ambHistCode p k s 0 ⁻¹' U ∩ (fun h => (ambCodeN p k s 0 h).2) ⁻¹' V =
          (fun h : HField => shift h (-s.sign * (2 * lp k))) ⁻¹' V := by
        ext h; simp [hhist_eq, hz, ambCodeN]
      rw [hpre, ← Measure.map_apply (N25_2.measurable_add_fld _) hV, ambient_shifted_field_law hk.1 hp hs]
      rfl
    · rw [setLIntegral_dirac' hU, Set.indicator_of_notMem hz]
      have hpre : ambHistCode p k s 0 ⁻¹' U ∩ (fun h => (ambCodeN p k s 0 h).2) ⁻¹' V = ∅ := by
        ext h; simp [hhist_eq, hz]
      rw [hpre, measure_empty]
  | succ n ih =>
    obtain ⟨hGn, hordn⟩ := ih
    set S_n : Set HField := {h | (ambCodeN p k s n h).1.2.2.1 = false}
    set S_n1 : Set HField := {h | (ambCodeN p k s (n + 1) h).1.2.2.1 = false}
    have hSn_m : MeasurableSet S_n :=
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
        (measurable_ambCodeN p s hsamp n)) (MeasurableSet.singleton false)
    have hSn1_m : MeasurableSet S_n1 :=
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
        (measurable_ambCodeN p s hsamp (n + 1))) (MeasurableSet.singleton false)
    have hS_sub : S_n1 ⊆ S_n := by
      intro h hh
      by_contra hne
      have htrue : (ambCodeN p k s n h).1.2.2.1 = true := by
        cases hc : (ambCodeN p k s n h).1.2.2.1 <;> simp_all [S_n]
      have hstep_eq : ambCodeN p k s (n + 1) h = ambCodeN p k s n h := by
        show stepCode k s (ambCodeN p k s n h) = ambCodeN p k s n h
        unfold stepCode; simp [htrue]
      have : (ambCodeN p k s (n + 1) h).1.2.2.1 = true := by rw [hstep_eq]; exact htrue
      exact absurd (this.symm.trans hh) (by decide)
    -- Disintegrate `(P.restrict S_n)` via `hGn` into `(P.restrict S_n).map (ambHistCode n) ⊗ₘ κ_n`!
    have hm_hist_n : Measurable (ambHistCode p k s n) := measurable_ambHistCode p s hsamp n
    have hm_hist_n1 : Measurable (ambHistCode p k s (n + 1)) := measurable_ambHistCode p s hsamp (n + 1)
    have hm_fld_n : Measurable (fun h : HField => (ambCodeN p k s n h).2) :=
      measurable_snd.comp (measurable_ambCodeN p s hsamp n)
    have hm_fld_n1 : Measurable (fun h : HField => (ambCodeN p k s (n + 1) h).2) :=
      measurable_snd.comp (measurable_ambCodeN p s hsamp (n + 1))
    -- Build the Borel Markov kernel `K_n z := L ((z (Fin.last n)).2.1)` (safe fallback `Measure.dirac 0`)!
    let K_n : Kernel (Fin (n + 1) → CursorCode) HField :=
      { toFun := fun z => if IsProbabilityMeasure (L (z (Fin.last n)).2.1) then L (z (Fin.last n)).2.1 else Measure.dirac 0
        measurable' := by
          have hmL : Measurable (fun z : Fin (n + 1) → CursorCode => L (z (Fin.last n)).2.1) :=
            hLm.comp ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last n)))
          have hmPr : MeasurableSet {z : Fin (n + 1) → CursorCode | IsProbabilityMeasure (L (z (Fin.last n)).2.1)} := by
            have he : {z : Fin (n + 1) → CursorCode | IsProbabilityMeasure (L (z (Fin.last n)).2.1)} =
                {z | L (z (Fin.last n)).2.1 univ = 1} := by
              ext z; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
            rw [he]; exact measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hmL) measurable_const
          exact Measurable.ite hmPr hmL measurable_const }
    haveI : IsMarkovKernel K_n := ⟨fun z => by
      change IsProbabilityMeasure (if IsProbabilityMeasure (L (z (Fin.last n)).2.1) then _ else _)
      split_ifs with h <;> [exact h; infer_instance]⟩
    have hord_map : ∀ᵐ z ∂(P.restrict S_n).map (ambHistCode p k s n),
        (z (Fin.last n)).2.1.ordered ∧ (z (Fin.last n)).2.2.1 = false := by
      have hord_z_m : MeasurableSet {z : Fin (n + 1) → CursorCode | (z (Fin.last n)).2.1.ordered ∧ (z (Fin.last n)).2.2.1 = false} := by
        have h1 : MeasurableSet {z : Fin (n + 1) → CursorCode | (z (Fin.last n)).2.1.ordered} :=
          ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last n))) measurableSet_ordered_word
        have h2 : MeasurableSet {z : Fin (n + 1) → CursorCode | (z (Fin.last n)).2.2.1 = false} :=
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply (Fin.last n)))
            (MeasurableSet.singleton false)
        exact h1.inter h2
      refine (ae_map_iff hm_hist_n.aemeasurable hord_z_m).2 ?_
      rw [ae_restrict_iff' hSn_m]
      filter_upwards [hordn] with h hh hSn
      exact ⟨hh hSn, hSn⟩
    have hpair_eq : (P.restrict S_n).map (fun h => (ambHistCode p k s n h, (ambCodeN p k s n h).2)) =
        ((P.restrict S_n).map (ambHistCode p k s n)) ⊗ₘ K_n := by
      have hKn_ae : ∀ᵐ z ∂(P.restrict S_n).map (ambHistCode p k s n), K_n z = (z (Fin.last n)).2.1.field k := by
        filter_upwards [hord_map] with z ⟨ho, -⟩
        change (if IsProbabilityMeasure (L (z (Fin.last n)).2.1) then L (z (Fin.last n)).2.1 else _) = _
        rw [hLe _ ho, if_pos (N7_1F.isProb_word k _)]
      have hG_Kn := N20_0.given_kernel_congr hGn (hKn_ae.symm)
      refine Measure.ext_prod fun A B hA hB => ?_
      rw [Measure.map_apply (hm_hist_n.prodMk hm_fld_n) (hA.prod hB), Measure.compProd_apply_prod hA hB]
      simpa [Set.prod_eq] using hG_Kn.2.2.2.2 A B hA hB
    -- Extend `z : Fin (n + 1) → CursorCode` with a new step `c : CursorCode`!
    let snocH : (Fin (n + 1) → CursorCode) × CursorCode → (Fin (n + 2) → CursorCode) :=
      fun p i => Fin.lastCases p.2 p.1 i
    have hsnoc_m : Measurable snocH :=
      measurable_pi_iff.2 fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [snocH] using measurable_snd
        · simpa [snocH] using (measurable_pi_apply j).comp measurable_fst
    have hhist_succ : ∀ h : HField, ambHistCode p k s (n + 1) h =
        snocH (ambHistCode p k s n h, (stepCode k s (ambHistCode p k s n h (Fin.last n), (ambCodeN p k s n h).2)).1) := by
      intro h; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [snocH, ambHistCode, ambCodeN, Function.iterate_succ_apply']
      · simp [snocH, ambHistCode]
    -- Apply `stepCode_one_fresh` fiberwise over `z`!
    have hord_n1 : ∀ᵐ h ∂P, h ∈ S_n1 → (ambCodeN p k s (n + 1) h).1.2.1.ordered := by
      have hord_pair : ∀ᵐ q : (Fin (n + 1) → CursorCode) × HField
          ∂((P.restrict S_n).map (ambHistCode p k s n)) ⊗ₘ K_n,
          (stepCode k s (q.1 (Fin.last n), q.2)).1.2.2.1 = false →
            (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.ordered := by
        have hstep_q : Measurable (fun q : (Fin (n + 1) → CursorCode) × HField =>
            stepCode k s (q.1 (Fin.last n), q.2)) :=
          (measurable_stepCode s hsamp).comp ((measurable_pi_apply (Fin.last n) |>.comp measurable_fst).prodMk measurable_snd)
        have hset_m : MeasurableSet {q : (Fin (n + 1) → CursorCode) × HField |
            (stepCode k s (q.1 (Fin.last n), q.2)).1.2.2.1 = false →
              (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.ordered} := by
          have h1 : MeasurableSet {q : (Fin (n + 1) → CursorCode) × HField |
              (stepCode k s (q.1 (Fin.last n), q.2)).1.2.2.1 = false} :=
            ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp hstep_q)
              (MeasurableSet.singleton false)
          have h2 : MeasurableSet {q : (Fin (n + 1) → CursorCode) × HField |
              (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.ordered} :=
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).comp hstep_q) measurableSet_ordered_word
          have himp : {q : (Fin (n + 1) → CursorCode) × HField |
              (stepCode k s (q.1 (Fin.last n), q.2)).1.2.2.1 = false →
                (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.ordered} =
              {q | (stepCode k s (q.1 (Fin.last n), q.2)).1.2.2.1 = false}ᶜ ∪
              {q | (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.ordered} := by ext q; simp [imp_iff_not_or]
          rw [himp]; exact h1.compl.union h2
        rw [Measure.ae_compProd_iff hset_m]
        filter_upwards [hord_map] with z ⟨ho, hdone⟩
        have hKn_eq : K_n z = (z (Fin.last n)).2.1.field k := by
          change (if IsProbabilityMeasure (L (z (Fin.last n)).2.1) then L (z (Fin.last n)).2.1 else _) = _
          rw [hLe _ ho, if_pos (N7_1F.isProb_word k _)]
        rw [hKn_eq]
        exact (stepCode_one_fresh hk s hsamp ho (z (Fin.last n)) rfl hdone).2
      rw [← hpair_eq] at hord_pair
      have h1 := ae_of_ae_map (hm_hist_n.prodMk hm_fld_n).aemeasurable hord_pair
      rw [ae_restrict_iff' hSn_m] at h1
      filter_upwards [h1] with h hh hSn1
      exact hh (hS_sub hSn1) hSn1
    have hK_am : AEMeasurable (fun z : Fin (n + 2) → CursorCode => (z (Fin.last (n + 1))).2.1.field k)
        ((P.restrict S_n1).map (ambHistCode p k s (n + 1))) := by
      refine (hLm.comp ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last (n + 1))))).aemeasurable.congr ?_
      have hord_z1_m : MeasurableSet {z : Fin (n + 2) → CursorCode | (z (Fin.last (n + 1))).2.1.ordered} :=
        ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last (n + 1)))) measurableSet_ordered_word
      have hae_o1 : ∀ᵐ z ∂(P.restrict S_n1).map (ambHistCode p k s (n + 1)), (z (Fin.last (n + 1))).2.1.ordered := by
        refine (ae_map_iff hm_hist_n1.aemeasurable hord_z1_m).2 ?_
        rw [ae_restrict_iff' hSn1_m]; exact hord_n1
      filter_upwards [hae_o1] with z hz; exact hLe _ hz
    refine ⟨⟨hm_hist_n1.aemeasurable, hm_fld_n1.aemeasurable, hK_am,
      Filter.Eventually.of_forall fun z => N7_1F.isProb_word k _, fun U V hU hV => ?_⟩, hord_n1⟩
    -- Integrate over `((P.restrict S_n).map (ambHistCode n)) ⊗ₘ K_n` using `stepCode_one_fresh`!
    let A_set : Set ((Fin (n + 1) → CursorCode) × HField) :=
      {q | (stepCode k s (q.1 (Fin.last n), q.2)).1.2.2.1 = false ∧
        snocH (q.1, (stepCode k s (q.1 (Fin.last n), q.2)).1) ∈ U ∧
        (stepCode k s (q.1 (Fin.last n), q.2)).2 ∈ V}
    have hstep_q : Measurable (fun q : (Fin (n + 1) → CursorCode) × HField =>
        stepCode k s (q.1 (Fin.last n), q.2)) :=
      (measurable_stepCode s hsamp).comp ((measurable_pi_apply (Fin.last n) |>.comp measurable_fst).prodMk measurable_snd)
    have hA_m : MeasurableSet A_set :=
      (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp hstep_q)
        (MeasurableSet.singleton false)).inter
        (((hsnoc_m.comp (measurable_fst.prodMk (measurable_fst.comp hstep_q))) hU).inter
          ((measurable_snd.comp hstep_q) hV))
    have hLHS : (P.restrict S_n1) (ambHistCode p k s (n + 1) ⁻¹' U ∩ (fun h => (ambCodeN p k s (n + 1) h).2) ⁻¹' V) =
        (((P.restrict S_n).map (ambHistCode p k s n)) ⊗ₘ K_n) A_set := by
      rw [← hpair_eq, Measure.map_apply (hm_hist_n.prodMk hm_fld_n) hA_m,
        Measure.restrict_apply ((hm_hist_n1 hU).inter (hm_fld_n1 hV)),
        Measure.restrict_apply ((hm_hist_n.prodMk hm_fld_n) hA_m)]
      congr 1; ext h
      simp only [A_set, mem_inter_iff, mem_preimage, mem_setOf_eq, S_n1, S_n,
        hhist_succ h, ambCodeN, Function.iterate_succ_apply']
      constructor
      · rintro ⟨⟨hU', hV'⟩, hfn1⟩
        exact ⟨⟨hfn1, hU', hV'⟩, hS_sub hfn1⟩
      · rintro ⟨⟨hfn1, hU', hV'⟩, -⟩
        exact ⟨⟨hU', hV'⟩, hfn1⟩
    rw [hLHS, Measure.compProd_apply hA_m]
    -- Similarly express RHS as an integral over `z ∂(P.restrict S_n).map (ambHistCode n)`!
    let fRHS : (Fin (n + 2) → CursorCode) → ℝ≥0∞ := fun z => L (z (Fin.last (n + 1))).2.1 V
    have hfRHS_m : Measurable fRHS :=
      (Measure.measurable_coe hV).comp
        (hLm.comp ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last (n + 1)))))
    have hRHS_eq : ∫⁻ z in U, (z (Fin.last (n + 1))).2.1.field k V ∂(P.restrict S_n1).map (ambHistCode p k s (n + 1)) =
        ∫⁻ z in U, fRHS z ∂(P.restrict S_n1).map (ambHistCode p k s (n + 1)) := by
      refine setLIntegral_congr_fun hU ?_
      have hord_z1 : ∀ᵐ z ∂(P.restrict S_n1).map (ambHistCode p k s (n + 1)), (z (Fin.last (n + 1))).2.1.ordered := by
        have hord_m : MeasurableSet {z : Fin (n + 2) → CursorCode | (z (Fin.last (n + 1))).2.1.ordered} :=
          ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last (n + 1)))) measurableSet_ordered_word
        refine (ae_map_iff hm_hist_n1.aemeasurable hord_m).2 ?_
        rw [ae_restrict_iff' hSn1_m]; exact hord_n1
      filter_upwards [hord_z1] with z hz _; exact (hLe _ hz).symm
    rw [hRHS_eq, setLIntegral_map hU hfRHS_m hm_hist_n1, ← lintegral_indicator (hm_hist_n1 hU),
      lintegral_restrict_eq_lintegral_indicator hSn1_m]
    let g_q : (Fin (n + 1) → CursorCode) × HField → ℝ≥0∞ := fun q =>
      if (stepCode k s (q.1 (Fin.last n), q.2)).1.2.2.1 = false ∧
          snocH (q.1, (stepCode k s (q.1 (Fin.last n), q.2)).1) ∈ U then
        fRHS (snocH (q.1, (stepCode k s (q.1 (Fin.last n), q.2)).1)) else 0
    have hgq_m : Measurable g_q :=
      Measurable.ite
        ((((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp hstep_q)
          (MeasurableSet.singleton false)).inter
          ((hsnoc_m.comp (measurable_fst.prodMk (measurable_fst.comp hstep_q))) hU))
        (hfRHS_m.comp (hsnoc_m.comp (measurable_fst.prodMk (measurable_fst.comp hstep_q))))
        measurable_const
    have hRHS_comp : ∫⁻ h, S_n1.indicator ((ambHistCode p k s (n + 1) ⁻¹' U).indicator (fun h => fRHS (ambHistCode p k s (n + 1) h))) h ∂P =
        ∫⁻ q, g_q q ∂(((P.restrict S_n).map (ambHistCode p k s n)) ⊗ₘ K_n) := by
      rw [← hpair_eq, lintegral_map hgq_m (hm_hist_n.prodMk hm_fld_n),
        lintegral_restrict_eq_lintegral_indicator hSn_m]
      congr 1; funext h
      by_cases h1 : h ∈ S_n1
      · have h0 : h ∈ S_n := hS_sub h1
        simp only [Set.indicator, h1, h0, ↓reduceIte, mem_preimage, g_q, hhist_succ h]
        have hfalse : (stepCode k s (ambHistCode p k s n h (Fin.last n), (ambCodeN p k s n h).2)).1.2.2.1 = false := h1
        by_cases hU' : snocH (ambHistCode p k s n h, (stepCode k s (ambHistCode p k s n h (Fin.last n), (ambCodeN p k s n h).2)).1) ∈ U <;>
          simp [hfalse, hU']
      · by_cases h0 : h ∈ S_n
        · simp only [Set.indicator, h1, h0, ↓reduceIte, g_q]
          have hfalse : ¬ (stepCode k s (ambHistCode p k s n h (Fin.last n), (ambCodeN p k s n h).2)).1.2.2.1 = false := h1
          simp [hfalse]
        · simp [Set.indicator, h1, h0]
    rw [hRHS_comp, Measure.lintegral_compProd hgq_m]
    refine lintegral_congr_ae ?_
    filter_upwards [hord_map] with z ⟨ho, hdone⟩
    have hKn_eq : K_n z = (z (Fin.last n)).2.1.field k := by
      change (if IsProbabilityMeasure (L (z (Fin.last n)).2.1) then L (z (Fin.last n)).2.1 else _) = _
      rw [hLe _ ho, if_pos (N7_1F.isProb_word k _)]
    rw [hKn_eq]
    obtain ⟨h1G, h1ord⟩ := stepCode_one_fresh hk s hsamp ho (z (Fin.last n)) rfl hdone
    set U_z : Set CursorCode := {c | snocH (z, c) ∈ U}
    have hUz_m : MeasurableSet U_z := (hsnoc_m.comp (measurable_const.prodMk measurable_id)) hU
    set S_z : Set HField := {h | (stepCode k s (z (Fin.last n), h)).1.2.2.1 = false}
    have hm_stz : Measurable (fun h : HField => stepCode k s (z (Fin.last n), h)) :=
      (measurable_stepCode s hsamp).comp (measurable_const.prodMk measurable_id)
    have hSz_m : MeasurableSet S_z :=
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp hm_stz)
        (MeasurableSet.singleton false)
    have hLHS_z : ((z (Fin.last n)).2.1.field k) (Prod.mk z ⁻¹' A_set) =
        (((z (Fin.last n)).2.1.field k).restrict S_z)
          ((fun h => (stepCode k s (z (Fin.last n), h)).1) ⁻¹' U_z ∩
            (fun h => (stepCode k s (z (Fin.last n), h)).2) ⁻¹' V) := by
      rw [Measure.restrict_apply (((measurable_fst.comp hm_stz) hUz_m).inter ((measurable_snd.comp hm_stz) hV))]
      congr 1; ext h; simp [A_set, S_z, U_z]; tauto
    rw [hLHS_z, h1G.2.2.2.2 U_z V hUz_m hV]
    have hRHS_z : ∫⁻ h, g_q (z, h) ∂(z (Fin.last n)).2.1.field k =
        ∫⁻ c in U_z, L c.2.1 V ∂(((z (Fin.last n)).2.1.field k).restrict S_z).map
          (fun h => (stepCode k s (z (Fin.last n), h)).1) := by
      rw [setLIntegral_map hUz_m ((Measure.measurable_coe hV).comp (hLm.comp (measurable_fst.comp measurable_snd)))
        (measurable_fst.comp hm_stz), ← lintegral_indicator ((measurable_fst.comp hm_stz) hUz_m),
        lintegral_restrict_eq_lintegral_indicator hSz_m]
      congr 1; funext h
      by_cases h1 : h ∈ S_z <;> by_cases h2 : (stepCode k s (z (Fin.last n), h)).1 ∈ U_z <;>
        simp [g_q, fRHS, snocH, S_z, U_z, Set.indicator, h1, h2]
    rw [hRHS_z]
    refine setLIntegral_congr_fun hUz_m ?_
    have hord_cz : ∀ᵐ c ∂(((z (Fin.last n)).2.1.field k).restrict S_z).map
        (fun h => (stepCode k s (z (Fin.last n), h)).1), c.2.1.ordered := by
      have hord_cm : MeasurableSet {c : CursorCode | c.2.1.ordered} :=
        (measurable_fst.comp measurable_snd) measurableSet_ordered_word
      refine (ae_map_iff (measurable_fst.comp hm_stz).aemeasurable hord_cm).2 ?_
      rw [ae_restrict_iff' hSz_m]; exact h1ord
    filter_upwards [hord_cz] with c hc _; exact (hLe _ hc).symm

/-! ### 2. Opposite-side repulsion and strict decrease of distinct nonzero `s`-sites -/

/-- Number of distinct nonzero sites strictly on side `s` of a word `w`. -/
def cardSitesSide (w : Word) (s : Side) : ℕ :=
  (((w.atSide s).map Prod.fst).toFinset.filter (· ≠ 0)).card

theorem cardSitesSide_ambientWord (p : Profile) (k : ℝ) (s : Side) :
    cardSitesSide (ambientWord p k s) s ≤ (p.wall s).steps.length := by
  unfold cardSitesSide
  have hcons : (ambientWord p k s).atSide s = (0, ambientZeroMark p k s) ::
      (p.wall s).marks.map (fun q => (s.sign * q.1, q.2)) := by
    cases s <;> simp [ambientWord, ambientMarks, ambientZeroMark, Word.atSide, Side.select]
  rw [hcons, List.map_cons, List.toFinset_cons]
  have hsub : ((insert (0 : ℝ) (((p.wall s).marks.map (fun q => (s.sign * q.1, q.2))).map Prod.fst).toFinset).filter
      (· ≠ 0)) ⊆ (((p.wall s).marks.map (fun q => (s.sign * q.1, q.2))).map Prod.fst).toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_insert] at hx
    rcases hx.1 with rfl | hm
    · exact (hx.2 rfl).elim
    · exact hm
  calc (((insert (0 : ℝ) _).filter (· ≠ 0)).card)
      ≤ (((p.wall s).marks.map (fun q => (s.sign * q.1, q.2))).map Prod.fst).toFinset.card :=
        Finset.card_le_card hsub
    _ ≤ (((p.wall s).marks.map (fun q => (s.sign * q.1, q.2))).map Prod.fst).length :=
        List.toFinset_card_le _
    _ = (p.wall s).steps.length := by
        simp [Wall.marks, Wall.change]

theorem measurableSet_disjoint_realTrace_ray (s : Side) :
    MeasurableSet {c : Curve | Disjoint c.realTrace s.ray} := by
  have heq : {c : Curve | Disjoint c.realTrace s.ray} =
      ⋂ n : ℕ, {c : Curve | Disjoint c.trace (realPt '' ((fun r : ℝ => s.sign * r) ''
        Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)))} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter, Set.disjoint_left]
    constructor
    · intro hd n _ htr ⟨_, ⟨r, hr, rfl⟩, rfl⟩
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
          simp [hj, hj0]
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
        exact and_congr_right fun _ => ⟨fun h i => by simpa using h (Fin.cast List.length_ofFn.symm i),
          fun h i => by simpa using h (Fin.cast List.length_ofFn i)⟩
      | right =>
        simp only [mem_iInter, mem_setOf_eq, N2_3KK.wordOf, Word.atSide, Side.select]
        exact and_congr_right fun _ => ⟨fun h i => by simpa using h (Fin.cast List.length_ofFn.symm i),
          fun h i => by simpa using h (Fin.cast List.length_ofFn i)⟩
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
  suffices hf : Measurable f from hf.comp (measurable_const.prodMk measurable_id)
  apply N42_1WordReads.measurable_of_fixed_counts
  intro nL nR
  -- On fixed counts, `cardSitesSide (wordOf p.2) s` equals the number of indices `i` that are nonzero
  -- AND are the FIRST occurrence of their coordinate value! That's a finite sum of measurable `0/1` indicators!
  have hfirst_card : ∀ (n : ℕ) (x : Fin n → ℝ),
      (((List.ofFn x).toFinset).filter (· ≠ 0)).card =
      ∑ i : Fin n, if (x i ≠ 0 ∧ ∀ j : Fin n, j < i → x j ≠ x i) then (1 : ℕ) else 0 := by
    intro n x
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun y _ => (Finset.univ.filter fun i : Fin n => x i = y).min' ?_) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_ofFn] at hy
      obtain ⟨i, hi⟩ := hy.1
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem := Finset.min'_mem (Finset.univ.filter fun i : Fin n => x i = y) (by
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_ofFn] at hy
        obtain ⟨i, hi⟩ := hy.1; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
      have heq : x ((Finset.univ.filter fun i : Fin n => x i = y).min' _) = y := (Finset.mem_filter.1 hmem).2
      refine ⟨by rw [heq]; exact (Finset.mem_filter.1 hy).2, fun j hj hxj => ?_⟩
      have hle := Finset.min'_le (Finset.univ.filter fun i : Fin n => x i = y) j
        (Finset.mem_filter.2 ⟨Finset.mem_univ j, hxj.trans heq⟩)
      exact (not_le_of_gt hj) hle
    · intro y₁ hy₁ y₂ hy₂ hmin
      have h1 : x ((Finset.univ.filter fun i : Fin n => x i = y₁).min' _) = y₁ :=
        (Finset.mem_filter.1 (Finset.min'_mem _ _)).2
      have h2 : x ((Finset.univ.filter fun i : Fin n => x i = y₂).min' _) = y₂ :=
        (Finset.mem_filter.1 (Finset.min'_mem _ _)).2
      rw [← h1, hmin, h2]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨x i, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_ofFn.2 ⟨i, rfl⟩), hi.1⟩, ?_⟩
      refine le_antisymm ?_ (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩))
      by_contra hgt; push_neg at hgt
      have hm := (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun j : Fin n => x j = x i)
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩)).2
      exact hi.2 _ hgt hm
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
    exact ((hcoord i) (MeasurableSet.singleton 0)).compl.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (hcoord j) (hcoord i)).compl)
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
    exact ((hcoord i) (MeasurableSet.singleton 0)).compl.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (hcoord j) (hcoord i)).compl)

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
  have hTpos : 0 < T := ENNReal.toNNReal_pos hp.life_pos.ne' hfin
  have hord := (N4_1.terminal_force_order hf hp hTpos hTl.le).1
  have hW := hf.1
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  obtain ⟨hL, hR⟩ := N4_1.stopped_force_read hp hW (fun i => hf.2.1 _ _) (fun j => hf.2.1 _ _)
    hTpos hTl.le hW (fun _ _ => rfl)
  -- Step 1: Show `∀ r ≥ 0, avoid k ≤ (a.reword w T).cum s.opp r`!
  -- First prove it for every unmarked `x ∈ s.opp.ray` (then extend to all `r ≥ 0` by right-continuity!).
  have hcum_unmarked : ∀ x ∈ s.opp.ray, x ∉ (a.reword w T).marks → avoid k ≤ (a.reword w T).cum s.opp |x| := by
    intro x hx hxm
    by_cases hbank : QuantumZipper.extendFrom QuantumZipper.H (a.unzip T) (x : ℂ) ∈ a.track T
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
          have hmono := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
            (neg_nonneg.2 (hw.1.2.1 (Fin.cast N15_1M.length_left_rw j)))
          have hne : (a.reword w T).xL j ≠ x := fun heq => hxm (Or.inr (Or.inl ⟨j, heq⟩))
          rw [N15_1M.xL_rw, hposj] at hne
          linarith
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
          linarith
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
    let S_m : Set ℝ := (a.reword w T).marks
    have hfin_m : S_m.Finite := N4_1.marks_finite _
    -- Pick `r' > r` strictly below all marks `> r` so `cum s.opp r' = cum s.opp r` and `s.opp.sign * r' ∉ marks`!
    let S_gt : Finset ℝ := (hfin_m.toFinset.image abs).filter (r < ·)
    obtain ⟨r', hrr', hr'_lt⟩ : ∃ r' : ℝ, r < r' ∧ ∀ m ∈ S_m, r < |m| → r' < |m| := by
      by_cases hne : S_gt.Nonempty
      · set b := S_gt.min' hne
        have hb : r < b := (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2
        refine ⟨(r + b) / 2, by linarith, fun m hm hrm => ?_⟩
        have hle : b ≤ |m| := Finset.min'_le S_gt |m| (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨r + 1, by linarith, fun m hm hrm => ?_⟩
        have : |m| ∈ S_gt := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩
        rw [hne] at this; exact (Finset.notMem_empty _ this).elim
    have hr'_pos : 0 < r' := lt_of_le_of_lt hr hrr'
    have hx_ray : s.opp.sign * r' ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * r'); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr'_pos
    have hx_nm : s.opp.sign * r' ∉ (a.reword w T).marks := fun hm => by
      have habs : |s.opp.sign * r'| = r' := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'_pos]
      exact (lt_irrefl r') (habs ▸ hr'_lt _ hm (habs ▸ hrr'))
    have hcum_eq : (a.reword w T).cum s.opp r' = (a.reword w T).cum s.opp r := by
      unfold Word.cum
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem_m : (((a.reword w T).atSide s.opp).get i).1 ∈ S_m := by
        cases hs : s.opp <;> [exact Or.inr (Or.inl ⟨i, by simp [Word.atSide, Side.select, Word.xL, hs]⟩);
          exact Or.inr (Or.inr ⟨i, by simp [Word.atSide, Side.select, Word.xR, hs]⟩)]
      have hiff : |(((a.reword w T).atSide s.opp).get i).1| ≤ r' ↔
          |(((a.reword w T).atSide s.opp).get i).1| ≤ r := by
        constructor
        · intro hle
          by_contra hgt; push_neg at hgt
          exact (not_lt.2 hle) (hr'_lt _ hmem_m hgt)
        · intro hle; exact hle.trans hrr'.le
      simp only [hiff]
    have h1 := hcum_unmarked _ hx_ray hx_nm
    rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'_pos, hcum_eq] at h1
    exact h1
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
  -- Index equivalence `e : Fin ((a.reword w T).atSide s).length ≃ Fin (w.atSide s).length`:
  have hlen : ((a.reword w T).atSide s).length = (w.atSide s).length := by
    cases s <;> simp [Word.atSide, Side.select, Stage.reword]
  let e : Fin ((a.reword w T).atSide s).length ≃ Fin (w.atSide s).length := finCongr hlen
  have hρ_eq : ∀ i, (((a.reword w T).atSide s).get i).2 = ((w.atSide s).get (e i)).2 := fun i => by
    cases s <;> simp [Word.atSide, Side.select, Stage.reword, e]
  -- Monotonicity: if `(w.atSide s).get (e i)` has `x_i = 0` and ANY `j` on side `s` has `(a.reword w T).x_j = 0`,
  -- then `(a.reword w T).x_i = 0` too!
  have hmono_zero : ∀ i j : Fin ((a.reword w T).atSide s).length,
      ((w.atSide s).get (e i)).1 = 0 → (((a.reword w T).atSide s).get j).1 = 0 →
      (((a.reword w T).atSide s).get i).1 = 0 := by
    intro i j hi0 hj0
    cases hs : s with
    | left =>
      have hi' : w.xL (Fin.cast N15_1M.length_left_rw (i.cast (by simp [Word.atSide, Side.select, hs]))) = 0 := by
        simpa [Word.atSide, Side.select, Word.xL, e, hs] using hi0
      have hpi := hL (Fin.cast N15_1M.length_left_rw (i.cast (by simp [Word.atSide, Side.select, hs]))) ⟨bot_le, le_rfl⟩
      have hpj := hL (Fin.cast N15_1M.length_left_rw (j.cast (by simp [Word.atSide, Side.select, hs]))) ⟨bot_le, le_rfl⟩
      have hm := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
        (neg_nonneg.2 (hw.1.2.1 (Fin.cast N15_1M.length_left_rw (j.cast (by simp [Word.atSide, Side.select, hs])))))
      have hi_le0 : (((a.reword w T).atSide .left).get i).1 ≤ 0 := by
        simpa [Word.atSide, Side.select, Word.xL] using hord.2.1 (i.cast (by simp [Word.atSide, Side.select, hs]))
      have hi_eq : (((a.reword w T).atSide .left).get i).1 = a.toDrive.left w _ T - a.W T := by
        simpa [Word.atSide, Side.select, Word.xL, hs] using N15_1M.xL_rw (a := a) (w := w) (t := T)
          (i.cast (by simp [Word.atSide, Side.select, hs]))
      have hj_eq : (((a.reword w T).atSide .left).get j).1 = a.toDrive.left w _ T - a.W T := by
        simpa [Word.atSide, Side.select, Word.xL, hs] using N15_1M.xL_rw (a := a) (w := w) (t := T)
          (j.cast (by simp [Word.atSide, Side.select, hs]))
      rw [hi'] at hpi; simp only [neg_zero] at hpi
      linarith
    | right =>
      have hi' : w.xR (Fin.cast N15_1M.length_right_rw (i.cast (by simp [Word.atSide, Side.select, hs]))) = 0 := by
        simpa [Word.atSide, Side.select, Word.xR, e, hs] using hi0
      have hpi := hR (Fin.cast N15_1M.length_right_rw (i.cast (by simp [Word.atSide, Side.select, hs]))) ⟨bot_le, le_rfl⟩
      have hpj := hR (Fin.cast N15_1M.length_right_rw (j.cast (by simp [Word.atSide, Side.select, hs]))) ⟨bot_le, le_rfl⟩
      have hm := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg
        (hw.1.2.2.2 (Fin.cast N15_1M.length_right_rw (j.cast (by simp [Word.atSide, Side.select, hs]))))
      have hi_ge0 : 0 ≤ (((a.reword w T).atSide .right).get i).1 := by
        simpa [Word.atSide, Side.select, Word.xR] using hord.2.2.2 (i.cast (by simp [Word.atSide, Side.select, hs]))
      have hi_eq : (((a.reword w T).atSide .right).get i).1 = a.toDrive.right w _ T - a.W T := by
        simpa [Word.atSide, Side.select, Word.xR, hs] using N15_1M.xR_rw (a := a) (w := w) (t := T)
          (i.cast (by simp [Word.atSide, Side.select, hs]))
      have hj_eq : (((a.reword w T).atSide .right).get j).1 = a.toDrive.right w _ T - a.W T := by
        simpa [Word.atSide, Side.select, Word.xR, hs] using N15_1M.xR_rw (a := a) (w := w) (t := T)
          (j.cast (by simp [Word.atSide, Side.select, hs]))
      rw [hi'] at hpi
      linarith
  -- There MUST exist some `j₀` with `((a.reword w T).atSide s).get j₀ = 0` AND `((w.atSide s).get (e j₀)) ≠ 0`!
  have hex_sw : ∃ j₀ : Fin ((a.reword w T).atSide s).length,
      (((a.reword w T).atSide s).get j₀).1 = 0 ∧ ((w.atSide s).get (e j₀)).1 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hsum_eq : (a.reword w T).cum s 0 = w.cum s 0 ∨ (a.reword w T).cum s 0 = 0 := by
      by_cases hex0 : ∃ j : Fin ((a.reword w T).atSide s).length, (((a.reword w T).atSide s).get j).1 = 0
      · obtain ⟨j, hj⟩ := hex0
        left
        unfold Word.cum
        refine Fintype.sum_equiv e _ _ fun i => ?_
        have hiff : |(((a.reword w T).atSide s).get i).1| ≤ 0 ↔ |((w.atSide s).get (e i)).1| ≤ 0 := by
          simp only [abs_nonpos_iff]
          exact ⟨hall i, fun hi0 => hmono_zero i j hi0 hj⟩
        rw [hρ_eq i]; exact if_congr hiff rfl rfl
      · push_neg at hex0
        right
        unfold Word.cum
        refine Finset.sum_eq_zero fun i _ => if_neg (by simp [hex0 i])
    rcases hsum_eq with h1 | h2 <;> linarith
  obtain ⟨j₀, hj₀_new, hj₀_old⟩ := hex_sw
  -- Define the forward map `φ : ℝ → ℝ` on side `s`: `y = φ x` for every site `x` of `w` on side `s`!
  let φ : ℝ → ℝ := match s with
    | .left => fun x => -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-x) T - a.W T
    | .right => fun x => InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver x T - a.W T
  have hφ_eq : ∀ i : Fin ((a.reword w T).atSide s).length,
      (((a.reword w T).atSide s).get i).1 = φ ((w.atSide s).get (e i)).1 := fun i => by
    cases hs : s with
    | left =>
      have hpi := hL (Fin.cast N15_1M.length_left_rw (i.cast (by simp [Word.atSide, Side.select, hs]))) ⟨bot_le, le_rfl⟩
      have hi_eq : (((a.reword w T).atSide .left).get i).1 = a.toDrive.left w _ T - a.W T := by
        simpa [Word.atSide, Side.select, Word.xL, hs] using N15_1M.xL_rw (a := a) (w := w) (t := T)
          (i.cast (by simp [Word.atSide, Side.select, hs]))
      change (((a.reword w T).atSide .left).get i).1 =
        -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-((w.atSide .left).get (e i)).1) T - a.W T
      rw [hi_eq, hpi]; rfl
    | right =>
      have hpi := hR (Fin.cast N15_1M.length_right_rw (i.cast (by simp [Word.atSide, Side.select, hs]))) ⟨bot_le, le_rfl⟩
      have hi_eq : (((a.reword w T).atSide .right).get i).1 = a.toDrive.right w _ T - a.W T := by
        simpa [Word.atSide, Side.select, Word.xR, hs] using N15_1M.xR_rw (a := a) (w := w) (t := T)
          (i.cast (by simp [Word.atSide, Side.select, hs]))
      change (((a.reword w T).atSide .right).get i).1 =
        InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver ((w.atSide .right).get (e i)).1 T - a.W T
      rw [hi_eq, hpi]; rfl
  let S_old := ((w.atSide s).map Prod.fst).toFinset.filter (· ≠ 0)
  let S_new := (((a.reword w T).atSide s).map Prod.fst).toFinset.filter (· ≠ 0)
  let x₀ := ((w.atSide s).get (e j₀)).1
  have hx₀_mem : x₀ ∈ S_old := Finset.mem_filter.2
    ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩), hj₀_old⟩
  have hsub_img : S_new ⊆ (S_old.erase x₀).image φ := by
    intro y hy
    simp only [S_new, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨⟨q, hqm, rfl⟩, hy0⟩ := hy
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hqm
    have hyi : (((a.reword w T).atSide s).get i).1 = q.1 := by rw [hi]
    have hx_ne0 : ((w.atSide s).get (e i)).1 ≠ 0 := fun h0 => hy0 (hyi ▸ hmono_zero i j₀ h0 hj₀_new)
    have hx_ne_x₀ : ((w.atSide s).get (e i)).1 ≠ x₀ := fun heq => by
      have h1 : φ ((w.atSide s).get (e i)).1 = φ x₀ := congrArg φ heq
      rw [← hφ_eq i, ← hφ_eq j₀, hyi, hj₀_new] at h1
      exact hy0 h1
    refine Finset.mem_image.2 ⟨((w.atSide s).get (e i)).1,
      Finset.mem_erase.2 ⟨hx_ne_x₀, Finset.mem_filter.2
        ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩), hx_ne0⟩⟩,
      (hφ_eq i).symm.trans hyi⟩
  have hcard_lt : cardSitesSide (a.reword w T) s < cardSitesSide w s := by
    change S_new.card < S_old.card
    calc S_new.card
        ≤ ((S_old.erase x₀).image φ).card := Finset.card_le_card hsub_img
      _ ≤ (S_old.erase x₀).card := Finset.card_image_le
      _ < S_old.card := Finset.card_erase_lt_of_mem hx₀_mem
  exact ⟨hord, hcum_all, hcard_lt⟩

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
  have hd_eq : d = |x₀| := by simp [d, hinf, ENNReal.toReal_ofReal (abs_nonneg _)]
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
    let S_gt : Finset ℝ := (hfin_bad.toFinset.image abs).filter (r < ·)
    obtain ⟨r', hrr', hr'_lt⟩ : ∃ r' : ℝ, r < r' ∧ ∀ m ∈ S_bad, r < |m| → r' < |m| := by
      by_cases hne' : S_gt.Nonempty
      · set b := S_gt.min' hne'
        have hb : r < b := (Finset.mem_filter.1 (Finset.min'_mem S_gt hne')).2
        refine ⟨(r + b) / 2, by linarith, fun m hm hrm => ?_⟩
        have hle : b ≤ |m| := Finset.min'_le S_gt |m|
          (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_bad.mem_toFinset.2 hm, rfl⟩, hrm⟩)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne'
        refine ⟨r + 1, by linarith, fun m hm hrm => ?_⟩
        have : |m| ∈ S_gt := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_bad.mem_toFinset.2 hm, rfl⟩, hrm⟩
        rw [hne'] at this; exact (Finset.notMem_empty _ this).elim
    have hr'_pos : 0 < r' := lt_of_le_of_lt hr hrr'
    set x := s.opp.sign * r'
    have hx_abs : |x| = r' := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'_pos]
    have hx_ray : x ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * r'); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr'_pos
    have hx_not_bad : x ∉ S_bad := fun hm => (lt_irrefl r') (hx_abs ▸ hr'_lt x hm (hx_abs ▸ hrr'))
    have hx_nm_v : x ∉ v.marks := fun hm => hx_not_bad (Or.inl (Or.inl hm))
    have hxy_nm_w : x + s.sign * d ∉ w.marks := fun hm =>
      hx_not_bad (Or.inl (Or.inr ⟨x + s.sign * d, hm, by ring⟩))
    have hr'_ne_d : r' ≠ d := fun heq => hx_not_bad (Or.inr (Or.inl (by simp [x, heq])))
    have hcum_eq : v.cum s.opp r' = v.cum s.opp r := by
      unfold Word.cum
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem_m : ((v.atSide s.opp).get i).1 ∈ S_bad := Or.inl (Or.inl (by
        cases hs : s.opp <;> [exact Or.inr (Or.inl ⟨i, by simp [Word.atSide, Side.select, Word.xL, hs]⟩);
          exact Or.inr (Or.inr ⟨i, by simp [Word.atSide, Side.select, Word.xR, hs]⟩)]))
      have hiff : |((v.atSide s.opp).get i).1| ≤ r' ↔ |((v.atSide s.opp).get i).1| ≤ r := by
        constructor
        · intro hle; by_contra hgt; push_neg at hgt
          exact (not_lt.2 hle) (hr'_lt _ hmem_m hgt)
        · intro hle; exact hle.trans hrr'.le
      simp only [hiff]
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
        rw [hsign, mul_add, ← mul_assoc, N4_5G.sign_sq, one_mul, mul_neg, ← mul_assoc, N4_5G.sign_sq, one_mul]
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
      simp only [S_new, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hr
      obtain ⟨⟨⟨r', b'⟩, hmem, rfl⟩, hr0⟩ := hr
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

/-- Measurable good-step event for the ambient cursor on `Word × HField`: whenever `w.ready` and
`∀ r ≥ 0, avoid k ≤ w.cum s.opp r`, the sampled stage `a := sampleStage (k, w, h)` lies in
`N4_6Gen.Gen ∩ N2_8Transfer.G8`, has `0 < a.life`, avoids `s.opp.ray`, and if `a.life ≠ ⊤` then
`w' := rewordC a w a.life.toNNReal` is ordered, NOT ready, matches `markPosL`/`markPos` of the
regularized driver, preserves `avoid k ≤ ·.cum s.opp r`, and strictly decreases `cardSitesSide · s`! -/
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
      let Wreg : ℝ → ℝ := fun r => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0
      w'.ordered ∧
      ¬ w'.ready ∧
      (∀ r : ℝ, 0 ≤ r → avoid k ≤ w'.cum s.opp r) ∧
      cardSitesSide w' s < cardSitesSide q.1 s ∧
      (∀ i : Fin q.1.left.length,
        w'.xL (Fin.cast (List.length_ofFn (f := fun j : Fin q.1.left.length =>
          (StageLaw.reg (a.V .left j) T - StageLaw.reg a.W T, q.1.ρL j))).symm i) =
        InteractingSLE.Exist.StagedLaw.markPosL Wreg T (q.1.xL i)) ∧
      (∀ j : Fin q.1.right.length,
        w'.xR (Fin.cast (List.length_ofFn (f := fun i : Fin q.1.right.length =>
          (StageLaw.reg (a.V .right i) T - StageLaw.reg a.W T, q.1.ρR i))).symm j) =
        InteractingSLE.Exist.StagedLaw.markPos Wreg T (q.1.xR j)))}

theorem measurableSet_ambGoodStep {k : ℝ} (s : Side) (hsamp : Sampler sampleStage) :
    MeasurableSet (ambGoodStep k s) := by
  let s1 : Word × HField → Stage := fun q => sampleStage (k, q.1, q.2)
  have hs1_m : Measurable s1 := hsamp.1.comp (measurable_const.prodMk measurable_id)
  have h1 : MeasurableSet {q : Word × HField | q.1.ready} :=
    measurable_fst N62_4.measurableSet_ready_word
  have h2 : MeasurableSet {q : Word × HField | ∀ r : ℝ, 0 ≤ r → avoid k ≤ q.1.cum s.opp r} :=
    measurable_fst (measurableSet_oppCum_ge k s.opp)
  have hgen : MeasurableSet {q : Word × HField | s1 q ∈ N4_6Gen.Gen} :=
    hs1_m N4_6Gen.measurableSet_gen
  have hg8 : MeasurableSet {q : Word × HField | s1 q ∈ N2_8Transfer.G8} :=
    hs1_m N2_8Transfer.measurableSet_G8
  have hpos : MeasurableSet {q : Word × HField | (0 : ℝ≥0∞) < (s1 q).life} :=
    (PathMeasurable.measurable_life.comp hs1_m) measurableSet_Ioi
  have hdisj : MeasurableSet {q : Word × HField |
      Disjoint (Curve.ofRaw (PathMeasurable.raw (s1 q))).realTrace s.opp.ray} :=
    (PathMeasurable.measurable_path'.comp hs1_m) (measurableSet_disjoint_realTrace_ray s.opp)
  have hrew_m : Measurable (fun q : Word × HField =>
      N42_1WordReads.rewordC (s1 q) q.1 (s1 q).life.toNNReal) :=
    N42_1WordReads.measurable_rewordC.comp
      ((hs1_m.prodMk (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp hs1_m))).prodMk
        measurable_fst)
  have hnot_rdy_m : MeasurableSet {q : Word × HField |
      ¬ (N42_1WordReads.rewordC (s1 q) q.1 (s1 q).life.toNNReal).ready} :=
    (hrew_m N62_4.measurableSet_ready_word).compl
  have hcard_lt_m : MeasurableSet {q : Word × HField |
      cardSitesSide (N42_1WordReads.rewordC (s1 q) q.1 (s1 q).life.toNNReal) s < cardSitesSide q.1 s} :=
    measurableSet_lt ((measurable_cardSitesSide s).comp hrew_m)
      ((measurable_cardSitesSide s).comp measurable_fst)
  have hmarks_m : MeasurableSet {q : Word × HField |
      let a := s1 q
      let T := a.life.toNNReal
      let w' := N42_1WordReads.rewordC a q.1 T
      let Wreg : ℝ → ℝ := fun r => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0
      (∀ i : Fin q.1.left.length,
        w'.xL (Fin.cast (List.length_ofFn (f := fun j : Fin q.1.left.length =>
          (StageLaw.reg (a.V .left j) T - StageLaw.reg a.W T, q.1.ρL j))).symm i) =
        InteractingSLE.Exist.StagedLaw.markPosL Wreg T (q.1.xL i)) ∧
      (∀ j : Fin q.1.right.length,
        w'.xR (Fin.cast (List.length_ofFn (f := fun i : Fin q.1.right.length =>
          (StageLaw.reg (a.V .right i) T - StageLaw.reg a.W T, q.1.ρR i))).symm j) =
        InteractingSLE.Exist.StagedLaw.markPos Wreg T (q.1.xR j))} := by
    let fM : HField × Word → Bool := fun p =>
      let q : Word × HField := (p.2, p.1)
      let a := s1 q
      let T := a.life.toNNReal
      let w' := N42_1WordReads.rewordC a q.1 T
      let Wreg : ℝ → ℝ := fun r => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0
      decide ((∀ i : Fin q.1.left.length,
        w'.xL (Fin.cast (List.length_ofFn (f := fun j : Fin q.1.left.length =>
          (StageLaw.reg (a.V .left j) T - StageLaw.reg a.W T, q.1.ρL j))).symm i) =
        InteractingSLE.Exist.StagedLaw.markPosL Wreg T (q.1.xL i)) ∧
      (∀ j : Fin q.1.right.length,
        w'.xR (Fin.cast (List.length_ofFn (f := fun i : Fin q.1.right.length =>
          (StageLaw.reg (a.V .right i) T - StageLaw.reg a.W T, q.1.ρR i))).symm j) =
        InteractingSLE.Exist.StagedLaw.markPos Wreg T (q.1.xR j)))
    have hfM : Measurable fM := by
      apply N42_1WordReads.measurable_of_fixed_counts
      intro nL nR
      let g : HField × InteractingSLE.Exist.Staged.WordData nL nR → Word × HField :=
        fun p => (N2_3KK.wordOf p.2, p.1)
      have hgm : Measurable g := (N4_6.measurable_wordOf.comp measurable_snd).prodMk measurable_fst
      have ham : Measurable (fun p => s1 (g p)) := hs1_m.comp hgm
      have hTm : Measurable (fun p => ((s1 (g p)).life.toNNReal : ℝ)) :=
        NNReal.measurable_coe.comp (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp ham))
      have hW_reg_m : ∀ t : ℝ, Measurable (fun p =>
          StageLaw.reg (s1 (g p)).W t.toNNReal - StageLaw.reg (s1 (g p)).W 0) := fun t =>
        ((N42_1WordReads.measurable_Wtime.comp (ham.prodMk measurable_const)).sub
          (N42_1WordReads.measurable_Wtime.comp (ham.prodMk measurable_const)))
      have hW_reg_c : ∀ p, Continuous (fun r : ℝ =>
          StageLaw.reg (s1 (g p)).W r.toNNReal - StageLaw.reg (s1 (g p)).W 0) := fun p =>
        ((StageLaw.continuous_reg (s1 (g p)).W).comp continuous_real_toNNReal).sub continuous_const
      have hW_reg_0 : ∀ p, (StageLaw.reg (s1 (g p)).W (0 : ℝ).toNNReal - StageLaw.reg (s1 (g p)).W 0) = 0 :=
        fun p => by simp
      have hV_m : ∀ (d : Side) (i : ℕ), Measurable (fun p =>
          StageLaw.reg ((s1 (g p)).V d i) (s1 (g p)).life.toNNReal -
          StageLaw.reg (s1 (g p)).W (s1 (g p)).life.toNNReal) := fun d i => by
        have hVreg : Measurable (fun a : Stage => fun t : ℝ≥0 => StageLaw.reg (a.V d i) t) :=
          StageLaw.measurable_reg fun r =>
            (measurable_pi_apply r).comp ((measurable_pi_apply i).comp
              ((measurable_pi_apply d).comp ((measurable_fst.comp measurable_snd).comp N42_1WordReads.measurable_drive_obs)))
        have hVt : Measurable (fun p : Stage × ℝ≥0 => StageLaw.reg (p.1.V d i) p.2) :=
          (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_reg (a.V d i))
            (fun r => (measurable_pi_apply r).comp hVreg)).comp measurable_swap
        exact (hVt.comp (ham.prodMk (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp ham)))).sub
          (N42_1WordReads.measurable_Wtime.comp (ham.prodMk (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp ham))))
      have hset_m : MeasurableSet {p : HField × InteractingSLE.Exist.Staged.WordData nL nR |
          (∀ i : Fin nL,
            StageLaw.reg ((s1 (g p)).V .left i) (s1 (g p)).life.toNNReal -
              StageLaw.reg (s1 (g p)).W (s1 (g p)).life.toNNReal =
            InteractingSLE.Exist.StagedLaw.markPosL
              (fun r => StageLaw.reg (s1 (g p)).W r.toNNReal - StageLaw.reg (s1 (g p)).W 0)
              (s1 (g p)).life.toNNReal (p.2.1.1 i)) ∧
          (∀ j : Fin nR,
            StageLaw.reg ((s1 (g p)).V .right j) (s1 (g p)).life.toNNReal -
              StageLaw.reg (s1 (g p)).W (s1 (g p)).life.toNNReal =
            InteractingSLE.Exist.StagedLaw.markPos
              (fun r => StageLaw.reg (s1 (g p)).W r.toNNReal - StageLaw.reg (s1 (g p)).W 0)
              (s1 (g p)).life.toNNReal (p.2.1.2 j))} := by
        refine (MeasurableSet.iInter fun i => measurableSet_eq_fun (hV_m .left i) ?_).inter
          (MeasurableSet.iInter fun j => measurableSet_eq_fun (hV_m .right j) ?_)
        · exact InteractingSLE.Exist.StagedLaw.measurable_markPosL hW_reg_c hW_reg_m hW_reg_0
            hTm (fun p => NNReal.coe_nonneg _)
            ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
        · exact InteractingSLE.Exist.StagedLaw.measurable_markPos hW_reg_c hW_reg_m hW_reg_0
            hTm (fun p => NNReal.coe_nonneg _)
            ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
      have hfeq : (fun p : HField × InteractingSLE.Exist.Staged.WordData nL nR => fM (p.1, N2_3KK.wordOf p.2)) =
          fun p => if ((∀ i : Fin nL,
            StageLaw.reg ((s1 (g p)).V .left i) (s1 (g p)).life.toNNReal -
              StageLaw.reg (s1 (g p)).W (s1 (g p)).life.toNNReal =
            InteractingSLE.Exist.StagedLaw.markPosL
              (fun r => StageLaw.reg (s1 (g p)).W r.toNNReal - StageLaw.reg (s1 (g p)).W 0)
              (s1 (g p)).life.toNNReal (p.2.1.1 i)) ∧
          (∀ j : Fin nR,
            StageLaw.reg ((s1 (g p)).V .right j) (s1 (g p)).life.toNNReal -
              StageLaw.reg (s1 (g p)).W (s1 (g p)).life.toNNReal =
            InteractingSLE.Exist.StagedLaw.markPos
              (fun r => StageLaw.reg (s1 (g p)).W r.toNNReal - StageLaw.reg (s1 (g p)).W 0)
              (s1 (g p)).life.toNNReal (p.2.1.2 j))) then true else false := by
        funext p
        simp only [fM, g, decide_eq_true_iff]
        refine if_congr (and_congr ?_ ?_) rfl rfl
        · constructor
          · intro hL i
            have hi := hL (Fin.cast List.length_ofFn.symm i)
            simpa [N42_1WordReads.rewordC, N2_3KK.wordOf, Word.xL] using hi
          · intro hL i
            have hi := hL (Fin.cast List.length_ofFn i)
            simpa [N42_1WordReads.rewordC, N2_3KK.wordOf, Word.xL] using hi
        · constructor
          · intro hR j
            have hj := hR (Fin.cast List.length_ofFn.symm j)
            simpa [N42_1WordReads.rewordC, N2_3KK.wordOf, Word.xR] using hj
          · intro hR j
            have hj := hR (Fin.cast List.length_ofFn j)
            simpa [N42_1WordReads.rewordC, N2_3KK.wordOf, Word.xR] using hj
      rw [hfeq]; exact Measurable.ite hset_m measurable_const measurable_const
    have hpre : {q : Word × HField |
        let a := s1 q
        let T := a.life.toNNReal
        let w' := N42_1WordReads.rewordC a q.1 T
        let Wreg : ℝ → ℝ := fun r => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0
        (∀ i : Fin q.1.left.length,
          w'.xL (Fin.cast (List.length_ofFn (f := fun j : Fin q.1.left.length =>
            (StageLaw.reg (a.V .left j) T - StageLaw.reg a.W T, q.1.ρL j))).symm i) =
          InteractingSLE.Exist.StagedLaw.markPosL Wreg T (q.1.xL i)) ∧
        (∀ j : Fin q.1.right.length,
          w'.xR (Fin.cast (List.length_ofFn (f := fun i : Fin q.1.right.length =>
            (StageLaw.reg (a.V .right i) T - StageLaw.reg a.W T, q.1.ρR i))).symm j) =
          InteractingSLE.Exist.StagedLaw.markPos Wreg T (q.1.xR j))} =
        (fun q : Word × HField => fM (q.2, q.1)) ⁻¹' {true} := by
      ext q; simp [fM]
    rw [hpre]; exact (hfM.comp measurable_swap) (MeasurableSet.singleton true)
  have hfin_imp : MeasurableSet {q : Word × HField | (s1 q).life ≠ ⊤ →
      let a := s1 q
      let T := a.life.toNNReal
      let w' := N42_1WordReads.rewordC a q.1 T
      let Wreg : ℝ → ℝ := fun r => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0
      w'.ordered ∧ ¬ w'.ready ∧ (∀ r : ℝ, 0 ≤ r → avoid k ≤ w'.cum s.opp r) ∧
      cardSitesSide w' s < cardSitesSide q.1 s ∧
      (∀ i : Fin q.1.left.length,
        w'.xL (Fin.cast (List.length_ofFn (f := fun j : Fin q.1.left.length =>
          (StageLaw.reg (a.V .left j) T - StageLaw.reg a.W T, q.1.ρL j))).symm i) =
        InteractingSLE.Exist.StagedLaw.markPosL Wreg T (q.1.xL i)) ∧
      (∀ j : Fin q.1.right.length,
        w'.xR (Fin.cast (List.length_ofFn (f := fun i : Fin q.1.right.length =>
          (StageLaw.reg (a.V .right i) T - StageLaw.reg a.W T, q.1.ρR i))).symm j) =
        InteractingSLE.Exist.StagedLaw.markPos Wreg T (q.1.xR j))} := by
    have he : {q : Word × HField | (s1 q).life ≠ ⊤ →
        let a := s1 q
        let T := a.life.toNNReal
        let w' := N42_1WordReads.rewordC a q.1 T
        let Wreg : ℝ → ℝ := fun r => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0
        w'.ordered ∧ ¬ w'.ready ∧ (∀ r : ℝ, 0 ≤ r → avoid k ≤ w'.cum s.opp r) ∧
        cardSitesSide w' s < cardSitesSide q.1 s ∧
        (∀ i : Fin q.1.left.length,
          w'.xL (Fin.cast (List.length_ofFn (f := fun j : Fin q.1.left.length =>
            (StageLaw.reg (a.V .left j) T - StageLaw.reg a.W T, q.1.ρL j))).symm i) =
          InteractingSLE.Exist.StagedLaw.markPosL Wreg T (q.1.xL i)) ∧
        (∀ j : Fin q.1.right.length,
          w'.xR (Fin.cast (List.length_ofFn (f := fun i : Fin q.1.right.length =>
            (StageLaw.reg (a.V .right i) T - StageLaw.reg a.W T, q.1.ρR i))).symm j) =
          InteractingSLE.Exist.StagedLaw.markPos Wreg T (q.1.xR j))} =
        {q | (s1 q).life = ⊤} ∪ ((hrew_m measurableSet_ordered_word) ∩ hnot_rdy_m ∩
          (hrew_m (measurableSet_oppCum_ge k s.opp)) ∩ hcard_lt_m ∩ hmarks_m) := by
      ext q; simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_preimage]; tauto
    rw [he]
    exact ((PathMeasurable.measurable_life.comp hs1_m) (MeasurableSet.singleton ⊤)).union
      (((((hrew_m measurableSet_ordered_word).inter hnot_rdy_m).inter
        (hrew_m (measurableSet_oppCum_ge k s.opp))).inter hcard_lt_m).inter hmarks_m)
  have heq : ambGoodStep k s = h1ᶜ ∪ h2ᶜ ∪ (hgen ∩ hg8 ∩ hpos ∩ hdisj ∩ hfin_imp) := by
    ext q; simp only [ambGoodStep, mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]; tauto
  rw [heq]; exact (h1.compl.union h2.compl).union ((((hgen.inter hg8).inter hpos).inter hdisj).inter hfin_imp)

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
    rw [← N4_1.coupled_snd' hk.1 hwo, ae_map_iff measurable_snd.aemeasurable hGw_m,
      ← hlaw, ae_map_iff hmeas_c.aemeasurable (measurable_snd hGw_m)]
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
      (N2_3.existsUnique_isStageLaw hk.1 hwo).unique ⟨e, X, hR, rfl⟩
        (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hwo))
    have hmiss_unm_e : ∀ᵐ ω ∂e.law, ∀ x ∈ s.opp.ray, x ∉ w.marks → x ∉ (X ω).path.realTrace :=
      ae_of_ae_map hXm.aemeasurable (hXlaw.symm ▸ ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hwo) hmiss_unm_ch)
    -- 2. Mark avoidance on `s.opp.ray` via `N4_4.ae_ne_of_runs_covered` + `N2_5.ae_ne_of_runs_uncovered_good`!
    have hcrit_lt_avoid : crit k < avoid k := by unfold crit avoid; linarith [hk.1, hk.2]
    have hmiss_marks_e : ∀ᵐ ω ∂e.law, ∀ x ∈ w.sites s.opp, x ∈ s.opp.ray →
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := by
      have hfin : (w.sites s.opp ∩ s.opp.ray).Finite :=
        (N42_1ForwardGeometry.finite_sites hwo s.opp).inter_of_left _
      haveI : Countable (w.sites s.opp ∩ s.opp.ray) := hfin.countable.to_subtype
      have h1 : ∀ x : (w.sites s.opp ∩ s.opp.ray), ∀ᵐ ω ∂e.law,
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
    filter_upwards [hs1_e, hgen_e, hinj_e, hfg, hC.2.2.2.2.2, hmiss_unm_e, hmiss_marks_e] with
      ω h1e hge hinj ⟨hfr, hgn⟩ hp hunm hmk _ _
    rw [h1e]
    have hg8_e : X ω ∈ N2_8Transfer.G8 := N2_8Transfer.mem_G8 hfr hgn hp.1 hinj
    have hpos_e : (0 : ℝ≥0∞) < (X ω).life := hp.life_pos
    have hgood : X ω ∈ PathMeasurable.good := PathMeasurable.good_of_generated hgn
    have hpath_eq : Curve.ofRaw (PathMeasurable.raw (X ω)) = (X ω).path :=
      (PathMeasurable.path_eq_ofRaw hgood).symm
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
    refine ⟨hge, hg8_e, hpos_e, hdisj_e, fun hfin => ?_⟩
    set T := (X ω).life.toNNReal
    have hTl : (T : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hfin
    have hTpos : 0 < T := ENNReal.toNNReal_pos hp.life_pos.ne' hfin
    obtain ⟨hord_rw, hopp_rw, hcard_rw⟩ := reword_step_decrease hk hwr hopp hgn hfr hp hfin
    have hnot_rdy : ¬ ((X ω).reword w T).ready := N42_1NaturalEnd.not_ready_terminal hfr hp hTpos hTl
    have hW := hfr.1
    have hWc : Continuous (X ω).toDrive.realDriver := hW.comp continuous_real_toNNReal
    have hW0 : (X ω).toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hp.1
    have hWreg_eq : (fun r : ℝ => StageLaw.reg (X ω).W r.toNNReal - StageLaw.reg (X ω).W 0) =
        (X ω).toDrive.realDriver := by
      funext r; rw [StageLaw.reg_eq hW, StageLaw.reg_eq hW, hp.1, sub_zero]; rfl
    obtain ⟨hL, hR⟩ := N4_1.stopped_force_read hp hW (fun i => hfr.2.1 _ _) (fun j => hfr.2.1 _ _)
      hTpos hTl.le hW (fun _ _ => rfl)
    refine ⟨by rwa [N42_1WordReads.rewordC_eq hfr],
      by rwa [N42_1WordReads.rewordC_eq hfr],
      by rwa [N42_1WordReads.rewordC_eq hfr],
      by rwa [N42_1WordReads.rewordC_eq hfr], ?_, ?_⟩
    · intro i
      rw [hWreg_eq, InteractingSLE.Sec5.CrossCond.Gen.markPosL_eq_rightImg_of_nonpos hWc hW0 T.coe_nonneg (hwo.2.1 i)]
      have hli := hL i ⟨bot_le, le_rfl⟩
      simp only [N42_1WordReads.rewordC, Word.xL, List.get_eq_getElem, Fin.val_cast, List.getElem_ofFn,
        StageLaw.reg_eq (hfr.2.1 .left _), StageLaw.reg_eq hW]
      change (X ω).toDrive.left w i T - (X ω).W T = _
      rw [hli]; rfl
    · intro j
      rw [hWreg_eq, InteractingSLE.Sec5.CrossCond.Gen.markPos_eq_rightImg_of_nonneg hWc hW0 T.coe_nonneg (hwo.2.2.2 j)]
      have hrj := hR j ⟨bot_le, le_rfl⟩
      simp only [N42_1WordReads.rewordC, Word.xR, List.get_eq_getElem, Fin.val_cast, List.getElem_ofFn,
        StageLaw.reg_eq (hfr.2.1 .right _), StageLaw.reg_eq hW]
      change (X ω).toDrive.right w j T - (X ω).W T = _
      rw [hrj]; rfl
  · exact Filter.Eventually.of_forall fun _ h1 h2 => (hcond ⟨h1, h2⟩).elim

/-! ### 3. Full ambient cursor match and uniform finite termination (`ambCursor_terminates`) -/

/-- For `(p.actual k).field k`-a.e. `h` (when `p` is valid, `endsOK`, `p.required s`, and satisfies
opposite-side repulsion `∀ r ≥ 0, avoid k < (ambientWord p k s).cum s.opp r`):
- At EVERY step `n : ℕ`, `ambCodeN p k s n h` matches `ambCursor p k s h n` (word, field, chart on
  `closure half`, done flag, past curve);
- Every active step avoids `s.opp.ray` and lies in `N4_6Gen.Gen`;
- `cardSitesSide (ambCursor p k s h n).w s + n ≤ (p.wall s).steps.length` whenever `done = false`;
- Hence `(ambCursor p k s h (ambTermBound p s)).done = true` and `ambArc p k s h = ambArcCode p k s h`! -/
theorem ambCursor_terminates {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : endsOK p) (hreq : p.required s)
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
          N2_8.SimpleStage a ∧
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
  have hstep_ae : ∀ n : ℕ, ∀ᵐ h ∂P,
      (ambCodeN p k s n h).1.2.2.1 = false →
      ((ambCodeN p k s n h).1.2.1, (ambCodeN p k s n h).2) ∈ ambGoodStep k s := by
    intro n
    have hGn := ambStep_fresh hk hp hreq hsamp n
    have hS_m : MeasurableSet {h : HField | (ambCodeN p k s n h).1.2.2.1 = false} :=
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
        (measurable_ambCodeN p s hsamp n)) (MeasurableSet.singleton false)
    have hE_m : MeasurableSet {q : (Fin (n + 1) → CursorCode) × HField |
        ((q.1 (Fin.last n)).2.1, q.2) ∈ ambGoodStep k s} :=
      ((((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last n))).comp measurable_fst).prodMk
        measurable_snd) (measurableSet_ambGoodStep s hsamp)
    have hae := N1_1.ae_of_given hGn.1 hE_m (Filter.Eventually.of_forall fun z =>
      ae_ambGoodStep hk s hsamp (z (Fin.last n)).2.1)
    exact (ae_restrict_iff' hS_m).1 hae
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
  filter_upwards [ae_all_iff.2 hstep_ae] with h hall
  set c : ℕ → Cursor := ambCursor p k s h
  set cc : ℕ → CursorCode × HField := fun n => ambCodeN p k s n h
  have hinv : ∀ n : ℕ,
      (cc n).1.2.2.1 = (c n).done ∧
      (cc n).1.2.1 = (c n).w ∧
      (cc n).2 = (c n).h ∧
      (cc n).1.2.2.2 = (c n).past ∧
      (c n).w.ordered ∧
      (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c n).w.cum s.opp r) ∧
      ((c n).done = false → cardSitesSide (c n).w s + n ≤ (p.wall s).steps.length) ∧
      ContinuousOn (c n).chart (closure half) ∧
      MapsTo (c n).chart (closure half) (closure half) ∧
      (∀ z : N42_1ChartRead.K, (cc n).1.1 z = (c n).chart z) ∧
      ((c n).done = false → (c n).past.finish = (c n).chart (pt 0)) ∧
      ((c n).done = false → (c n).w.ready →
        let a := sampleStage (k, (c n).w, (c n).h)
        a ∈ N4_6Gen.Gen ∧
        N2_8.SimpleStage a ∧
        0 < a.life ∧
        Disjoint a.path.realTrace s.opp.ray ∧
        (a.life ≠ ⊤ →
          let T := a.life.toNNReal
          let w := (c n).w
          ¬ (a.reword w T).ready ∧
          (∀ i : Fin w.left.length,
            a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
              (fun r => -a.toDrive.realDriver r) (-w.xL i) T) ∧
          (∀ j : Fin w.right.length,
            a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
              a.toDrive.realDriver (w.xR j) T))) := by
    -- Helper turning `ambGoodStep` membership into the exact active-step properties:
    have hgood_extract : ∀ {w : Word} {h' : HField},
        w.ordered → w.ready → (∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r) →
        (w, h') ∈ ambGoodStep k s →
        let a := sampleStage (k, w, h')
        a ∈ N4_6Gen.Gen ∧ N2_8.SimpleStage a ∧ 0 < a.life ∧ Disjoint a.path.realTrace s.opp.ray ∧
        (a.life ≠ ⊤ →
          let T := a.life.toNNReal
          ¬ (a.reword w T).ready ∧
          (∀ i : Fin w.left.length,
            a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
              (fun r => -a.toDrive.realDriver r) (-w.xL i) T) ∧
          (∀ j : Fin w.right.length,
            a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
              a.toDrive.realDriver (w.xR j) T)) := by
      intro w h' hwo hrdy hopp_w hg_step
      obtain ⟨hge, hg8, hpos, hdisj, hfin_all⟩ := hg_step hrdy hopp_w
      set a := sampleStage (k, w, h')
      have hW := hge.1; have hV := hge.2.1; have hW0 := hge.2.2.1; have hgn := hge.2.2.2
      have hgood := PathMeasurable.good_of_generated hgn
      rw [← PathMeasurable.path_eq_ofRaw hgood] at hdisj
      refine ⟨hge, N2_8Transfer.simpleStage_of_mem hg8, hpos, hdisj, fun hfin => ?_⟩
      obtain ⟨-, hnr, -, -, hML, hMR⟩ := hfin_all hfin
      set T := a.life.toNNReal
      have hre_eq : N42_1WordReads.rewordC a w T = a.reword w T := by
        unfold N42_1WordReads.rewordC Stage.reword
        simp_rw [StageLaw.reg_eq hW, StageLaw.reg_eq (hV _ _)]; rfl
      have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
      have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
      have hWreg_eq : (fun r : ℝ => StageLaw.reg a.W r.toNNReal - StageLaw.reg a.W 0) = a.toDrive.realDriver := by
        funext r; rw [StageLaw.reg_eq hW, StageLaw.reg_eq hW, hW0, sub_zero]; rfl
      refine ⟨hre_eq ▸ hnr, fun i => ?_, fun j => ?_⟩
      · have h1 := hML i
        rw [hWreg_eq, InteractingSLE.Sec5.CrossCond.Gen.markPosL_eq_rightImg_of_nonpos hWc hW0' T.coe_nonneg (hwo.2.1 i)] at h1
        simp only [N42_1WordReads.rewordC, Word.xL, List.get_eq_getElem, Fin.val_cast, List.getElem_ofFn,
          StageLaw.reg_eq (hV .left _), StageLaw.reg_eq hW] at h1
        change a.toDrive.left w i T = _
        have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
        linarith
      · have h1 := hMR j
        rw [hWreg_eq, InteractingSLE.Sec5.CrossCond.Gen.markPos_eq_rightImg_of_nonneg hWc hW0' T.coe_nonneg (hwo.2.2.2 j)] at h1
        simp only [N42_1WordReads.rewordC, Word.xR, List.get_eq_getElem, Fin.val_cast, List.getElem_ofFn,
          StageLaw.reg_eq (hV .right _), StageLaw.reg_eq hW] at h1
        change a.toDrive.right w j T = _
        have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
        linarith
    intro n
    induction n with
    | zero =>
      have h0_ord : (ambientWord p k s).ordered := ambientWord_ordered hp hend s
      have h0_opp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ (ambientWord p k s).cum s.opp r :=
        fun r hr => (hopp r hr).le
      have h0_fin : (Curve.const (pt 0)).finish = pt 0 := by
        have hconst : Curve.const (pt 0) = Curve.ofRaw (N1_1.rawOf (continuousOn_const (c := pt 0))) :=
          N1_1.ofFun_eq_rawOf continuousOn_const
        rw [hconst, N4_3Rep.finish_ofRaw]; rfl
      exact ⟨rfl, rfl, rfl, rfl, h0_ord, h0_opp,
        fun _ => by simpa using cardSitesSide_ambientWord p k s,
        continuousOn_id, mapsTo_id _, fun _ => rfl, fun _ => h0_fin,
        fun _ hrdy => hgood_extract h0_ord hrdy h0_opp (hall 0 rfl)⟩
    | succ n ih =>
      obtain ⟨hdone, hw, hh, hpast, hword, hopp_n, hcard_n, hch_c, hch_m, hch_eq, hfin, hact_n⟩ := ih
      have hc_step : c (n + 1) = (c n).step k s := Function.iterate_succ_apply' _ n _
      have hcc_step : cc (n + 1) = stepCode k s (cc n) := Function.iterate_succ_apply' _ n _
      -- First prove the first 11 invariants, then derive the 12th from `hall (n + 1)`!
      suffices h11 :
          (cc (n + 1)).1.2.2.1 = (c (n + 1)).done ∧
          (cc (n + 1)).1.2.1 = (c (n + 1)).w ∧
          (cc (n + 1)).2 = (c (n + 1)).h ∧
          (cc (n + 1)).1.2.2.2 = (c (n + 1)).past ∧
          (c (n + 1)).w.ordered ∧
          (∀ r : ℝ, 0 ≤ r → avoid k ≤ (c (n + 1)).w.cum s.opp r) ∧
          ((c (n + 1)).done = false → cardSitesSide (c (n + 1)).w s + (n + 1) ≤ (p.wall s).steps.length) ∧
          ContinuousOn (c (n + 1)).chart (closure half) ∧
          MapsTo (c (n + 1)).chart (closure half) (closure half) ∧
          (∀ z : N42_1ChartRead.K, (cc (n + 1)).1.1 z = (c (n + 1)).chart z) ∧
          ((c (n + 1)).done = false → (c (n + 1)).past.finish = (c (n + 1)).chart (pt 0)) by
        obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := h11
        refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, fun hdf hrdy => ?_⟩
        exact hgood_extract d5 hrdy d6 (d2 ▸ d3 ▸ hall (n + 1) (d1.trans hdf))
      rw [hc_step, hcc_step]
      unfold Cursor.step stepCode
      simp only [hdone, hw, hh, hpast]
      by_cases hd : (c n).done = true
      · simp only [hd, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, rfl, hword, hopp_n, fun hf => absurd (hd.symm.trans hf) (by decide),
          hch_c, hch_m, hch_eq, fun hf => absurd (hd.symm.trans hf) (by decide)⟩
      · have hdf : (c n).done = false := Bool.eq_false_iff.2 hd
        simp only [hd, ↓reduceIte]
        have hfin_n : (c n).past.finish = (c n).chart (pt 0) := hfin hdf
        have hcard_le : cardSitesSide (c n).w s + n ≤ (p.wall s).steps.length := hcard_n hdf
        by_cases hrdy : (c n).w.ready
        · -- Active step!
          simp only [hrdy, ↓reduceIte]
          unfold Cursor.activeStep
          set a := sampleStage (k, (c n).w, (c n).h)
          have hstep_ok := hall n (hdone.trans hdf) (hw.symm ▸ hrdy) (hw.symm ▸ hopp_n)
          rw [hw, hh] at hstep_ok
          obtain ⟨hgen_g, -, -, -, hrew_ok⟩ := hstep_ok
          have hW : Continuous a.W := hgen_g.1
          have hV : ∀ d i, Continuous (a.V d i) := hgen_g.2.1
          have hW0 : a.W 0 = 0 := hgen_g.2.2.1
          have hgen : a.generated := hgen_g.2.2.2
          have hgood : a ∈ PathMeasurable.good := PathMeasurable.good_of_generated hgen
          have hpath_eq : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
            (PathMeasurable.path_eq_ofRaw hgood).symm
          have ha_tr : a.path.trace ⊆ closure half := N4_1.trace_path_subset hgen
          have hmap_eq : N42_1RecordOperations.mapCurve (cc n).1.1 (Curve.ofRaw (PathMeasurable.raw a)) =
              a.path.map (c n).chart := by
            rw [hpath_eq]
            exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq ha_tr
          have ha_start : (a.path.map (c n).chart).start = (c n).chart (pt 0) := by
            have hK : IsCompact (closure half) := isClosed_closure.isCompact
            rw [N17_2Chart.map_eq hK ha_tr hch_c, N4_3Rep.start_ofRaw]
            change (c n).chart (a.path.rep 0) = _
            have ha0 : a.path.start = pt 0 := by
              rw [← hpath_eq, N4_3Rep.start_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
              have h0lt : (0 : ℝ) < 1 := by norm_num
              simp [Stage.fromTime, h0lt, hgen.1.1]
            have hrep0 : a.path.rep 0 = a.path.start := by simp [Curve.start, Curve.run]
            rw [hrep0, ha0]
          have hjoin_eq : N1_1J.joinC ((c n).past, N42_1RecordOperations.mapCurve (cc n).1.1
              (Curve.ofRaw (PathMeasurable.raw a))) = (c n).past.join (a.path.map (c n).chart) := by
            rw [hmap_eq]
            exact N1_1J.joinC_eq_join (hfin_n.trans ha_start.symm)
          by_cases hl : a.life = ⊤
          · simp only [hl, ↓reduceIte, Cursor.complete]
            exact ⟨rfl, rfl, rfl, hjoin_eq, hword, hopp_n, fun hf => absurd hf (by decide),
              hch_c, hch_m, hch_eq, fun hf => absurd hf (by decide)⟩
          · simp only [hl, ↓reduceIte]
            set t : ℝ≥0 := a.life.toNNReal
            have htl : (t : ℝ≥0∞) ≤ a.life := le_of_eq (ENNReal.coe_toNNReal hl)
            have hzc_props : ContinuousOn (a.zipChart t) (closure half) ∧
                MapsTo (a.zipChart t) (closure half) (closure half) ∧
                (∀ z ∈ QuantumZipper.H, a.zipChart t (pt z) = pt (a.unzip t z)) ∧
                a.zipChart t (pt 0) = pt (a.η t) := by
              by_cases ht0 : t = 0
              · subst ht0
                have h0 := N42_1Origin.zipChart_zero hW hW0
                refine ⟨continuousOn_id.congr h0, fun z hz => by rw [h0 hz]; exact hz, fun z hz => ?_, ?_⟩
                · rw [h0 (subset_closure ⟨z, hz, rfl⟩)]
                  change pt z = pt (QuantumZipper.fwdMapInv a.toDrive.realDriver 0 z)
                  rw [QuantumZipper.E6.fwdMapInv_zero_eq_self (hW.comp continuous_real_toNNReal)
                    (by simpa [Drive.realDriver] using hW0) hz]
                · rw [h0 N6_6.pt_zero_mem_closure_half]; simp [hgen.1.1]
              · have h' := N42_1ClosedChart.zipChart_closed hgen hW hW0 (pos_iff_ne_zero.2 ht0) htl
                exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
            have hcc_eq : ∀ z : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t z = a.zipChart t z :=
              N42_1StageChartCode.chartCode_eq hW hW0 t hzc_props.1 hzc_props.2.2.1
            have hcomp_eq : ∀ z : N42_1ChartRead.K,
                N42_1RecordOperations.compCode ((cc n).1.1, N42_1StageChartCode.chartCode a t) z =
                  ((c n).chart ∘ a.zipChart t) z := fun z => by
              have hmaps_z : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t w ∈ closure half :=
                fun w => by rw [hcc_eq w]; exact hzc_props.2.1 w.2
              rw [N42_1RecordOperations.compCode_eq hmaps_z z, hch_eq, hcc_eq z]
            have hreword_eq : N42_1WordReads.rewordC a (c n).w t = a.reword (c n).w t := by
              unfold N42_1WordReads.rewordC Stage.reword
              simp_rw [StageLaw.reg_eq hW, StageLaw.reg_eq (hV _ _)]
              rfl
            have hact_eq : N62_4.activeCode k a (c n).h t = a.active k (c n).h t :=
              N62_4.activeCode_eq hW hW0
            obtain ⟨hrew_ord, -, hrew_opp, hrew_card, -, -⟩ := hrew_ok hl
            rw [hreword_eq] at hrew_ord hrew_opp hrew_card
            have hfin_next : ((c n).past.join (a.path.map (c n).chart)).finish =
                ((c n).chart ∘ a.zipChart t) (pt 0) := by
              rw [← hjoin_eq]
              have ha_fin : (a.path.map (c n).chart).finish = (c n).chart (pt (a.η t)) := by
                have hK : IsCompact (closure half) := isClosed_closure.isCompact
                rw [N17_2Chart.map_eq hK ha_tr hch_c, N4_3Rep.finish_ofRaw]
                change (c n).chart (a.path.rep 1) = _
                have ha1 : a.path.finish = pt (a.η t) := by
                  rw [← hpath_eq, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
                  simp [Stage.fromTime, Stage.endPoint, hl, t]
                have hrep1 : a.path.rep 1 = a.path.finish := by simp [Curve.finish, Curve.run]
                rw [hrep1, ha1]
              have hconc_fin : (N1_1J.joinC ((c n).past, a.path.map (c n).chart)).finish =
                  (a.path.map (c n).chart).finish := by
                unfold N1_1J.joinC
                rw [N4_3Rep.finish_ofRaw]
                have hrep_m : (c n).past.rep 1 = (a.path.map (c n).chart).rep 0 := by
                  simpa [Curve.finish, Curve.start, Curve.run] using hfin_n.trans ha_start.symm
                simp only [N1_1J.conc, dif_pos hrep_m, ContinuousMap.coe_mk, N1_1J.concF]
                have hnot : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
                rw [if_neg hnot]
                simp [N1_1J.proj_one, Curve.finish, Curve.run]
              rw [hmap_eq, hconc_fin, ha_fin, Function.comp_apply, hzc_props.2.2.2]
            exact ⟨rfl, hreword_eq, hact_eq, hjoin_eq, hrew_ord, hrew_opp,
              fun _ => by omega,
              hch_c.comp hzc_props.1 hzc_props.2.1, hch_m.comp hzc_props.2.1, hcomp_eq, fun _ => hfin_next⟩
        · -- `connect` branch!
          simp only [hrdy, ↓reduceIte]
          unfold Cursor.connect
          by_cases hemp : (c n).w.sites s ∩ s.ray = ∅
          · have hd_top : forwardDist s (c n).w = ⊤ := (forwardDist_eq_top_iff s (c n).w).2 hemp
            simp only [hemp, hd_top, ↓reduceIte, Cursor.complete]
            have hmap_r : N42_1RecordOperations.mapCurve (cc n).1.1 (alongRay s) =
                (alongRay s).map (c n).chart :=
              N42_1RecordOperations.mapCurve_eq hch_c hch_eq htr_ray
            have hr_st : ((alongRay s).map (c n).chart).start = (c n).chart (pt 0) := by
              have hK : IsCompact (closure half) := isClosed_closure.isCompact
              rw [N17_2Chart.map_eq hK htr_ray hch_c, N4_3Rep.start_ofRaw]
              have hrep0 : (alongRay s).rep 0 = (alongRay s).start := by simp [Curve.start, Curve.run]
              change (c n).chart ((alongRay s).rep 0) = _
              rw [hrep0, N14_1.alongRay_eq, N4_3Rep.start_ofRaw]; rfl
            have hjoin_r : N1_1J.joinC ((c n).past, N42_1RecordOperations.mapCurve (cc n).1.1 (alongRay s)) =
                (c n).past.join ((alongRay s).map (c n).chart) := by
              rw [hmap_r]; exact N1_1J.joinC_eq_join (hfin_n.trans hr_st.symm)
            exact ⟨rfl, rfl, rfl, hjoin_r, hword, hopp_n, fun hf => absurd hf (by decide),
              hch_c, hch_m, hch_eq, fun hf => absurd hf (by decide)⟩
          · have hd_ntop : forwardDist s (c n).w ≠ ⊤ := fun h' => hemp ((forwardDist_eq_top_iff s (c n).w).1 h')
            simp only [hemp, hd_ntop, ↓reduceIte]
            have hne : ((c n).w.sites s ∩ s.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hemp
            obtain ⟨-, -, hnew_ord, hnew_opp, hnew_card⟩ :=
              connect_step_decrease hk hword hrdy hopp_n hne
            have hdist_eq : forwardDist s (c n).w =
                sInf (ENNReal.ofReal ∘ abs '' ((c n).w.sites s ∩ s.ray)) := rfl
            set y : ℝ := s.sign * sInf (abs '' ((c n).w.sites s ∩ s.ray))
            have hy_eq : s.sign * (forwardDist s (c n).w).toReal = y := by
              rw [forwardDist_toReal_eq hemp]
            rw [hy_eq]
            have htr_aff : translate y = N17_2Chart.aff 1 y := by
              funext q; induction q using OnePoint.rec with
              | infty => rfl
              | coe z => simp [translate, N17_2Chart.aff, atInfinity, OnePoint.map]
            have htr_c : ContinuousOn (translate y) (closure half) := by
              rw [htr_aff]; exact (N17_2Chart.continuous_aff one_pos y).continuousOn
            have htr_m : MapsTo (translate y) (closure half) (closure half) := by
              rw [htr_aff]; exact N17_2Chart.mapsTo_aff one_pos y
            have hcomp_t : ∀ z : N42_1ChartRead.K,
                N42_1RecordOperations.compCode ((cc n).1.1, N42_1RecordOperations.translateCode y) z =
                  ((c n).chart ∘ translate y) z := fun z => by
              rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps y) z, hch_eq]
              rfl
            have hroot_eq : N42_1RootCode.root k (c n).w y = (c n).w.atNewRoot k y := by
              rw [N42_1RootCode.root_eq_steps hword k y]
              unfold Word.atNewRoot N7_1H.stepsOf
              rw [N42_1Connector.breaks_eq_marksF]
            have hflow_eq : InteractingSLE.Exist.flowField y 0 (c n).h =
                pullAdd hWin (fun z : ℂ => z + (y : ℂ)) (fun _ => 0) (c n).h :=
              (N42_1Translation.pullAdd_translate y 0 (c n).h).symm
            have hmap_l : N42_1RecordOperations.mapCurve (cc n).1.1
                (Curve.ofRaw (N42_1RecordOperations.rawLine y)) = (linePiece 0 y).map (c n).chart := by
              rw [N42_1RecordOperations.linePiece_eq y]
              exact N42_1RecordOperations.mapCurve_eq hch_c hch_eq (htr_line y)
            have hl_st : ((linePiece 0 y).map (c n).chart).start = (c n).chart (pt 0) := by
              have hK : IsCompact (closure half) := isClosed_closure.isCompact
              rw [N17_2Chart.map_eq hK (htr_line y) hch_c, N4_3Rep.start_ofRaw]
              have hrep0 : (linePiece 0 y).rep 0 = (linePiece 0 y).start := by simp [Curve.start, Curve.run]
              have hst0 : (linePiece 0 y).start = pt 0 := by
                rw [← N42_1RecordOperations.linePiece_eq y, N4_3Rep.start_ofRaw]
                simp [N42_1RecordOperations.rawLine, realPt]
              change (c n).chart ((linePiece 0 y).rep 0) = _
              rw [hrep0, hst0]
            have hjoin_l : N1_1J.joinC ((c n).past, N42_1RecordOperations.mapCurve (cc n).1.1
                (Curve.ofRaw (N42_1RecordOperations.rawLine y))) =
                (c n).past.join ((linePiece 0 y).map (c n).chart) := by
              rw [hmap_l]; exact N1_1J.joinC_eq_join (hfin_n.trans hl_st.symm)
            have hfin_next : ((c n).past.join ((linePiece 0 y).map (c n).chart)).finish =
                ((c n).chart ∘ translate y) (pt 0) := by
              rw [← hjoin_l]
              have hl_fin : ((linePiece 0 y).map (c n).chart).finish = (c n).chart (realPt y) := by
                have hK : IsCompact (closure half) := isClosed_closure.isCompact
                rw [N17_2Chart.map_eq hK (htr_line y) hch_c, N4_3Rep.finish_ofRaw]
                have hrep1 : (linePiece 0 y).rep 1 = (linePiece 0 y).finish := by simp [Curve.finish, Curve.run]
                have hfn1 : (linePiece 0 y).finish = realPt y := by
                  rw [← N42_1RecordOperations.linePiece_eq y, N4_3Rep.finish_ofRaw]
                  simp [N42_1RecordOperations.rawLine]
                change (c n).chart ((linePiece 0 y).rep 1) = _
                rw [hrep1, hfn1]
              have hconc_fin : (N1_1J.joinC ((c n).past, (linePiece 0 y).map (c n).chart)).finish =
                  ((linePiece 0 y).map (c n).chart).finish := by
                unfold N1_1J.joinC
                rw [N4_3Rep.finish_ofRaw]
                have hrep_m : (c n).past.rep 1 = ((linePiece 0 y).map (c n).chart).rep 0 := by
                  simpa [Curve.finish, Curve.start, Curve.run] using hfin_n.trans hl_st.symm
                simp only [N1_1J.conc, dif_pos hrep_m, ContinuousMap.coe_mk, N1_1J.concF]
                have hnot : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
                rw [if_neg hnot]
                simp [N1_1J.proj_one, Curve.finish, Curve.run]
              rw [hmap_l, hconc_fin, hl_fin]
              change (c n).chart (realPt y) = (c n).chart (translate y (pt 0))
              congr 1; simp [translate, atInfinity, realPt, pt, OnePoint.map]
            rw [← hdist_eq, hy_eq] at hnew_ord hnew_opp hnew_card
            exact ⟨rfl, hroot_eq, hflow_eq, hjoin_l, hnew_ord, hnew_opp,
              fun _ => by omega,
              hch_c.comp htr_c htr_m, hch_m.comp htr_m, hcomp_t, fun _ => hfin_next⟩
  have hdone_T : (c (ambTermBound p s)).done = true := by
    by_contra hf
    have hdf : (c (ambTermBound p s)).done = false := Bool.eq_false_iff.2 hf
    have hle := (hinv (ambTermBound p s)).2.2.2.2.2.2.1 hdf
    unfold ambTermBound at hle
    omega
  exact ⟨hinv, hdone_T, (hinv (ambTermBound p s)).2.2.2.1.symm⟩

end IGBlueprint.Lib.N7_4

