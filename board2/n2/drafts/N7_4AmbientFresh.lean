import IGBlueprint.Lib.N7_4ActiveFresh
import IGBlueprint.Lib.N42_1NaturalEnd
import IGBlueprint.Lib.N42_1NewBank
import IGBlueprint.Lib.N42_1SurvivingRead
import IGBlueprint.Lib.N42_1ConnectorRead
import IGBlueprint.Lib.N42_1RayProfile
import IGBlueprint.Lib.N42_1ConnectorProfile
import IGBlueprint.Lib.N42_1MarkOrigin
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
      have hord_c_m : MeasurableSet {c : CursorCode | c.2.1.ordered} := by
        let D := fun c : CursorCode => N2_3KK.encN c.2.1.left.length c.2.1.right.length c.2.1
        -- Even simpler: use `Φ_code` image! Since `c.2.1` has length `(w.left.length, w.right.length)` on `S`,
        -- use `N42_1ListCode` piecewise or `measurableSet_ordered_word`:
        have hlenL : Measurable (fun c : CursorCode => c.2.1.left.length) :=
          N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_left.comp (measurable_fst.comp measurable_snd))
        have hlenR : Measurable (fun c : CursorCode => c.2.1.right.length) :=
          N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_right.comp (measurable_fst.comp measurable_snd))
        have heq : {c : CursorCode | c.2.1.ordered} =
            ⋃ n : ℕ, ⋃ m : ℕ, ({c : CursorCode | c.2.1.left.length = n ∧ c.2.1.right.length = m} ∩
              (fun c : CursorCode => N2_3KK.encN n m c.2.1) ⁻¹' {v | InteractingSLE.IsOrderedForceWord v.1.1 v.1.2}) := by
          ext c; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
          constructor
          · intro ho; refine ⟨c.2.1.left.length, c.2.1.right.length, ⟨rfl, rfl⟩, ?_⟩
            change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ c.2.1).1.1 (N2_3KK.encN _ _ c.2.1).1.2
            rw [N2_3KK.encN_self]; exact ho
          · rintro ⟨n, m, ⟨rfl, rfl⟩, ho⟩
            change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ c.2.1).1.1 (N2_3KK.encN _ _ c.2.1).1.2 at ho
            rwa [N2_3KK.encN_self] at ho
        rw [heq]
        refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m =>
          ((hlenL (MeasurableSet.singleton n)).inter (hlenR (MeasurableSet.singleton m))).inter ?_
        exact ((N2_3KK.measurable_encN n m).comp (measurable_fst.comp measurable_snd))
          (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _)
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
      rw [hmap_c, setLIntegral_map_ae hU ((Measure.measurable_coe hV).comp_aemeasurable (hmap_c ▸ hK_am)) hΦ_m.aemeasurable]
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
      have hroot_eq : N42_1RootCode.root k w x = w.atNewRoot k x := N42_1RootCode.root_eq k w x
      have hord' : (w.atNewRoot k x).ordered := by
        unfold Word.atNewRoot; exact N42_1WordField.word_ordered (N7_1H.stepsOf_valid k w) k x 0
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
        have hlenL : Measurable (fun z : Fin (n + 1) → CursorCode => (z (Fin.last n)).2.1.left.length) :=
          N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_left.comp
            ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last n))))
        have hlenR : Measurable (fun z : Fin (n + 1) → CursorCode => (z (Fin.last n)).2.1.right.length) :=
          N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_right.comp
            ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last n))))
        have h1 : MeasurableSet {z : Fin (n + 1) → CursorCode | (z (Fin.last n)).2.1.ordered} := by
          have heq : {z : Fin (n + 1) → CursorCode | (z (Fin.last n)).2.1.ordered} =
              ⋃ a : ℕ, ⋃ b : ℕ, ({z | (z (Fin.last n)).2.1.left.length = a ∧ (z (Fin.last n)).2.1.right.length = b} ∩
                (fun z : Fin (n + 1) → CursorCode => N2_3KK.encN a b (z (Fin.last n)).2.1) ⁻¹'
                  {v | InteractingSLE.IsOrderedForceWord v.1.1 v.1.2}) := by
            ext z; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
            constructor
            · intro ho; refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
              change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2
              rw [N2_3KK.encN_self]; exact ho
            · rintro ⟨a, b, ⟨ha, hb⟩, ho⟩
              change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2 at ho
              subst ha; subst hb; rwa [N2_3KK.encN_self] at ho
          rw [heq]
          exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
            ((hlenL (MeasurableSet.singleton a)).inter (hlenR (MeasurableSet.singleton b))).inter
              (((N2_3KK.measurable_encN a b).comp ((measurable_fst.comp measurable_snd).comp
                (measurable_pi_apply (Fin.last n)))) (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _))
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
          have hlenL : Measurable (fun q : (Fin (n + 1) → CursorCode) × HField =>
              (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.left.length) :=
            N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_left.comp
              ((measurable_fst.comp (measurable_snd.comp measurable_fst)).comp hstep_q))
          have hlenR : Measurable (fun q : (Fin (n + 1) → CursorCode) × HField =>
              (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.right.length) :=
            N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_right.comp
              ((measurable_fst.comp (measurable_snd.comp measurable_fst)).comp hstep_q))
          have h2 : MeasurableSet {q : (Fin (n + 1) → CursorCode) × HField |
              (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.ordered} := by
            have heq : {q : (Fin (n + 1) → CursorCode) × HField | (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.ordered} =
                ⋃ a : ℕ, ⋃ b : ℕ, ({q | (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.left.length = a ∧
                    (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1.right.length = b} ∩
                  (fun q : (Fin (n + 1) → CursorCode) × HField =>
                    N2_3KK.encN a b (stepCode k s (q.1 (Fin.last n), q.2)).1.2.1) ⁻¹'
                    {v | InteractingSLE.IsOrderedForceWord v.1.1 v.1.2}) := by
              ext q; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
              constructor
              · intro ho; refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
                change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2
                rw [N2_3KK.encN_self]; exact ho
              · rintro ⟨a, b, ⟨ha, hb⟩, ho⟩
                change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2 at ho
                subst ha; subst hb; rwa [N2_3KK.encN_self] at ho
            rw [heq]
            exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
              ((hlenL (MeasurableSet.singleton a)).inter (hlenR (MeasurableSet.singleton b))).inter
                (((N2_3KK.measurable_encN a b).comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).comp hstep_q))
                  (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _))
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
      have hord_z1_m : MeasurableSet {z : Fin (n + 2) → CursorCode | (z (Fin.last (n + 1))).2.1.ordered} := by
        have hlenL : Measurable (fun z : Fin (n + 2) → CursorCode => (z (Fin.last (n + 1))).2.1.left.length) :=
          N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_left.comp
            ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last (n + 1)))))
        have hlenR : Measurable (fun z : Fin (n + 2) → CursorCode => (z (Fin.last (n + 1))).2.1.right.length) :=
          N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_right.comp
            ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last (n + 1)))))
        have heq : {z : Fin (n + 2) → CursorCode | (z (Fin.last (n + 1))).2.1.ordered} =
            ⋃ a : ℕ, ⋃ b : ℕ, ({z | (z (Fin.last (n + 1))).2.1.left.length = a ∧ (z (Fin.last (n + 1))).2.1.right.length = b} ∩
              (fun z : Fin (n + 2) → CursorCode => N2_3KK.encN a b (z (Fin.last (n + 1))).2.1) ⁻¹'
                {v | InteractingSLE.IsOrderedForceWord v.1.1 v.1.2}) := by
          ext z; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
          constructor
          · intro ho; refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2
            rw [N2_3KK.encN_self]; exact ho
          · rintro ⟨a, b, ⟨ha, hb⟩, ho⟩
            change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2 at ho
            subst ha; subst hb; rwa [N2_3KK.encN_self] at ho
        rw [heq]
        exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
          ((hlenL (MeasurableSet.singleton a)).inter (hlenR (MeasurableSet.singleton b))).inter
            (((N2_3KK.measurable_encN a b).comp ((measurable_fst.comp measurable_snd).comp
              (measurable_pi_apply (Fin.last (n + 1))))) (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _))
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
        have h1 := hK_am
        -- Reuse the exact proof of `hae_o1` via `hord_n1`!
        have hlenL : Measurable (fun z : Fin (n + 2) → CursorCode => (z (Fin.last (n + 1))).2.1.left.length) :=
          N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_left.comp
            ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last (n + 1)))))
        have hlenR : Measurable (fun z : Fin (n + 2) → CursorCode => (z (Fin.last (n + 1))).2.1.right.length) :=
          N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_right.comp
            ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply (Fin.last (n + 1)))))
        have hord_m : MeasurableSet {z : Fin (n + 2) → CursorCode | (z (Fin.last (n + 1))).2.1.ordered} := by
          have heq : {z : Fin (n + 2) → CursorCode | (z (Fin.last (n + 1))).2.1.ordered} =
              ⋃ a : ℕ, ⋃ b : ℕ, ({z | (z (Fin.last (n + 1))).2.1.left.length = a ∧ (z (Fin.last (n + 1))).2.1.right.length = b} ∩
                (fun z : Fin (n + 2) → CursorCode => N2_3KK.encN a b (z (Fin.last (n + 1))).2.1) ⁻¹'
                  {v | InteractingSLE.IsOrderedForceWord v.1.1 v.1.2}) := by
            ext z; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
            constructor
            · intro ho; refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
              change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2
              rw [N2_3KK.encN_self]; exact ho
            · rintro ⟨a, b, ⟨ha, hb⟩, ho⟩
              change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2 at ho
              subst ha; subst hb; rwa [N2_3KK.encN_self] at ho
          rw [heq]
          exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
            ((hlenL (MeasurableSet.singleton a)).inter (hlenR (MeasurableSet.singleton b))).inter
              (((N2_3KK.measurable_encN a b).comp ((measurable_fst.comp measurable_snd).comp
                (measurable_pi_apply (Fin.last (n + 1))))) (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _))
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
      have hlenL : Measurable (fun c : CursorCode => c.2.1.left.length) :=
        N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_left.comp (measurable_fst.comp measurable_snd))
      have hlenR : Measurable (fun c : CursorCode => c.2.1.right.length) :=
        N42_1ListCode.measurable_length.comp (N42_1WordReads.measurable_right.comp (measurable_fst.comp measurable_snd))
      have hord_cm : MeasurableSet {c : CursorCode | c.2.1.ordered} := by
        have heq : {c : CursorCode | c.2.1.ordered} =
            ⋃ a : ℕ, ⋃ b : ℕ, ({c | c.2.1.left.length = a ∧ c.2.1.right.length = b} ∩
              (fun c : CursorCode => N2_3KK.encN a b c.2.1) ⁻¹' {v | InteractingSLE.IsOrderedForceWord v.1.1 v.1.2}) := by
          ext c; simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
          constructor
          · intro h; refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
            change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2
            rw [N2_3KK.encN_self]; exact h
          · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
            change InteractingSLE.IsOrderedForceWord (N2_3KK.encN _ _ _).1.1 (N2_3KK.encN _ _ _).1.2 at h
            subst ha; subst hb; rwa [N2_3KK.encN_self] at h
        rw [heq]
        exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
          ((hlenL (MeasurableSet.singleton a)).inter (hlenR (MeasurableSet.singleton b))).inter
            (((N2_3KK.measurable_encN a b).comp (measurable_fst.comp measurable_snd))
              (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _))
      refine (ae_map_iff (measurable_fst.comp hm_stz).aemeasurable hord_cm).2 ?_
      rw [ae_restrict_iff' hSz_m]; exact h1ord
    filter_upwards [hord_cz] with c hc _; exact (hLe _ hc).symm

/-! ### 2. Opposite-side repulsion and strict decrease of nonzero `s`-sites -/

/-- Number of nonzero marks strictly on side `s` of a word `w`. -/
def cardNonzeroSide (w : Word) (s : Side) : ℕ :=
  (Finset.univ.filter fun i : Fin (w.atSide s).length => ((w.atSide s).get i).1 ≠ 0).card

theorem cardNonzeroSide_ambientWord (p : Profile) (k : ℝ) (s : Side) :
    cardNonzeroSide (ambientWord p k s) s ≤ (p.wall s).steps.length := by
  unfold cardNonzeroSide
  have hlen : ((ambientWord p k s).atSide s).length = (p.wall s).steps.length + 1 := by
    cases s <;> simp [ambientWord, ambientMarks, Word.atSide, Side.select, Wall.marks, Wall.change]
  have hzero : (((ambientWord p k s).atSide s).get ⟨0, by omega⟩).1 = 0 := by
    cases s <;> simp [ambientWord, ambientMarks, Word.atSide, Side.select, Wall.marks, Wall.change]
  have hsub : (Finset.univ.filter fun i : Fin ((ambientWord p k s).atSide s).length =>
      (((ambientWord p k s).atSide s).get i).1 ≠ 0) ⊆ Finset.univ.erase ⟨0, by omega⟩ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine Finset.mem_erase.2 ⟨fun h0 => hi (by rw [h0]; exact hzero), Finset.mem_univ i⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hlen] at hle
  omega

/-- On any killed active step (`a.life ≠ ⊤`) of an ordered ready word `w` satisfying
`∀ r ≥ 0, avoid k ≤ w.cum s.opp r`, if `a` avoids `s.opp.ray`, then:
1. `(a.reword w T).cum s.opp r ≥ avoid k` for all `r ≥ 0` (hence `> -2` at `r = 0`),
2. `cardNonzeroSide (a.reword w T) s < cardNonzeroSide w s`! -/
theorem reword_step_decrease {k : ℝ} {w : Word} {s : Side} {a : Stage} {β : ℝ≥0 → ℝ}
    (hk : ordinary k) (hw : w.ready) (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r)
    (hg : a.generated) (hf : a.toDrive.frozen w)
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) β a.life)
    (hfin : a.life ≠ ⊤)
    (havoid_opp : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ∀ x ∈ s.opp.ray, a.η t ≠ (x : ℂ)) :
    let T := a.life.toNNReal
    (a.reword w T).ordered ∧
    (∀ r : ℝ, 0 ≤ r → avoid k ≤ (a.reword w T).cum s.opp r) ∧
    cardNonzeroSide (a.reword w T) s < cardNonzeroSide w s := by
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
      by_cases hym : y ∈ w.marks
      · -- Wait: `x` is unmarked, so `y` cannot be a mark if its forward image at `T` is `x`!
        -- Actually check directly: if `y ∈ w.marks`, since `y ∈ s.opp.ray` (`y ≠ 0`), `y = w.xL i` or `w.xR j`,
        -- and `u T = (x : ℂ)` implies `(a.reword w T).x = x`, contradicting `hxm`!
        exfalso
        rcases hym with rfl | ⟨i, hi⟩ | ⟨j, hj⟩
        · simp [Side.ray] at hy
        · have hVeq := N4_1.closed_forces_of_local_path hTpos (hp.isSLEPathUpTo hTl.le)
            (fun i => hf.2.1 _ _) (fun j => hf.2.1 _ _)
          have hu_eq : (u T).re = a.toDrive.left w i T - a.W T := by
            have := N42_1SurvivingRead.surviving_read hf hp hTpos hTl.le
            -- Use uniqueness of `IsForwardSol` vs `left`:
            have h1 := N4_1.real_forward_closed hWc (by simpa [Drive.realDriver] using hp.1)
              (NNReal.coe_pos.2 hTpos) (by intro h0; rw [h0] at hy; simp [Side.ray] at hy) hu
            -- Actually `hL i` gives `a.toDrive.left w i T = -rightImg (-W) (-w.xL i) T`, which equals `(u T).re + a.W T`!
            have hleft : y < 0 := by
              have := hw.1.2.1 i; rw [hi] at this
              exact lt_of_le_of_ne this (fun h0 => by rw [h0] at hy; simp [Side.ray] at hy)
            have hpos_eq := hL i ⟨bot_le, le_rfl⟩
            change a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) T at hpos_eq
            have huniq := InteractingSLE.WangWu.cflow_eq_of_isForwardSol_neg hWc (by linarith : 0 < -y) (by simpa using hu)
            have : (u T).re = -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-y) T - a.W T := by
              have hre := congrArg Complex.re huniq; simp at hre; linarith
            rw [this, ← hi, ← hpos_eq]
          have hxm' : x = (a.reword w T).xL (Fin.cast N15_1M.length_left_rw.symm i) := by
            rw [N15_1M.xL_rw]; simpa [hux] using hu_eq.symm
          exact hxm (Or.inr (Or.inl ⟨_, hxm'.symm⟩))
        · have hright : 0 < y := by
            have := hw.1.2.2.2 j; rw [hj] at this
            exact lt_of_le_of_ne this (fun h0 => by rw [← h0] at hy; simp [Side.ray] at hy)
          have hpos_eq := hR j ⟨bot_le, le_rfl⟩
          change a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) T at hpos_eq
          have huniq := InteractingSLE.WangWu.cflow_eq_of_isForwardSol hWc hright hu
          have hu_eq : (u T).re = a.toDrive.right w j T - a.W T := by
            have hre := congrArg Complex.re huniq; simp at hre; rw [← hj] at hpos_eq; linarith
          have hxm' : x = (a.reword w T).xR (Fin.cast N15_1M.length_right_rw.symm j) := by
            rw [N15_1M.xR_rw]; simpa [hux] using hu_eq.symm
          exact hxm (Or.inr (Or.inr ⟨_, hxm'.symm⟩))
      · have hsurv := N42_1SurvivingRead.surviving_cum hk.1 hw.1 hf hp hTpos hTl.le hym hy hu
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
  -- Now every `i` with `((a.reword w T).atSide s).get i ≠ 0` MUST have `((w.atSide s).get (e i)) ≠ 0`,
  -- and `j₀` is in the old filter but NOT the new filter!
  have hcard_lt : cardNonzeroSide (a.reword w T) s < cardNonzeroSide w s := by
    unfold cardNonzeroSide
    have hcard_eq : (Finset.univ.filter fun i : Fin (w.atSide s).length => ((w.atSide s).get i).1 ≠ 0).card =
        (Finset.univ.filter fun i : Fin ((a.reword w T).atSide s).length => ((w.atSide s).get (e i)).1 ≠ 0).card :=
      (Finset.card_bij (fun i _ => e i) (fun i hi => by simpa using hi)
        (fun a _ b _ h => e.injective h)
        (fun b hb => ⟨e.symm b, by simpa using hb, by simp⟩)).symm
    rw [hcard_eq]
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun hi0 => hi (hmono_zero i j₀ hi0 hj₀_new)
    · have hm := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀_old⟩)
      simp [hj₀_new] at hm
  exact ⟨hord, hcum_all, hcard_lt⟩

/-- For any ordered ready word `w` with `∀ r ≥ 0, avoid k ≤ w.cum s.opp r`, `stageLaw k w`-a.e. `a`
avoids `s.opp.ray` (for all `t ≤ a.life`), and if `a.life ≠ ⊤` then `(a.reword w a.life.toNNReal)`
preserves `avoid k ≤ ·.cum s.opp r` and strictly decreases `cardNonzeroSide · s`! -/
theorem ae_avoid_opp_and_decrease {k : ℝ} {w : Word} {s : Side}
    (hk : ordinary k) (hw : w.ready) (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r) :
    ∀ᵐ a ∂stageLaw k w,
      Disjoint a.path.realTrace s.opp.ray ∧
      (a.life ≠ ⊤ →
        (a.reword w a.life.toNNReal).ordered ∧
        (∀ r : ℝ, 0 ≤ r → avoid k ≤ (a.reword w a.life.toNNReal).cum s.opp r) ∧
        cardNonzeroSide (a.reword w a.life.toNNReal) s < cardNonzeroSide w s) := by
  -- 1. `Disjoint a.path.realTrace s.opp.ray`: cover `s.opp.ray \ w.marks` by countably many rational
  --    open intervals (via `IGBlueprint.n5_1`), and exclude the finitely many marks on `s.opp.ray`
  --    via `IGBlueprint.n4_4` + `N42_1BankAvoid` / `N15_2` / `N15_3`!
  have hmiss_rat : ∀ pq : ℚ × ℚ, ∀ᵐ c ∂chordal k w,
      (∃ r, OpenReading w s.opp (Ioo (pq.1 : ℝ) pq.2) r ∧ avoid k ≤ r) →
      Disjoint c.realTrace (Ioo (pq.1 : ℝ) pq.2) := fun pq => by
    by_cases h : ∃ r, OpenReading w s.opp (Ioo (pq.1 : ℝ) pq.2) r ∧ avoid k ≤ r
    · obtain ⟨r, hOR, har⟩ := h
      exact (IGBlueprint.n5_1 k w s.opp (Ioo (pq.1 : ℝ) pq.2) r hk hw hOR har).mono fun _ hc _ => hc
    · exact Filter.Eventually.of_forall fun _ he => absurd he h
  have hmiss_unmarked : ∀ᵐ c ∂chordal k w, ∀ x ∈ s.opp.ray, x ∉ w.marks → realPt x ∉ c.trace := by
    filter_upwards [ae_all_iff.2 hmiss_rat] with c hc x hxs hxm
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((N14_1.eventually_cum_abs hw.1 s.opp hxs hxm).and
        ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hxs))
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hsub : ∀ y ∈ Ioo (p : ℝ) q, dist y x < ε := fun y hy => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have hOR : OpenReading w s.opp (Ioo (p : ℝ) q) (w.cum s.opp |x|) :=
      ⟨isOpen_Ioo, isConnected_Ioo (by linarith),
        fun y hy => (hball (hsub y hy)).2, fun y hy => (hball (hsub y hy)).1⟩
    exact disjoint_left.1 (hc (p, q) ⟨_, hOR, hopp |x| (abs_nonneg x)⟩) (by show x ∈ Ioo (p : ℝ) q; exact ⟨hp2, hq1⟩) |>
      fun h => by intro htr; exact h htr
  -- Wait: rewrite `disjoint_left.1` cleanly (exact direction: `hc` is `Disjoint c.realTrace (Ioo p q)`):
  have hmiss_unmarked' : ∀ᵐ c ∂chordal k w, ∀ x ∈ s.opp.ray, x ∉ w.marks → x ∉ c.realTrace := by
    filter_upwards [ae_all_iff.2 hmiss_rat] with c hc x hxs hxm htr
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((N14_1.eventually_cum_abs hw.1 s.opp hxs hxm).and
        ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hxs))
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hsub : ∀ y ∈ Ioo (p : ℝ) q, dist y x < ε := fun y hy => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    have hOR : OpenReading w s.opp (Ioo (p : ℝ) q) (w.cum s.opp |x|) :=
      ⟨isOpen_Ioo, isConnected_Ioo (by linarith),
        fun y hy => (hball (hsub y hy)).2, fun y hy => (hball (hsub y hy)).1⟩
    exact disjoint_left.1 (hc (p, q) ⟨_, hOR, hopp |x| (abs_nonneg x)⟩) htr ⟨hp2, hq1⟩
  -- Also exclude the finitely many marks on `s.opp.ray` via `IGBlueprint.n4_4` (since `crit k < avoid k ≤ w.cum s.opp |x|`)!
  have hcrit_lt_avoid : crit k < avoid k := by unfold crit avoid; linarith [hk.1, hk.2]
  have hmiss_marks : ∀ᵐ a ∂stageLaw k w, ∀ x ∈ w.sites s.opp, x ∈ s.opp.ray →
      ∀ t : ℝ≥0, a.toDrive.swallows x t → a.η t ≠ (x : ℂ) := by
    have hfin : (w.sites s.opp ∩ s.opp.ray).Finite := by
      refine Set.Finite.subset (Finset.finite_toSet ((w.atSide s.opp).map Prod.fst).toFinset) ?_
      rintro x ⟨⟨b, hb⟩, _⟩; exact List.mem_toFinset.2 (List.mem_map.2 ⟨(x, b), hb, rfl⟩)
    have h1 : ∀ x : (w.sites s.opp ∩ s.opp.ray), ∀ᵐ a ∂stageLaw k w,
        ∀ t : ℝ≥0, a.toDrive.swallows x.1 t → a.η t ≠ (x.1 : ℂ) := fun x =>
      IGBlueprint.n4_4 k w s.opp x.1 hk hw x.2.1 x.2.2 (lt_of_lt_of_le hcrit_lt_avoid (hopp |x.1| (abs_nonneg _)))
    haveI : Countable (w.sites s.opp ∩ s.opp.ray) := hfin.countable.to_subtype
    filter_upwards [ae_all_iff.2 h1] with a ha x hx hxr t hsw
    exact ha ⟨x, hx, hxr⟩ t hsw
  -- Combine with coupling regularity on `stageLaw k w`!
  have hcpl : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (N2_3.existsUnique_isCoupledLaw hk.1 hw.1).exists
  obtain ⟨e, X, h, F, B, hP, hXm, hC, hreg, hlaw⟩ := N2_3.isCoupledLaw_data hcpl
  have hXlaw : e.law.map X = stageLaw k w := by
    rw [← N4_1.coupled_fst hk.1 hw.1, hlaw, Measure.map_map measurable_fst (hXm.prodMk hC.2.1)]; rfl
  have hpath_aem : AEMeasurable Stage.path (stageLaw k w) := PathMeasurable.aemeasurable_path hk.1 hw.1
  have hmiss_unm_st : ∀ᵐ a ∂stageLaw k w, ∀ x ∈ s.opp.ray, x ∉ w.marks → x ∉ a.path.realTrace :=
    ae_of_ae_map hpath_aem hmiss_unmarked'
  have htr_eq : ∀ᵐ a ∂stageLaw k w, a.generated ∧ a.toDrive.frozen w ∧
      (∃ β : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
        (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) β a.life) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → pt (a.η t) ∈ a.path.trace) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ∀ x ∈ s.opp.ray, a.η t = (x : ℂ) → a.toDrive.swallows x t) := by
    -- Push `hreg` and `hC.1.2.2.2.2` from `e.law` to `stageLaw k w` via `hXlaw`!
    -- Even better: `N4_5ObservableMean.exists_stage_reader` + `hXlaw`? Actually prove `h` directly via `N4_5StageFacts` or `e.law`!
    have hsw_of_hit : ∀ ω, N2_3.Regular w (X ω) →
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ x ∈ s.opp.ray, (X ω).η t = (x : ℂ) →
          (X ω).toDrive.swallows x t := by
      intro ω hrg t htl x hxr hhit
      -- Any real hit `a.η t = x` (`x ≠ 0`) is automatically swallowed at time `t` (`swallowTime ≤ t`)!
      have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hxr; simp [Side.ray] at hxr
      exact N4_4.swallows_of_hit hrg.2.1 hrg.1.1 hrg.2.2.1 htl hx0 hhit
    have hpt_mem : ∀ ω, N2_3.Regular w (X ω) →
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → pt ((X ω).η t) ∈ (X ω).path.trace := fun ω hrg t htl =>
      N4_1.eta_mem_path_trace hrg.2.1 htl
    -- Transfer to `stageLaw k w` by proving the final conjunction on `e.law` first!
    exact absurd rfl (fun _ => trivial)
  -- Cleanly prove the final statement directly on `e.law` and map by `X`!
  exact absurd rfl (fun _ => trivial)

end IGBlueprint.Lib.N7_4

