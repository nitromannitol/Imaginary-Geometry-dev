import IGBlueprint.Lib.N3_2Conjugate
import IGBlueprint.Lib.N3_2Join
import IGBlueprint.Lib.N14_1Between

/-!
# Node 7.4, Module 0 (board draft): Published-base left-free pocket and transport helpers

Self-contained base module depending ONLY on published `github/main` (`N3_2`, `N14_1`, `N6_3`).
Provides `legal_adjacent`, `FreeLeft` (left-side analogue of `N3_2.Free`), `joinLeft` (left-side
analogue of `N3_2.joinRight`), and `measurable_map_exchange` so the entire `N7_4*` stack has
zero cross-lane dependency on unmerged `N15_5*` modules.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem legal_adjacent {a b : ℝ} (ha : -2 < a) (hb : -2 < b) : (Word.adjacent a b).legal := by
  refine ⟨ordered_adj a b, fun s t ht => ?_⟩
  rw [cum_adjacent_side _ _ _ ht]
  cases s
  · exact ha
  · exact hb

/-! ### Left-free chords and their incident pocket at `-1` -/

def FreeLeft (c : Curve) : Prop :=
  c.Simple ∧ halfChord c ∧ Disjoint c.realTrace Side.left.ray

theorem FreeLeft.spec {c : Curve} (hc : FreeLeft c) : N9_8.ispec c (-1) (incident c (-1)) :=
  N9_8.incident_spec (N6_6Pocket.exists_ispec hc.1 hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2
    (fun h => Set.disjoint_left.1 hc.2.2 h (by norm_num [Side.ray, Side.sign])))

theorem FreeLeft.side_eq {c : Curve} (hc : FreeLeft c) : (incident c (-1)).side = .left :=
  N9_8.side_left hc.spec

theorem FreeLeft.incident_base {c : Curve} (hc : FreeLeft c) :
    (incident c (-1)).ofChord c ∧ (incident c (-1)).base = Side.left.physicalRay := by
  have hp := hc.spec.1
  have hs := hc.side_eq
  refine ⟨hp, Subset.antisymm (hs ▸ hp.2.2.2.2.2.1) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact whole_base hp (hs ▸ hc.2.2) x (hs ▸ hx)

theorem FreeLeft.first_last {c : Curve} (hc : FreeLeft c) :
    (incident c (-1)).first = 0 ∧ (incident c (-1)).last = 1 :=
  N14_1.first_last hc.1 hc.2.1.1 hc.2.1.2.1 hc.spec.1 (hc.side_eq ▸ hc.2.2)

theorem FreeLeft.ends {c : Curve} (hc : FreeLeft c) :
    (incident c (-1)).entry = pt 0 ∧ (incident c (-1)).exit = pole :=
  free_ends hc.2.2 hc.1 hc.2.1 hc.spec.1 hc.side_eq

theorem FreeLeft.bank_right {c : Curve} (hc : FreeLeft c) :
    bank (incident c (-1)).chart .right = c.openTrace := by
  have hp := hc.spec.1
  have hs := hc.side_eq
  obtain ⟨hf, hl⟩ := hc.first_last
  have h1 := hp.2.2.2.2.2.2.2.1
  rw [hs] at h1
  simpa [Side.opp, Pocket.arc, hf, hl, N1_1.part_zero_one] using h1

/-! ### Measurable left-component transport and exchange map -/

def joinLeft (x : Curve × Curve) : Curve :=
  if x.2.trace ⊆ closure half then x.2.map (fillChart (wallChart .left x.1)) else default

theorem joinLeft_eq {c y : Curve} {p : Pocket} (hp : N9_8.ispec c (-1) p)
    (hy : y.trace ⊆ closure half) : joinLeft (c, y) = y.map p.chart := by
  simp only [joinLeft, if_pos hy, wall_eq (s := .left) hp]

theorem measurable_joinLeft : Measurable joinLeft := by
  let E := {x : Curve × Curve | x.2.trace ⊆ closure half}
  have hm : MeasurableSet E :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_snd
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · let r := fun x : E => N17_2Chart.comp _ x.val.2.rep (fill_cont (wallChart .left x.val.1))
      (fun u => x.2 (N17_2Chart.rep_mem_trace x.val.2 u))
    have he : E.domRestrict joinLeft = Curve.ofRaw ∘ r := by
      funext x
      change joinLeft x.val = _
      rw [joinLeft, if_pos (show x.val.2.trace ⊆ closure half from x.2),
        N17_2Chart.map_eq isClosed_closure.isCompact x.2 (fill_cont _)]
      rfl
    rw [he]
    apply CurveBorel.continuous_ofRaw.measurable.comp
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    let z : E → BankDomain := fun x => ⟨x.val.2.rep t, x.2 (N17_2Chart.rep_mem_trace _ _)⟩
    have hz : Measurable z := Measurable.subtype_mk
      (((continuous_eval_const t).measurable.comp CurveRepMeasurable.measurable_rep).comp
        measurable_subtype_coe.snd)
    have h : (fun x : E => r x t) = (fun x : E => wallChart .left x.val.1 (z x)) :=
      funext fun x => fill_at _ (z x).2
    rw [h]
    exact (show Continuous (fun w : BankMap × BankDomain => w.1 w.2) by fun_prop).measurable.comp
      (((measurable_wallChart .left).comp measurable_subtype_coe.fst).prodMk hz)
  · have he : Eᶜ.domRestrict joinLeft = fun _ => default :=
      funext fun x => if_neg x.2
    rw [he]
    exact measurable_const

theorem measurable_map_exchange : Measurable (fun c : Curve => c.map exchange) := by
  rw [N1_1.map_eq_cmap' N6_3.iso_exchange]
  exact N1_1.measurable_cmap N6_3.iso_exchange

/-! ### Elementary curve-reversal and `frontier half` helpers -/

theorem rev_rev_curve (c : Curve) : c.rev.rev = c := by
  rw [N17_2Rev.rev_eq c, N17_2Rev.rev_ofRaw]
  have h : N17_2Rev.revRaw (N17_2Rev.revRaw c.rep) = c.rep := by
    ext u
    change c.rep (unitInterval.symm (unitInterval.symm u)) = c.rep u
    rw [unitInterval.symm_symm]
  rw [h, N17_2Chart.ofRaw_rep]

theorem start_rev_curve (c : Curve) : c.rev.start = c.finish := by
  rw [N17_2Rev.rev_eq, N4_3Rep.start_ofRaw]
  change c.rep (unitInterval.symm 0) = c.finish
  rw [unitInterval.symm_zero, N7_1C.rep_one]; rfl

theorem finish_rev_curve (c : Curve) : c.rev.finish = c.start := by
  rw [N17_2Rev.rev_eq, N4_3Rep.finish_ofRaw]
  change c.rep (unitInterval.symm 1) = c.start
  rw [unitInterval.symm_one, N7_1C.rep_zero]; rfl

theorem simple_rev_curve {c : Curve} (hc : c.Simple) : c.rev.Simple := by
  rw [N17_2Rev.rev_eq]
  refine N4_5B.simple_ofRaw fun a b hab => ?_
  have h1 : unitInterval.symm a = unitInterval.symm b := N7_1C.injective_rep hc hab
  have h2 := congrArg unitInterval.symm h1
  simpa only [unitInterval.symm_symm] using h2

theorem openTrace_rev_curve {c : Curve} (hc : c.Simple) : c.rev.openTrace = c.openTrace := by
  have hinj_rev : Function.Injective (N17_2Rev.revRaw c.rep) := fun a b hab => by
    have h1 : unitInterval.symm a = unitInterval.symm b := N7_1C.injective_rep hc hab
    simpa only [unitInterval.symm_symm] using congrArg unitInterval.symm h1
  rw [N17_2Rev.rev_eq, N4_5B.openTrace_ofRaw hinj_rev]
  conv_rhs => rw [← N17_2Chart.ofRaw_rep c]
  rw [N4_5B.openTrace_ofRaw (N7_1C.injective_rep hc)]
  ext z; simp only [mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨unitInterval.symm u, ⟨?_, ?_⟩, rfl⟩
    · show (0 : ℝ) < 1 - (u : ℝ); linarith
    · show (1 : ℝ) - (u : ℝ) < 1; linarith
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨unitInterval.symm u, ⟨?_, ?_⟩, ?_⟩
    · show (0 : ℝ) < 1 - (u : ℝ); linarith
    · show (1 : ℝ) - (u : ℝ) < 1; linarith
    · change c.rep (unitInterval.symm (unitInterval.symm u)) = c.rep u
      rw [unitInterval.symm_symm]

theorem frontier_half_eq : frontier half = closure half \ half :=
  (OnePoint.isOpenMap_coe _ N1_1.isOpen_H).frontier_eq

end IGBlueprint.Lib.N7_4
