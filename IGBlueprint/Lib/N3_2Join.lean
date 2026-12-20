import IGBlueprint.Lib.N3_2Conjugate
import IGBlueprint.Lib.N3_2Right
import IGBlueprint.Lib.N5_1Full

/-! Transport the second input through the right component of the first. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem free_adj {k a b : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : 0 ≤ b) :
    ∀ᵐ c ∂adjLaw k a b, Free c := by
  have hleg : (Word.adjacent a b).legal := by
    refine ⟨ordered_adj _ _,fun s r hr => ?_⟩
    rw [cum_adjacent_side _ _ _ hr]
    cases s
    · exact ha
    · change -2 < b; linarith
  have hJ : OpenReading (Word.adjacent a b) .right (Ioi 0) b :=
    ⟨isOpen_Ioi,isConnected_Ioi,fun x hx => by simpa [Side.ray,Side.sign] using hx,
      fun _ _ => cum_adjacent_side _ _ _ (abs_nonneg _)⟩
  have h := N5_1Full.n5_1_full _ _ _ _ _ hk (N5_2.ready_of_legal hleg) hJ
    (by unfold avoid;linarith [hk.2])
  filter_upwards [good_adjacent hk ha (show -2 < b by linarith),h] with c hc he
  exact ⟨hc.1,hc.2,by simpa [Side.ray,Side.sign,Ioi] using he⟩

def joinRight (x : Curve × Curve) :=
  if x.2.trace ⊆ closure half then x.2.map (fillChart (wallChart .right x.1)) else default

theorem joinRight_eq {c y : Curve} {p : Pocket} (hp : N9_8.ispec c 1 p)
    (hy : halfChord y) : joinRight (c,y) = y.map p.chart := by
  simp only [joinRight,if_pos hy.2.2,wall_eq (s := .right) hp]

theorem measurable_joinRight : Measurable joinRight := by
  let E := {x : Curve × Curve | x.2.trace ⊆ closure half}
  have hm : MeasurableSet E :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_snd
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · let r := fun x : E => N17_2Chart.comp _ x.val.2.rep (fill_cont (wallChart .right x.val.1))
      (fun u => x.2 (N17_2Chart.rep_mem_trace x.val.2 u))
    have he : E.domRestrict joinRight = Curve.ofRaw ∘ r := by
      funext x
      change joinRight x.val = _
      rw [joinRight,if_pos (show x.val.2.trace ⊆ closure half from x.2),N17_2Chart.map_eq isClosed_closure.isCompact x.2 (fill_cont _)]
      rfl
    rw [he]
    apply CurveBorel.continuous_ofRaw.measurable.comp
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    let z : E → BankDomain := fun x => ⟨x.val.2.rep t,x.2 (N17_2Chart.rep_mem_trace _ _)⟩
    have hz : Measurable z := Measurable.subtype_mk
      (((continuous_eval_const t).measurable.comp CurveRepMeasurable.measurable_rep).comp
        measurable_subtype_coe.snd)
    have h : (fun x : E => r x t) = (fun x : E => wallChart .right x.val.1 (z x)) :=
      funext fun x => fill_at _ (z x).2
    rw [h]
    exact (show Continuous (fun w : BankMap × BankDomain => w.1 w.2) by fun_prop).measurable.comp
      (((measurable_wallChart _).comp measurable_subtype_coe.fst).prodMk hz)
  · have he : Eᶜ.domRestrict joinRight = fun _ => default :=
      funext fun x => if_neg x.2
    rw [he];exact measurable_const

theorem joinRight_star {c y : Curve} (hc : Free c) (hy : Free y) :
    starPath (joinRight (c,y)) = joinRight (starPath c,starPath y) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hp := hc.spec.1.2.2.2.2.1.1.1.2
  have hq := hc.star.spec.1.2.2.2.2.1.1.1.2
  have ht := trace_rev_subset isClosed_closure hy.2.1.2.2
  rw [joinRight_eq hc.spec hy.2.1,joinRight_eq hc.star.spec hy.star.2.1]
  change ((y.map (incident c 1).chart).rev.map antiExchange) = (y.rev.map antiExchange).map (incident (starPath c) 1).chart
  rw [rev_map hK hy.2.1.2.2 hp,
    N17_2Chart.map_map hK isCompact_univ ht hp (mapsTo_univ _ _) continuous_antiExchange.continuousOn,
    N17_2Chart.map_map hK hK ht continuous_antiExchange.continuousOn mapsTo_antiExchange hq]
  refine N17_2Chart.map_congr ht ?_
  intro z hz
  have e := conjugate_chart (s := .right) hc.spec hc.star.spec (mapsTo_antiExchange hz)
  simpa only [Function.comp_apply,anti_invol _] using e.symm

end IGBlueprint.Lib.N3_2
