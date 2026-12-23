import IGBlueprint.Lib.N47_4FinVCan

/-!
# Node 47.4: a run which starts anew at a tip, and the run which goes on

`Tw f L x y`: the state `x` of the new run and the state `y` of the old run agree in the chart `f` of the tip. `Tw.flow`: this stays true for an
active step with the same test, if it ends at an interior tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin

variable {k : ℝ} {f : SphereMap} {L : WordLog} {x y : Outward} {b b' : Steps} {u v : BoundaryPlan} {g g' : HField}

/-- The two states agree in the chart `f`. -/
structure Tw (k : ℝ) (f : SphereMap) (L : WordLog) (x y : Outward) : Prop where
  dx : x.state.done = false
  dy : y.state.done = false
  ch : y.state.chart = f ∘ x.state.chart
  fl : y.state.h = x.state.h
  ox : x.state.w.ordered
  oy : y.state.w.ordered
  cu : ∀ θ s r, 0 ≤ r → (x.state.turn k θ).cum s r = (y.state.turn k θ).cum s r
  lg : ∀ z, mv y.log z = mv L (mv x.log z)
  idx : y.index = 1 + x.index
  past : f '' x.state.past.trace ⊆ y.state.past.trace

/-- The last letter of the log was stopped inside. -/
def Stp (x : Outward) : Prop := ∃ e, x.log.getLast? = some e ∧ 0 < e.duration ∧ e.active.isSome ∧ e.naturalEnd = false

theorem Tw.runs (h : Tw k f L x y) (θ : ℝ) : x.state.runs k θ ↔ y.state.runs k θ := by
  unfold SwitchState.runs
  rw [N42_1Fin.ready_iff, N42_1Fin.ready_iff]
  have o1 : (x.state.turn k θ).ordered := turnW_ordered h.ox _
  have o2 : (y.state.turn k θ).ordered := turnW_ordered h.oy _
  constructor
  · exact fun h1 => ⟨h.dy, o2, fun s => h.cu θ s 0 le_rfl ▸ h1.2.2 s⟩
  · exact fun h1 => ⟨h.dx, o1, fun s => (h.cu θ s 0 le_rfl).symm ▸ h1.2.2 s⟩

/-- **An active step with the same test.** -/
theorem Tw.flow (hk : 0 < k) (h : Tw k f L x y) {i j : BoundaryTurn} (hij : i.θ = j.θ) (hx : St k b u x) (hy : St k b' v y)
    (hgx : Good k (x.state.turn k i.θ) (x.state.strand k i.θ)) (hgy : Good k (y.state.turn k j.θ) (y.state.strand k j.θ))
    (hcx : (x.state.turn k i.θ, (x.state.strand k i.θ, shift x.state.h (i.θ * chi k))) ∈ Can k)
    (hcy : (y.state.turn k j.θ, (y.state.strand k j.θ, shift y.state.h (j.θ * chi k))) ∈ Can k)
    (ht : ∀ a b : Stage, a.η = b.η → i.test x.log a = j.test y.log b)
    (hs : Stp (x.flow k i)) : Tw k f L (x.flow k i) (y.flow k j) ∧ Stp (y.flow k j) ∧
      (x.flow k i).index = x.index + 1 := by
  obtain ⟨θ, tie, T, S⟩ := i
  obtain ⟨θ', tie', T', S'⟩ := j
  obtain rfl : θ = θ' := hij
  simp only at hgx hgy hcx hcy ht
  set i : BoundaryTurn := ⟨θ, tie, T, S⟩ with hi
  set j : BoundaryTurn := ⟨θ, tie', T', S'⟩ with hj
  set a := x.state.strand k θ with ha
  set a' := y.state.strand k θ with ha'
  have hra : Reg (x.state.turn k θ) a := hgx.ok.reg
  have hra' : Reg (y.state.turn k θ) a' := hgy.ok.reg
  have ox : (x.state.turn k θ).ordered := turnW_ordered h.ox _
  have oy : (y.state.turn k θ).ordered := turnW_ordered h.oy _
  rw [h.fl] at hcy
  have hS : N8_3Fin.Same a a' := can_same hk ox oy (h.cu θ) hra hra' hcx hcy
  have hd : a.toDrive.realDriver = a'.toDrive.realDriver := by unfold Drive.realDriver; rw [hS.2.2]
  have e1 : T x.log a = T' y.log a' := ht a a' hS.2.1
  have e2 : ftime y k j = ftime x k i := by
    show min (T' y.log a') a'.life = min (T x.log a) a.life
    rw [← e1, hS.1]
  -- the step ends before the end of the strand
  have hdec : decide (a.life ≤ T x.log a) = false ∧ 0 < ftime x k i := by
    obtain ⟨e, h1, h2, -, h3⟩ := hs
    have h4 : (x.flow k i).log.getLast? = some _ := List.getLast?_concat
    rw [h4, Option.some_inj] at h1
    subst h1
    exact ⟨h3, h2⟩
  have hlt : T x.log a < a.life := not_le.1 (of_decide_eq_false hdec.1)
  have hf : ftime x k i = T x.log a := min_eq_left hlt.le
  have hft : ftime x k i < ⊤ := by rw [hf]; exact hlt.trans_le le_top
  have hft' : ftime y k j < ⊤ := by rw [e2]; exact hft
  have hlt' : T' y.log a' < a'.life := by rw [← e1, ← hS.1]; exact hlt
  set t := (ftime x k i).toNNReal with htd
  have htc : (t : ℝ≥0∞) = ftime x k i := ENNReal.coe_toNNReal hft.ne
  have ht0 : 0 < t := ENNReal.coe_pos.1 (htc ▸ hdec.2)
  have htl : (t : ℝ≥0∞) ≤ a.life := htc ▸ min_le_right _ _
  have htl' : (t : ℝ≥0∞) ≤ a'.life := hS.1 ▸ htl
  have hz : a'.zipChart t = a.zipChart t := (N8_2Fin.zip_congr hS t).symm
  obtain ⟨W, hW, hDrv, -, -, -, hrw, hro⟩ := hra.alive ht0 htl
  obtain ⟨W', hW', -, -, -, -, hrw', hro'⟩ := hra'.alive ht0 htl'
  obtain rfl : W = W' := by rw [hW, hW', hd]
  have hgeox := (hx.live h.dx).1.geo
  have hgeoy := (hy.live h.dy).1.geo
  have hee : (x.flow k i).log = x.log ++ [⟨θ, some (cutStage a (ftime x k i)), none, ftime x k i, decide (a.life ≤ T x.log a), decide (T x.log a ≤ a.life)⟩] := by
    rw [flow_fin hft]
  have hee' : (y.flow k j).log = y.log ++ [⟨θ, some (cutStage a' (ftime y k j)), none, ftime y k j, decide (a'.life ≤ T' y.log a'), decide (T' y.log a' ≤ a'.life)⟩] := by
    rw [flow_fin hft']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [flow_fin hft]
  · rw [flow_fin hft']
  · rw [flow_fin hft, flow_fin hft', e2]
    show y.state.chart ∘ a'.zipChart t = f ∘ (x.state.chart ∘ a.zipChart t)
    rw [h.ch, hz]; rfl
  · rw [flow_fin hft, flow_fin hft', e2]
    show a'.active k y.state.h t = a.active k x.state.h t
    unfold Stage.active Stage.unzip
    rw [h.fl, hd]
  · rw [flow_fin hft]; exact hro ox
  · rw [flow_fin hft', e2]; exact hro' oy
  · intro φ s r hr
    rw [flow_fin hft, flow_fin hft', e2]
    show (turnW k (a.reword (x.state.turn k θ) t) (φ - θ)).cum s r = (turnW k (a'.reword (y.state.turn k θ) t) (φ - θ)).cum s r
    rw [turn_cum' _ _ s r hr, turn_cum' _ _ s r hr, hrw, hrw', (N8_2Fin.pushed_cum hDrv ox oy (h.cu θ) s r).1]
  · intro z
    rw [hee, hee', mv_append, mv_append, h.lg]
    refine congrArg (fun q => mv L (mv x.log q)) (Subtype.ext (OnePoint.coe_injective ?_))
    have hsing : ∀ ev : WordEvent, mv [ev] z = evMap ev z := fun _ => rfl
    rw [hsing, hsing]
    refine (evMap_flow hgy hft' (min_le_right _ _) z).trans (Eq.trans ?_ (evMap_flow hgx hft (min_le_right _ _) z).symm)
    rw [e2]
    exact congrFun hz _
  · rw [flow_fin hft, flow_fin hft']
    show (if T' y.log a' ≤ a'.life then y.index + 1 else y.index) = 1 + (if T x.log a ≤ a.life then x.index + 1 else x.index)
    rw [ite_eq_left hlt.le, ite_eq_left hlt'.le, h.idx, add_assoc]
  · rw [flow_fin hft, flow_fin hft', e2]
    show f '' (x.state.past.join ((a.segment t).map x.state.chart)).trace ⊆ (y.state.past.join ((a'.segment t).map y.state.chart)).trace
    rw [N42_4Fin.cut_past (N42_4Fin.Geo.inc hgeox) hra hgx.ok.pos htl, N42_4Fin.cut_past (N42_4Fin.Geo.inc hgeoy) hra' hgy.ok.pos htl',
      image_union]
    refine union_subset_union h.past ?_
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, by simp only; rw [h.ch, hS.2.1]; rfl⟩
  · refine ⟨⟨_, by rw [hee']; exact List.getLast?_concat, ?_, rfl, decide_eq_false (not_le.2 hlt')⟩, ?_⟩
    · show 0 < ftime y k j
      rw [e2]; exact hdec.2
    · rw [flow_fin hft]; exact ite_eq_left hlt.le

/-- The start of the new run. -/
theorem Tw.start (hk : 0 < k) {e : Outward} (hl : e.state.done = false) (ho : e.state.w.ordered) (hi : e.index = 1) (ht : e.state.past.finish = e.state.chart (pt 0)) :
    Tw k e.state.chart e.log (Outward.initial k (e.stepMean k) e.state.h) e := by
  have hw : (Outward.initial k (e.stepMean k) e.state.h).state.w = (turnW k e.state.w (-e.state.last)).atNewRoot k 0 := N47_2Fin.tipSteps_word hk _ _
  have hid : translate ((0 : ℝ) : ℂ) = id := N42_3Fin.translate_zero
  refine ⟨rfl, hl, ?_, ?_, ?_, ho, fun θ s r hr => ?_, fun z => rfl, by rw [hi]; rfl, ?_⟩
  · show _ = e.state.chart ∘ translate ((0 : ℝ) : ℂ)
    rw [hid]; rfl
  · show e.state.h = pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) e.state.h
    exact (N47_2FinTip.pull_zero _).symm
  · rw [hw]; exact root0_ordered
  · show (turnW k (Outward.initial k (e.stepMean k) e.state.h).state.w (θ - 0)).cum s r = (turnW k e.state.w (θ - e.state.last)).cum s r
    rw [hw, turn_cum' _ _ s r hr, turn_cum' _ _ s r hr, root0_cum hk (turnW_ordered ho _) s hr, turn_cum' _ _ s r hr]
    ring
  · rintro _ ⟨_, hz, rfl⟩
    have h1 : (Outward.initial k (e.stepMean k) e.state.h).state.past = Curve.const (realPt 0) := rfl
    rw [h1] at hz
    rw [N47_2Fin.Pie.const_eq hz]
    show e.state.chart (pt ((0 : ℝ) : ℂ)) ∈ _
    rw [Complex.ofReal_zero, ← ht]
    exact ⟨1, by simp, rfl⟩

end IGBlueprint.Lib.N47_4Fin
