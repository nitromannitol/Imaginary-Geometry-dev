import IGBlueprint.Lib.N69_3FinPnd
import IGBlueprint.Lib.N47_3FinRet
import IGBlueprint.Lib.N69_3FinRdr

/-!
# Node 69.3: the program holds the first pending angle at its end

`Hold p D F c`: the state `c` of the plan `planOf p D F`: before the end the pending tests of the path are the tests from the counter on; at the end the last angle
is the first letter of the pending program. **`hold_result`**: this holds at the end of a run.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (pendingTests)
open IGBlueprint.Lib.N69_1Fin (arcF)
open IGBlueprint.Lib.N47_3Fin (planOf hitTurn robT robT_eq logG mv mv_run mv_append planOf_get planOf_length Good.cont eta_im)
open IGBlueprint.Lib.N42_1Fin (Path St Geo atStage_succ step_ended step_flow step_walk exists_turn index_lt flow_fin flow_top walk_fin walk_top ftime wtime wend wside)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {D : HitBook} {p : HitProgram} {F f : SphereMap} {A : Curve} {X : ℝ≥0 → ℂ}

theorem arc_ends {G : ℝ → Sph} {a c : ℝ} (h : a ≤ c) (hG : ContinuousOn G (Icc a c)) : (arcF G a c).start = G a ∧ (arcF G a c).finish = G c := by
  have h1 := N11_3Fin.ends_ofFun (N69_1Fin.arcF_cont h hG)
  refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
  · show G _ = _; rw [mul_zero, add_zero]
  · show G _ = _; rw [mul_one, add_sub_cancel]

theorem const_finish (z : Sph) : (Curve.const z).finish = z := (N11_3Fin.ends_ofFun (F := fun _ => z) continuousOn_const).2

/-- A piece of a path, mapped twice. -/
theorem piece_map (hF : ContinuousOn F (closure half)) (hf : ContinuousOn f (closure half)) (hm : MapsTo f (closure half) (closure half))
    (hX : Continuous X) (h0 : ∀ t, 0 ≤ (X t).im) (hA : A.trace ⊆ closure half) (ha : A.finish = f (pt (X 0))) (T : ℝ≥0) :
    (A.join ((arcF (fun r => pt (X r.toNNReal)) 0 T).map f)).map F =
      (A.map F).join (arcF (fun r => F (f (pt (X r.toNNReal)))) 0 T) := by
  have hT : (0 : ℝ) ≤ T := T.2
  have c1 : Continuous fun r : ℝ => pt (X r.toNNReal) := OnePoint.continuous_coe.comp (hX.comp continuous_real_toNNReal)
  have hmem : ∀ r : ℝ, pt (X r.toNNReal) ∈ closure half := fun r => N1_1.pt_mem_cl (h0 _)
  have c2 : Continuous fun r : ℝ => f (pt (X r.toNNReal)) := hf.comp_continuous c1 hmem
  have c3 : Continuous fun r : ℝ => F (f (pt (X r.toNNReal))) := hF.comp_continuous c2 fun r => hm (hmem r)
  have e1 : (arcF (fun r => pt (X r.toNNReal)) 0 T).map f = arcF (fun r => f (pt (X r.toNNReal))) 0 T :=
    N69_1Fin.arcF_map hT c1.continuousOn c2.continuousOn
  have e2 : (arcF (fun r => f (pt (X r.toNNReal))) 0 T).map F = arcF (fun r => F (f (pt (X r.toNNReal)))) 0 T :=
    N69_1Fin.arcF_map hT c2.continuousOn c3.continuousOn
  rw [e1, ← e2]
  refine N44_2Fin.map_joinK (isClosed_closure.isCompact) ?_ hA ?_ hF
  · rw [(arc_ends hT c2.continuousOn).1, ha, Real.toNNReal_zero]
  · rw [N69_1Fin.arcF_trace hT c2.continuousOn]
    rintro _ ⟨r, -, rfl⟩; exact hm (hmem r)

theorem segment_arc (a : Stage) (t : ℝ≥0) : a.segment t = arcF (fun r => pt (a.η r.toNNReal)) 0 t := by
  unfold Stage.segment arcF; congr 1; funext u; rw [zero_add, sub_zero]

theorem line_arc (s : Side) (t : ℝ≥0) : linePiece 0 (s.sign * t) = arcF (fun r => pt ((s.sign * r.toNNReal : ℝ) : ℂ)) 0 t := by
  unfold linePiece arcF
  refine N5_2.ofFun_congr fun u hu => ?_
  have h1 : (0 : ℝ) ≤ 0 + ((t : ℝ) - 0) * u := by rw [zero_add, sub_zero]; exact mul_nonneg t.2 hu.1
  show realPt _ = realPt _
  rw [Real.coe_toNNReal _ h1]; congr 1; ring

/-- The state `c` of a program, with the pending tests. -/
structure Hold (p : HitProgram) (D : HitBook) (F : SphereMap) (c : Outward) : Prop where
  live : c.state.done = false → pendingTests D p.tests (c.state.past.map F) = pendingTests D (p.tests.drop c.index) (.const (c.state.past.map F).finish)
  dead : c.state.done = true → ∃ j, j < p.letters.length ∧ c.state.last = p.letters[j]?.getD 0 - π ∧
    pendingTests D p.tests (c.state.past.map F) = p.tests.drop j

theorem aim_eq (j : ℕ) : p.aim D j = aimL D p.tests j := rfl

theorem aim_closed (j : ℕ) : IsClosed (p.aim D j) := by
  unfold HitProgram.aim
  cases p.tests[j]? with
  | none => exact isClosed_empty
  | some x => exact N47_4Fin.isClosed_test D _

variable {k : ℝ} {b : Steps} {h : HField}

theorem hit_top {A : Set Sph} {Q : ℝ≥0 → Sph} (h : HitProgram.firstHit A Q = ⊤) (t : ℝ≥0) : Q t ∉ A := fun h1 =>
  absurd (N47_4Fin.firstHit_le h1) (by rw [h]; exact not_le.2 ENNReal.coe_lt_top)

/-- **The stages of a run.** -/
theorem hold_stage (hF : ContinuousOn F (closure half)) (hpole : ∀ j, F pole ∉ p.aim D j) (hP : Path k b (planOf p D F) h) (n : ℕ) :
    Hold p D F (Outward.atStage k b (planOf p D F) h n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    show pendingTests D p.tests ((Curve.const (realPt 0)).map F) = pendingTests D p.tests (.const ((Curve.const (realPt 0)).map F).finish)
    have e : (Curve.const (realPt 0)).map F = Curve.const (F (realPt 0)) := by
      have h1 := N69_1Fin.arcF_map (G := fun _ => realPt 0) (Φ := F) (le_refl (0 : ℝ)) continuousOn_const continuousOn_const
      rwa [arcF_const, arcF_const] at h1
    rw [e, const_finish]
  | succ n ih =>
    rw [atStage_succ]
    set x := Outward.atStage k b (planOf p D F) h n with hx
    by_cases he : x.ended (planOf p D F)
    · rwa [step_ended he]
    have hd : x.state.done = false := (exists_turn he).1
    have hj : x.index < p.letters.length := planOf_length (D := D) (F := F) ▸ index_lt he
    set i := hitTurn F (p.aim D x.index) (p.letters[x.index]?.getD 0 - π) with hi
    have hidx : (planOf p D F)[x.index]? = some i := planOf_get hj
    have himem : i ∈ planOf p D F := List.mem_of_getElem? hidx
    have hst : St k b (planOf p D F) x := hP.st n
    have hfit := (hst.live hd).1
    have hgeo := hfit.geo
    have hsub := hgeo.sub
    have hfin : x.state.past.finish = x.state.chart (pt 0) := hgeo.tip.symm
    have hΓ : ContinuousOn (fun z : ℂ => F (x.state.chart (pt z))) {z | 0 ≤ z.im} :=
      (hF.comp hgeo.cont hgeo.maps).comp OnePoint.continuous_coe.continuousOn fun z hz => N1_1.pt_mem_cl hz
    have hG : ∀ z : N47_3Fin.HP, logG F x.log z = F (x.state.chart (pt z)) := fun z => by
      unfold logG; rw [mv_run hP n hd]
    have hmf : (x.state.past.map F).finish = F (x.state.chart (pt 0)) := by
      rw [N6_4Fin.finish_map_on hsub hF, hfin]
    have hlive := ih.live hd
    -- a finite step along `X`
    have fin : ∀ (X : ℝ≥0 → ℂ) (L : ℝ≥0∞), Continuous X → (∀ t, 0 ≤ (X t).im) → X 0 = 0 → min (robT (p.aim D x.index) (logG F x.log) X) L < ⊤ →
        ∀ c' : Outward, c'.state.done = false →
        c'.state.past = x.state.past.join ((arcF (fun r => pt (X r.toNNReal)) 0 (min (robT (p.aim D x.index) (logG F x.log) X) L).toNNReal).map x.state.chart) →
        c'.index = (if robT (p.aim D x.index) (logG F x.log) X ≤ L then x.index + 1 else x.index) → Hold p D F c' := fun X L hX h0 hX0 ht c' hc1 hc2 hc3 => by
      refine ⟨fun _ => ?_, fun h => absurd (hc1.symm.trans h) (by simp)⟩
      have e := robT_eq (aim_closed (p := p) (D := D) x.index) hΓ hG hX h0
      rw [e, aim_eq] at ht hc2 hc3
      have hc : Continuous fun t => F (x.state.chart (pt (X t))) := hΓ.comp_continuous hX h0
      have h1 := pend_step (P := x.state.past.map F) (ls := p.tests) (j := x.index) hc ht hlive (by rw [hX0, hmf])
      obtain ⟨a1, a2, a3⟩ := h1
      rw [hc2, piece_map hF hgeo.cont hgeo.maps hX h0 hsub (by rw [hX0, hfin]), N42_1Fin.finish_join a1, a2, hc3]
      exact a3
    -- the last step along `X`
    have last : ∀ (X : ℝ≥0 → ℂ) (S : Curve), Continuous X → (∀ t, 0 ≤ (X t).im) → robT (p.aim D x.index) (logG F x.log) X = ⊤ → S.start = pt 0 →
        S.trace ⊆ closure half → (∀ z ∈ S.trace, z = pole ∨ ∃ t, z = pt (X t)) →
        ∀ c' : Outward, c'.state.done = true → c'.state.last = i.θ → c'.state.past = x.state.past.join (S.map x.state.chart) → Hold p D F c' :=
      fun X S hX h0 ht hS0 hS hz c' hc1 hc2 hc3 => by
      refine ⟨fun h => absurd (hc1.symm.trans h) (by simp), fun _ => ⟨x.index, hj, hc2, ?_⟩⟩
      have e := robT_eq (aim_closed (p := p) (D := D) x.index) hΓ hG hX h0
      rw [e] at ht
      have hSm : (S.map x.state.chart).trace ⊆ closure half := by
        rw [N19_2.trace_map_eq hS hgeo.cont]; rintro _ ⟨z, hz, rfl⟩; exact hgeo.maps (hS hz)
      have hst' : (S.map x.state.chart).start = x.state.chart (pt 0) := by rw [N6_4Fin.start_map_on hS hgeo.cont, hS0]
      rw [hc3, N44_2Fin.map_joinK isClosed_closure.isCompact (by rw [hfin, hst']) hsub hSm hF]
      refine pend_last (by rw [hmf, N6_4Fin.start_map_on hSm hF, hst']) (fun z h1 => ?_) hlive
      rw [N19_2.trace_map_eq hSm hF, N19_2.trace_map_eq hS hgeo.cont] at h1
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := h1
      rcases hz y hy with rfl | ⟨t, rfl⟩
      · rw [hgeo.inf]; exact hpole _
      · exact hit_top ht t
    by_cases hr : x.state.runs k i.θ
    · rw [step_flow he hidx hr]
      have hg := hP.launch n i hidx hr
      set a := x.state.strand k i.θ with ha
      have hcX : Continuous a.η := (Good.cont hg).2
      rcases lt_or_eq_of_le (le_top : ftime x k i ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        exact fin a.η a.life hcX (eta_im hg.ok.reg) hg.ok.reg.gen.1.1 ht _ rfl (by rw [segment_arc]; rfl) rfl
      · rw [flow_top ht]
        have hl : a.life = ⊤ := top_le_iff.1 (ht ▸ min_le_right _ _)
        obtain ⟨h1, h2, h3, -⟩ := hg.ok.reg.path_facts hg.ok.pos hl
        exact last a.η a.path hcX (eta_im hg.ok.reg) (top_le_iff.1 (ht ▸ min_le_left _ _)) h1 h3 (fun z hz => N42_1Fin.path_pt hg.ok.reg.gen hl hz) _ rfl rfl rfl
    · rw [step_walk he hidx hr]
      set s := wside x k i with hs
      have hcX : Continuous fun t : ℝ≥0 => ((s.sign * t : ℝ) : ℂ) := by fun_prop
      have him : ∀ t : ℝ≥0, 0 ≤ ((s.sign * t : ℝ) : ℂ).im := fun t => by simp
      rcases lt_or_eq_of_le (le_top : wtime x k i ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        refine fin (fun t => ((s.sign * t : ℝ) : ℂ)) (Outward.lengthToVertex (x.state.turn k i.θ) s) hcX him (by simp) ht _ rfl ?_ rfl
        rw [← line_arc]; rfl
      · rw [walk_top ht]
        refine last (fun t => ((s.sign * t : ℝ) : ℂ)) (alongRay s) hcX him (top_le_iff.1 (ht ▸ min_le_left _ _)) (N14_1.alongRay_start s) ?_ (fun z hz => ?_) _ rfl rfl rfl
        · rw [N7_3Fin.alongRay_trace]
          rintro _ (rfl | ⟨y, -, rfl⟩)
          exacts [N1_1.pole_mem_closure_half, N7_3Fin.realPt_mem y]
        · rw [N7_3Fin.alongRay_trace] at hz
          rcases hz with rfl | ⟨y, hy, rfl⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨⟨s.sign * y, hy⟩, ?_⟩
            show pt (y : ℂ) = pt ((s.sign * (s.sign * y) : ℝ) : ℂ)
            rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]

/-- **At the end of a run** the last angle is the first letter of the pending program. -/
theorem hold_result (hk : flowing k) (hF : ContinuousOn F (closure half)) (hp : Able p) (hpole : ∀ j, F pole ∉ p.aim D j)
    (hP : Path k b (planOf p D F) h) (hd : (Outward.result k b (planOf p D F) h).state.done = true) :
    (Outward.result k b (planOf p D F) h).state.last =
      (⟨pendingTests D p.tests ((Outward.result k b (planOf p D F) h).state.past.map F), p.last⟩ : HitProgram).first - π := by
  have hv := planOf_valid' (D := D) (hF.mono subset_closure) hp
  rw [N42_1Fin.result_eq hk hv.2.2 hP] at hd ⊢
  obtain ⟨j, hj, h1, h2⟩ := (hold_stage hF hpole hP _).dead hd
  rw [h1, h2]
  have e : (⟨p.tests.drop j, p.last⟩ : HitProgram).letters = p.letters.drop j := by
    unfold HitProgram.letters at hj ⊢
    rw [List.length_append, List.length_map] at hj
    have h3 : p.last.toList.length ≤ 1 := by cases p.last <;> simp
    rw [List.drop_append_of_le_length (by rw [List.length_map]; omega), List.map_drop]
  unfold HitProgram.first
  rw [e, List.headD_eq_head?_getD, List.head?_drop]

end IGBlueprint.Lib.N69_3Fin
