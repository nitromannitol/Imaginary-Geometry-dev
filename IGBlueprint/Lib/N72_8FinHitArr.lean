import IGBlueprint.Lib.N72_8FinHitStg
import IGBlueprint.Lib.N47_4FinVCan

/-!
# Node 72.8, `HitStep`: the arrival at the end of a stage

`Arr`: how the walk arrives at a real point at the end of a stage, and what is known there about the next stage. `arr_flow`, `arr_line`: after a stage with positive length.
`arr_flow0`, `arr_line0`: a stage without length changes nothing. `arr_all`: at all ends of stages after the first turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_6Fin (stg)
open QuantumZipper (Hbar)

variable {k θ : ℝ} {C : Set Sample} {b : Steps} {u : BoundaryPlan} {ω g : HField} {A B S : Curve} {i : BoundaryTurn} {a : Outward} {n : ℕ} {T T' y : ℝ} {σ : Side}

/-- All real points of the chart on the side `σ` are free. -/
def Free (a : Outward) (σ : Side) : Prop := ∀ x ∈ σ.ray, a.state.chart (realPt x) ∉ a.state.past.trace

/-- The walk `A` was stopped by a test at the time `T`, and the strand restarts there. -/
def Stopped (k θ : ℝ) (C : Set Sample) (b : Steps) (g : HField) (A : Curve) (σ : Side) (T y : ℝ) : Prop :=
  ∃ (j : BoundaryTurn) (B : Curve) (t₀ t₁ v : ℝ) (F : SphereMap) (q : Curve) (w : Word) (l : ℝ) (f : ℂ → ℂ) (ϑ : ℂ → ℝ) (X : Stage) (κ : ℝ → ℝ≥0),
    Flow k C b j 0 g stem0 B t₀ t₁ F q w l f ϑ X κ ∧ j.θ = θ ∧ v ∈ Ioo t₀ t₁ ∧ Tc A B T v ∧ Restart C k b g 0 stem0 B σ v y t₁

/-- **The arrival at the real point `y` at the end of a stage.** -/
structure Arr (k θ : ℝ) (C : Set Sample) (b : Steps) (g : HField) (A : Curve) (a : Outward) (σ : Side) (T y : ℝ) : Prop where
  arr : LandsAt A T ∨ LineAt A 0 T y ∨ AccAt A T
  free : Free a σ
  how : LineAt A 0 T y ∨ ¬ (a.state.turn k θ).ready ∨ Stopped k θ C b g A σ T y

/-- With the angle of the last turn the word is ready when both sides are alive. -/
theorem ready_same {c : SwitchState} (h : (c.turn k c.last).ready) (s : Side) : -2 < c.w.cum s 0 := by
  rw [turn_eq] at h
  have h2 := (ready_iff.1 h).2 s
  rwa [sub_self, turn_zero] at h2

namespace Wk

variable (W : Wk k C b u ω A)
include W

/-- **The end of a flow stage.** -/
theorem arr_flow (hd : ¬ (stg k b u ω n).ended u) (hi : u[(stg k b u ω n).index]? = some i) (hr : (stg k b u ω n).state.runs k i.θ) {B : Curve} {t₀ t₁ v : ℝ}
    {f : ℂ → ℂ} {ϑ : ℂ → ℝ} {κ : ℝ → ℝ≥0} (H : FlowIn k C b (shift ω (i.θ * chi k)) ω A (stg k b u ω n) i T T' B t₀ t₁ v f ϑ κ) (hTT : T < T') (hT1 : T' < 1)
    (hy : A.run T' = realPt y) (hσ : 0 < σ.sign * y) : Arr k i.θ C b (shift ω (i.θ * chi k)) A (stg k b u ω (n + 1)) σ T' y := by
  have hs := (W.sta hi hr).ok
  have hthr := (W.path.launch n i hi hr).thr
  have hstop := W.stop n i hi hr
  change Thr ((stg k b u ω n).state.turn k i.θ) ((stg k b u ω n).state.strand k i.θ) at hthr
  set a := stg k b u ω n with ha
  have hB := H.flow.simple
  have hv0 : t₀ < v := H.tc.symm.lt W.simple H.tc'.symm hTT
  have hv1 := H.one hT1
  have hvI : v ∈ Ioc t₀ t₁ := ⟨hv0, H.mem.2⟩
  have hf0 : 0 < ftime a k i := pos_iff_ne_zero.2 fun e => hv0.ne' (H.triv e)
  obtain ⟨hf, hκ⟩ := H.time hv1 hf0
  have hst : stg k b u ω (n + 1) = a.flow k i := by rw [show stg k b u ω (n + 1) = a.step k u from atStage_succ n, step_flow hd hi hr]
  have hyB : B.run v = realPt y := H.tc'.run ▸ hy
  have hσ' : 0 < σ.sign * (y - 0) := by rwa [sub_zero]
  refine ⟨?_, ?_, Or.inr ?_⟩
  · rcases H.flow.arr hvI hv1 with h | h
    · exact Or.inl (H.tc'.lands W.simple hB h)
    · exact Or.inr (Or.inr (H.tc'.accAt W.simple hB (H.flow.clk.zero_le.trans_lt hv0) h))
  · intro x hx hm
    refine (H.flow.tip hvI hv1 hyB hσ').free x hx (((H.flow.at_ hvI hv1).mem_iff (real_mem x)).2 ?_)
    rw [hst, flow_fin hf, ← hκ] at hm
    exact hm
  · rcases H.fin with h | ⟨h, h'⟩
    · right
      have h2 : (κ v : ℝ≥0∞) < (a.state.strand k i.θ).life := H.flow.clk.lt v ⟨hv0.le, h⟩
      have h3 : ((ftime a k i).toNNReal : ℝ≥0∞) = ftime a k i := ENNReal.coe_toNNReal hf.ne
      have h4 : i.test a.log (a.state.strand k i.θ) = ftime a k i := by
        rw [hκ, h3] at h2
        unfold ftime at h2 ⊢
        exact (min_eq_left (by
          by_contra hc
          rw [min_eq_right (not_le.1 hc).le] at h2; exact lt_irrefl _ h2)).symm
      obtain ⟨Z, h5, h6, h7, h8⟩ := hstop (κ v) (by rw [h4, hκ, h3]) (H.flow.clk.pos hvI hv1) h2
      refine ⟨i, B, t₀, t₁, v, _, _, _, _, f, ϑ, _, κ, H.flow, rfl, ⟨hv0, h⟩, H.tc', ?_⟩
      refine restart_stop H.flow ⟨hv0, h⟩ hyB hσ' h5 h6 ?_
      rw [field_of H.view]; exact h8
    · left
      intro h2
      have hl : (a.state.strand k i.θ).life < ⊤ := h' ▸ hf
      have hd' : (stg k b u ω (n + 1)).state.done = false := by rw [hst, flow_fin hf]
      have ho := (W.fit hd').ord
      have hlast : (stg k b u ω (n + 1)).state.last = i.θ := by rw [hst, flow_fin hf]
      rw [← hlast] at h2
      refine hthr hl (ready_iff.2 ⟨?_, fun s => ?_⟩)
      · rw [hst, flow_fin hf, h'] at ho; exact ho
      · have h3 := ready_same h2 s
        rw [hst, flow_fin hf, h'] at h3; exact h3

/-- **The end of a line stage.** -/
theorem arr_line (hd : ¬ (stg k b u ω n).ended u) (hi : u[(stg k b u ω n).index]? = some i) (hr : ¬ (stg k b u ω n).state.runs k i.θ)
    {f : ℂ → ℂ} {ϑ : ℂ → ℝ} {ξ : ℝ → ℝ} (hL : Along k b i 0 stem0 A T T' (stg k b u ω n).state.chart (stg k b u ω n).state.past (stg k b u ω n).state.w
      (stg k b u ω n).state.last f ϑ (wside (stg k b u ω n) k i) ξ) (hTT : T < T') (hT1 : T' < 1) (hT' : At k b u ω A (n + 1) T')
    (hy : A.run T' = realPt y) (hσ : 0 < σ.sign * y) : Arr k θ C b g A (stg k b u ω (n + 1)) σ T' y := by
  have hdone := (exists_turn hd).1
  have hiu : i ∈ u := List.mem_of_getElem? hi
  have hfit : Fit k b [i] (stg k b u ω n).state.chart (stg k b u ω n).state.past (stg k b u ω n).state.w (stg k b u ω n).state.last :=
    N47_2Fin.fit_mono (W.fit hdone) fun j hj => by rw [List.mem_singleton.1 hj]; exact hiu
  have hTI : T' ∈ Ioc T T' := ⟨hTT, le_rfl⟩
  have hs : wside (stg k b u ω n) k i = σ := by
    obtain ⟨y', h2, h3, -⟩ := hL.real hTI hT1
    obtain rfl := N7_3Fin.realPt_inj (h2.symm.trans hy)
    exact N59_1Fin.side_unique h3 (by rwa [sub_zero])
  set a := stg k b u ω n with ha
  have hst : stg k b u ω (n + 1) = a.goAlong k i := by rw [show stg k b u ω (n + 1) = a.step k u from atStage_succ n, step_walk hd hi hr]
  have hline := hL.lineAt hTI hT1 hy
  refine ⟨Or.inr (Or.inl hline), ?_, Or.inl hline⟩
  have ht : wtime a k i < ⊤ := by
    refine lt_top_iff_ne_top.2 fun ht => ?_
    have h1 : (stg k b u ω (n + 1)).state.past.finish = pole := (W.path.st (n + 1)).dead (by
      show (stg k b u ω (n + 1)).state.done = true
      rw [hst, walk_top ht])
    rw [hT'.eq, N47_3Fin.run_part_one, hy] at h1
    exact N42_1Fin.realPt_ne_pole y h1
  have ht0 : wtime a k i ≠ 0 := fun e => by
    have hw : wend a k i = 0 := by unfold wend; rw [e, ENNReal.toReal_zero, mul_zero]
    have hl : linePiece 0 0 = Curve.const (pt 0) := N17_2Chart.ofFun_congr fun v => by simp only [sub_self, mul_zero, add_zero]; rfl
    have h1 : (stg k b u ω (n + 1)).state.past = a.state.past := by
      rw [hst, walk_fin ht, hw, hl]
      show a.state.past.join ((Curve.const (pt 0)).map a.state.chart) = _
      rw [N72_6Fin.const_map, hfit.geo.tip, N72_6Fin.join_const]
    have h2 : A.run T' = A.run T := by
      have h3 := congrArg Curve.finish (hT'.eq.symm.trans h1)
      rw [N47_3Fin.run_part_one] at h3
      rw [h3, ← hfit.geo.tip, hL.pos.run, N42_1Fin.translate_zero]; rfl
    exact hTT.ne' (W.simple hT'.mem ⟨hL.lin.zero_le, hTT.le.trans hT'.mem.2⟩ h2)
  have hn : 0 ≤ (wside a k i).sign * wend a k i := wend_nonneg
  have hray : wend a k i ∈ (wside a k i).ray := lt_of_le_of_ne hn fun e => by
    unfold wend at e
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul] at e
    exact (ENNReal.toReal_pos ht0 ht.ne).ne e
  have hdead : (turnW k a.state.w (i.θ - a.state.last)).cum (wside a k i) 0 ≤ -2 := hL.dead
  have hfree := fun x hx hx' => wend_free (c := a) (k := k) (i := i) (x := x) hx hx'
  have h4 := free_comp (σ := wside a k i) hfit.geo (geo_translate hn) (fun σ x hx hm => ?_) hray
    (by show translate _ (realPt 0) = _; rw [translate_real, zero_add]) (fun x hx hm => ?_)
  · rw [hs] at h4
    intro x hx hm
    rw [hst, walk_fin ht] at hm
    exact h4 x hx hm
  · rw [mem_linePiece hn] at hm
    have hx' : x ∈ (wside a k i).ray := lt_of_le_of_ne hm.1 fun e =>
      N7_2Fin.ray_ne hx ((mul_eq_zero.1 e.symm).resolve_left (N7_3Fin.sign_ne _))
    exact hfit.exp_walk W.hk.1 (List.mem_singleton_self _) hdead hx' fun z hz hz' => hm.2.trans (hfree z hz hz')
  · rw [translate_real, mem_linePiece hn] at hm
    have hx' : 0 < (wside a k i).sign * x := hx
    have := hm.2
    rw [mul_add] at this
    linarith

/-- **A flow stage without length.** -/
theorem arr_flow0 (hd : ¬ (stg k b u ω n).ended u) (hi : u[(stg k b u ω n).index]? = some i) (hr : (stg k b u ω n).state.runs k i.θ)
    (h0 : ftime (stg k b u ω n) k i = 0) (hT : At k b u ω A n T) (hT' : At k b u ω A (n + 1) T)
    (h : Arr k i.θ C b g A (stg k b u ω n) σ T y) : Arr k i.θ C b g A (stg k b u ω (n + 1)) σ T y := by
  have hs := (W.sta hi hr).ok
  refine ⟨h.arr, fun x hx hm => h.free x hx ?_, h.how.imp id fun h2 => Or.inr (h2.resolve_left fun h3 => h3 hr.2)⟩
  rw [hT'.eq, ← hT.eq] at hm
  rw [show stg k b u ω (n + 1) = (stg k b u ω n).step k u from atStage_succ n, step_flow hd hi hr, flow_fin (by rw [h0]; exact ENNReal.zero_lt_top), h0] at hm
  change (stg k b u ω n).state.chart (((stg k b u ω n).state.strand k i.θ).zipChart 0 (realPt x)) ∈ _ at hm
  rwa [zipChart_zero hs.reg (N7_3Fin.realPt_mem x)] at hm

/-- **A line stage without length.** -/
theorem arr_line0 (hd : ¬ (stg k b u ω n).ended u) (hi : u[(stg k b u ω n).index]? = some i) (hr : ¬ (stg k b u ω n).state.runs k i.θ)
    (h0 : wtime (stg k b u ω n) k i = 0) (hT : At k b u ω A n T) (hT' : At k b u ω A (n + 1) T)
    (h : Arr k i.θ C b g A (stg k b u ω n) σ T y) : Arr k i.θ C b g A (stg k b u ω (n + 1)) σ T y := by
  have hdone := (exists_turn hd).1
  have hfit := W.fit hdone
  set a := stg k b u ω n with ha
  have hw : wend a k i = 0 := by unfold wend; rw [h0, ENNReal.toReal_zero, mul_zero]
  have hst : stg k b u ω (n + 1) = a.goAlong k i := by rw [show stg k b u ω (n + 1) = a.step k u from atStage_succ n, step_walk hd hi hr]
  have hf : wtime a k i < ⊤ := by rw [h0]; exact ENNReal.zero_lt_top
  have ho : (a.state.turn k i.θ).ordered := turnW_ordered hfit.ord _
  refine ⟨h.arr, fun x hx hm => h.free x hx ?_, Or.inr (Or.inl fun h2 => hr ⟨hdone, ready_iff.2 ⟨ho, fun s => ?_⟩⟩)⟩
  · rw [hT'.eq, ← hT.eq] at hm
    rw [hst, walk_fin hf, hw] at hm
    change a.state.chart (translate ((0 : ℝ) : ℂ) (realPt x)) ∈ _ at hm
    rwa [N42_1Fin.translate_zero] at hm
  · have hlast : (stg k b u ω (n + 1)).state.last = i.θ := by rw [hst, walk_fin hf]
    rw [← hlast] at h2
    have h3 := ready_same h2 s
    rw [hst, walk_fin hf, hw] at h3
    change -2 < ((a.state.turn k i.θ).atNewRoot k 0).cum s 0 at h3
    rwa [N47_4Fin.root0_cum W.hk.1 ho s le_rfl] at h3

end Wk

end IGBlueprint.Lib.N72_8Fin
