import IGBlueprint.Lib.N72_8FinHitFlw
import IGBlueprint.Lib.N72_6FinWlkCov

/-!
# Node 72.8, `HitStep`: the stages of the walk

`Wk`: what is known of a walk `A` from `0` to `∞` with any plan. `StopOK`: a strand which is stopped by its test restarts there as a sample of `C`. `flow_step`: a flow stage is a
piece of a curve `B` with a flow in the sense of `N59_1Fin.Flow`; `B` goes on when the strand is stopped by the test. `line_step`: a line stage.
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

/-- **The restart at the stop.** If the test of the turn `i` stops the strand `X` with the word `v` before the end of its life, the later strand is a sample of `C`. -/
def StopOK (k : ℝ) (C : Set Sample) (i : BoundaryTurn) (l : WordLog) (v : Word) (X : Stage) (g : HField) : Prop :=
  ∀ τ : ℝ≥0, i.test l X = τ → 0 < τ → (τ : ℝ≥0∞) < X.life → ∃ Z : Stage, N43_1Fin.Rst X Z τ ∧ Reg (X.reword v τ) Z ∧ (X.reword v τ).ready ∧
    (X.reword v τ, (Z.path, X.active k g τ)) ∈ C

/-- What is known of the walk `A` with the plan `u` in the field `ω`. -/
structure Wk (k : ℝ) (C : Set Sample) (b : Steps) (u : BoundaryPlan) (ω : HField) (A : Curve) : Prop where
  hk : flowing k
  valid : b.valid
  jump : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes
  path : Path k b u ω
  test : ∀ n i, u[(stg k b u ω n).index]? = some i → (stg k b u ω n).state.runs k i.θ →
    Tested k C ((stg k b u ω n).state.turn k i.θ) ((stg k b u ω n).state.strand k i.θ) (shift (stg k b u ω n).state.h (i.θ * chi k))
  stop : ∀ n i, u[(stg k b u ω n).index]? = some i → (stg k b u ω n).state.runs k i.θ →
    StopOK k C i (stg k b u ω n).log ((stg k b u ω n).state.turn k i.θ) ((stg k b u ω n).state.strand k i.θ) (shift (stg k b u ω n).state.h (i.θ * chi k))
  simple : A.Simple
  finish : A.finish = pole

variable {k : ℝ} {C : Set Sample} {b : Steps} {u : BoundaryPlan} {ω g : HField} {A B S : Curve} {i : BoundaryTurn} {n : ℕ} {T T' r e y : ℝ} {σ : Side}

/-- The walk has the end of the stage `n` at the time `T`. -/
structure At (k : ℝ) (b : Steps) (u : BoundaryPlan) (ω : HField) (A : Curve) (n : ℕ) (T : ℝ) : Prop where
  mem : T ∈ Icc (0 : ℝ) 1
  eq : (stg k b u ω n).state.past = A.part 0 T

/-- **The restart at the stop**, as a restart of the walk. -/
theorem restart_stop {t₀ t₁ : ℝ} {F : SphereMap} {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0}
    (h : Flow k C b i r g S B t₀ t₁ F q w l f θ X κ) (ht : e ∈ Ioo t₀ t₁) (hy : B.run e = realPt y) (hσ : 0 < σ.sign * (y - r)) {Z : Stage}
    (hR : N43_1Fin.Rst X Z (κ e)) (hZ : Reg (X.reword (turnW k w (i.θ - l)) (κ e)) Z)
    (hC : (X.reword (turnW k w (i.θ - l)) (κ e), (Z.path, X.active k (coordField hWin f θ (chi k) g) (κ e))) ∈ C) : Restart C k b g r S B σ e y t₁ := by
  have ht1 : e < 1 := ht.2.trans_le h.clk.le_one
  have htI : e ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  have hP := h.at_ htI ht1
  have hT := h.tip htI ht1 hy hσ
  have hTl := h.time_le htI ht1
  have hg := h.ok.reg.geo (h.clk.pos htI ht1) hTl
  have hc : ContinuousOn (translate (r : ℂ) ∘ (F ∘ X.zipChart (κ e))) (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn hP.fit.geo.cont
  obtain ⟨h1, h2⟩ := h.clk.tail h.simple h.ok.reg hR hZ ⟨ht.1.le, ht.2⟩ rfl hc hg.inf (inj_path h.hk h.pos h.ok)
  refine ⟨_, _, _, _, _, _, hT, hC, N27_4Fin.active_pocket h.ok.reg hTl h.pos.plate k g, ?_, N4_1.trace_path_subset hZ.gen,
    fun z hz => (hP.eq z hz).symm, hc, h1, h2, fun x hx h0 hn => hP.marks hx h0 hn⟩
  have := N4_3Start.path_start hZ.gen; rw [this]; rfl

/-- **A flow stage in the walk.** -/
structure FlowIn (k : ℝ) (C : Set Sample) (b : Steps) (g ω : HField) (A : Curve) (a : Outward) (i : BoundaryTurn) (T T' : ℝ)
    (B : Curve) (t₀ t₁ v : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (κ : ℝ → ℝ≥0) : Prop where
  flow : Flow k C b i 0 g stem0 B t₀ t₁ a.state.chart a.state.past a.state.w a.state.last f θ (a.state.strand k i.θ) κ
  map : (a.state.strand k i.θ).path.map a.state.chart = B.part t₀ t₁
  view : View k id a ω f θ
  tc : Tc A B T t₀
  tc' : Tc A B T' v
  mem : v ∈ Icc t₀ t₁
  triv : ftime a k i = 0 → v = t₀
  pos : 0 < ftime a k i → t₀ < v
  time : v < 1 → 0 < ftime a k i → ftime a k i < ⊤ ∧ κ v = (ftime a k i).toNNReal
  fin : v < t₁ ∨ v = t₁ ∧ ftime a k i = (a.state.strand k i.θ).life
  one : T' < 1 → v < 1

namespace Wk

variable (W : Wk k C b u ω A)
include W

theorem fit (hd : (stg k b u ω n).state.done = false) :
    Fit k b u (stg k b u ω n).state.chart (stg k b u ω n).state.past (stg k b u ω n).state.w (stg k b u ω n).state.last := ((W.path.st n).live hd).1

theorem sta (hi : u[(stg k b u ω n).index]? = some i) (hr : (stg k b u ω n).state.runs k i.θ) : Sta k C b u ω (stg k b u ω n) i :=
  ⟨W.hk, List.mem_of_getElem? hi, W.fit hr.1, N72_6Fin.views W.path n, (W.path.launch n i hi hr).ok, W.test n i hi hr⟩

theorem at_unique (h : At k b u ω A n T) (h' : At k b u ω A n T') : T = T' := N72_6Fin.at_unique W.simple h.mem h'.mem (h.eq.symm.trans h'.eq)

/-- **A flow stage.** -/
theorem flow_step (hd : ¬ (stg k b u ω n).ended u) (hi : u[(stg k b u ω n).index]? = some i) (hr : (stg k b u ω n).state.runs k i.θ)
    (hT' : At k b u ω A (n + 1) T') : ∃ T ∈ Icc 0 T', At k b u ω A n T ∧ ∃ B t₀ t₁ v f θ κ,
      FlowIn k C b (shift ω (i.θ * chi k)) ω A (stg k b u ω n) i T T' B t₀ t₁ v f θ κ := by
  have h := W.sta hi hr
  set a := stg k b u ω n with ha
  have hst : stg k b u ω (n + 1) = a.flow k i := by rw [show stg k b u ω (n + 1) = a.step k u from atStage_succ n, step_flow hd hi hr]
  have hle : ftime a k i ≤ (a.state.strand k i.θ).life := min_le_right _ _
  have hreg := h.ok.reg
  have e : translate ((0 : ℝ) : ℂ) ∘ a.state.chart = a.state.chart := by rw [N42_1Fin.translate_zero]; rfl
  rcases hle.lt_or_eq with hlt | heq
  · -- the test stops the strand
    obtain ⟨B, t₀, f, θ, κ, hB, ht₀, h1, h2, hv, hF⟩ := h.full
    obtain ⟨v, hv', h3, h4, h5, h6, h7⟩ := h.stop ht₀ h1 h2 hF
    have hTc : Tc A B T' v := ⟨hT'.mem, ⟨ht₀.1.trans hv'.1, hv'.2⟩, by rw [← hT'.eq, hst, h3]⟩
    obtain ⟨T, hT, h8⟩ := hTc.down W.simple hB (c := t₀) ⟨ht₀.1, hv'.1⟩
    suffices hv1 : v < 1 from ⟨T, hT, ⟨h8.hu, by rw [h8.eq, h1]⟩, B, t₀, 1, v, f, θ, κ, hF, h2, hv, h8, hTc, hv', h4, h5, h6, Or.inl hv1, fun _ => hv1⟩
    refine hv'.2.lt_of_ne fun e1 => ?_
    rcases (bot_le : (0 : ℝ≥0∞) ≤ ftime a k i).eq_or_lt with e2 | e2
    · exact ht₀.2.ne (e1 ▸ (h4 e2.symm).symm)
    · exact hlt.ne (h7 e1 e2)
  · -- the strand goes to its end
    have hP : (stg k b u ω (n + 1)).state.past = a.state.past.join ((a.state.strand k i.θ).path.map a.state.chart) := by
      rw [hst]
      rcases lt_or_eq_of_le (le_top : ftime a k i ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        show a.state.past.join (((a.state.strand k i.θ).segment (ftime a k i).toNNReal).map a.state.chart) = _
        rw [heq] at ht ⊢
        rw [← path_seg hreg h.ok.pos ht]
      · rw [flow_top ht]
    obtain ⟨T, hT0, hT1, hT2, hinj⟩ := N72_6Fin.cut_at W.path W.simple hr.1 hT'.mem.1 hT'.mem.2 hT'.eq hP (N4_1.trace_path_subset hreg.gen)
      (N4_3Start.path_start hreg.gen) (reg_simple hreg h.ok.pos) h.off
    obtain ⟨f, θ, hv⟩ := h.view
    obtain ⟨κ, hκ⟩ := exists_clk W.simple W.finish hT0.1 hT0.2 hT'.mem.2 hreg h.ok.pos h.fit.geo.cont hinj h.fit.geo.inf hT2
    have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT0.1, hT0.2.le.trans hT'.mem.2⟩
    have hF : Flow k C b i 0 (shift ω (i.θ * chi k)) stem0 A T T' a.state.chart a.state.past a.state.w a.state.last f θ (a.state.strand k i.θ) κ :=
      ⟨W.hk, pos_of h.fit h.mem hv hT1.symm, h.ok, by rw [field_of hv]; exact h.test, by rw [e]; exact hκ, W.simple⟩
    refine ⟨T, ⟨hT0.1, hT0.2.le⟩, ⟨hTI, hT1⟩, A, T, T', T', f, θ, κ, hF, hT2, hv, ⟨hTI, hTI, rfl⟩, ⟨hT'.mem, hT'.mem, rfl⟩, ⟨hT0.2.le, le_rfl⟩, fun h0 => ?_, fun _ => hT0.2,
      fun h1 _ => ?_, Or.inr ⟨rfl, heq⟩, id⟩
    · exact absurd (h0.symm.trans heq) h.ok.pos.ne
    · have hne := life_of_end h.fit.geo.inf W.finish hκ.fin W.simple hT'.mem.1 h1
      refine ⟨by rw [heq]; exact lt_top_iff_ne_top.2 hne, ?_⟩
      have h2 := hκ.run T' ⟨hT0.2.le, le_rfl⟩ h1
      rw [hκ.fin] at h2
      unfold Stage.endPoint at h2
      rw [ite_eq_right hne] at h2
      have h3 := hinj (mem_path hreg.gen _) (mem_path hreg.gen _) h2
      rw [heq]
      exact (hreg.inj (ENNReal.coe_toNNReal hne).le (hκ.le T' ⟨hT0.2.le, le_rfl⟩ h1) (OnePoint.coe_injective h3)).symm

/-- **A line stage.** -/
theorem line_step (hd : ¬ (stg k b u ω n).ended u) (hi : u[(stg k b u ω n).index]? = some i) (hr : ¬ (stg k b u ω n).state.runs k i.θ)
    (hT' : At k b u ω A (n + 1) T') : (wtime (stg k b u ω n) k i = 0 ∧ At k b u ω A n T') ∨ ∃ T ∈ Ico 0 T', At k b u ω A n T ∧ ∃ f θ ξ,
      Along k b i 0 stem0 A T T' (stg k b u ω n).state.chart (stg k b u ω n).state.past (stg k b u ω n).state.w (stg k b u ω n).state.last f θ
        (wside (stg k b u ω n) k i) ξ := by
  have hdone := (exists_turn hd).1
  have hiu : i ∈ u := List.mem_of_getElem? hi
  have hfit := W.fit hdone
  set a := stg k b u ω n with ha
  have hst : stg k b u ω (n + 1) = a.goAlong k i := by rw [show stg k b u ω (n + 1) = a.step k u from atStage_succ n, step_walk hd hi hr]
  have hdead : (a.state.turn k i.θ).cum (wside a k i) 0 ≤ -2 := wside_dead (turnW_ordered hfit.ord _) fun h' => hr ⟨hdone, h'⟩
  rcases (bot_le : (0 : ℝ≥0∞) ≤ wtime a k i).eq_or_lt with e | e
  · left
    have e' : wtime a k i = 0 := e.symm
    have hw : wend a k i = 0 := by unfold wend; rw [e', ENNReal.toReal_zero, mul_zero]
    have hP : (stg k b u ω (n + 1)).state.past = a.state.past.join ((linePiece 0 (wend a k i)).map a.state.chart) := by
      rw [hst, walk_fin (by rw [e']; exact ENNReal.zero_lt_top)]
    have hl : linePiece 0 0 = Curve.const (pt 0) := N17_2Chart.ofFun_congr fun v => by simp only [sub_self, mul_zero, add_zero]; rfl
    refine ⟨e', hT'.mem, ?_⟩
    rw [← hT'.eq, hP, hw, hl, N72_6Fin.const_map, hfit.geo.tip, N72_6Fin.join_const]
  right
  obtain ⟨Q, hQ, hP⟩ : ∃ Q : Curve, ((wtime a k i < ⊤ ∧ Q = linePiece 0 (wend a k i)) ∨ (wtime a k i = ⊤ ∧ Q = alongRay (wside a k i))) ∧
      (stg k b u ω (n + 1)).state.past = a.state.past.join (Q.map a.state.chart) := by
    rcases lt_or_eq_of_le (le_top : wtime a k i ≤ ⊤) with ht | ht
    · exact ⟨_, Or.inl ⟨ht, rfl⟩, by rw [hst, walk_fin ht]⟩
    · exact ⟨_, Or.inr ⟨ht, rfl⟩, by rw [hst, walk_top ht]⟩
  obtain ⟨l1, l2, l3, l4⟩ := N72_6Fin.line_facts a e hQ
  have hexp : ∀ σ : Side, ∀ x ∈ σ.ray, realPt x ∈ Q.trace → a.state.chart (realPt x) ∉ a.state.past.trace := fun σ x hx hm => by
    rcases l4 _ hm with h2 | ⟨x', h2, h3, h4⟩
    · exact absurd h2 (N42_1Fin.realPt_ne_pole x)
    · obtain rfl := N7_3Fin.realPt_inj h2
      have hx' : x ∈ (wside a k i).ray := lt_of_le_of_ne h3 fun e => N7_2Fin.ray_ne hx ((mul_eq_zero.1 e.symm).resolve_left (N7_3Fin.sign_ne _))
      exact hfit.exp_walk W.hk.1 hiu hdead hx' h4
  obtain ⟨T, hT0, hT1, hT2, hinj⟩ := N72_6Fin.cut_at W.path W.simple hdone hT'.mem.1 hT'.mem.2 hT'.eq hP l1 l2 l3 hexp
  obtain ⟨f, θ, hv⟩ := N72_6Fin.views W.path n
  obtain ⟨ξ, hξ⟩ := exists_lin W.simple W.finish hT0.1 hT0.2 hT'.mem.2 l3 l2 l4 (hfit.geo.cont.mono l1) hinj hfit.geo.inf hT2
  have e1 : translate ((0 : ℝ) : ℂ) ∘ a.state.chart = a.state.chart := by rw [N42_1Fin.translate_zero]; rfl
  exact ⟨T, hT0, ⟨⟨hT0.1, hT0.2.le.trans hT'.mem.2⟩, hT1⟩, f, θ, ξ, W.hk, pos_of hfit hiu hv hT1.symm, hdead, by rw [e1]; exact hξ, W.simple⟩

end Wk

end IGBlueprint.Lib.N72_8Fin
