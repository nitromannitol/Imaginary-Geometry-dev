import IGBlueprint.Lib.N47_4FinVRun
import IGBlueprint.Lib.N47_4FinVCov
import IGBlueprint.Lib.N47_4FinVStp
import IGBlueprint.Lib.N47_3FinEar
import IGBlueprint.Lib.N47_3FinCon
import IGBlueprint.Lib.N47_3FinAep
import IGBlueprint.Lib.N47_2FinWal
import IGBlueprint.Lib.N60_1FinPlc
import IGBlueprint.Lib.N59_1FinFlw

/-!
# Node 47.4, `InStep`

**`inStep : InStep`**: a strict program from the tip stays on the chord. The points of the active pieces are limits of stopped tips at rational times,
which lie on the chord by 42.2 (`slit_first`). The pieces along the boundary start on the extreme walk of their side (`real_wall`) and stay on it
(`stage_cover`), and the extreme walks lie on the chord (`walkStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N47_2Fin (strip_roundIn runOf dual_flowing walls gap_sub walkStep side_valid abs_θ placeStep)
open IGBlueprint.Lib.N59_1Fin (clean clean_valid clean_jump)

/-- A real point of the chord lies on the walk of its side. -/
theorem real_wall {Z : BankPair} {Y : Curve} (h : frontierOrder (Z .left) (Z .right) Y) {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hm : realPt x ∈ Y.trace) : realPt x ∈ (Z s).trace := by
  have hw := walls h
  have h1 : realPt x ∈ (Z .left).trace ∨ realPt x ∈ (Z .right).trace := by
    rcases N60_1Fin.trace_band h hm with h1 | h1
    · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
      exact absurd ((gap_sub hC).1 h2) (N7_3Fin.realPt_not_half x)
    · exact h1
  cases s
  · by_contra hc
    exact hw.neg x (by have : 0 < -1 * x := hx; linarith) hc (h1.resolve_left hc)
  · by_contra hc
    exact hw.pos x (by have : 0 < 1 * x := hx; linarith) hc (h1.resolve_right hc)

/-- The rational times. -/
def qt (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

theorem qt_dense : DenseRange qt :=
  (Function.Surjective.denseRange fun x : ℝ≥0 => ⟨(x : ℝ), Real.toNNReal_coe⟩).comp Rat.denseRange_cast continuous_real_toNNReal

variable {K : ℝ} {w : Word} {d : Candidate} {V : BoundaryPlan} {g : HField}

/-- The walk of a side is the last stage of its run. -/
theorem walks_eq {s : Side} {N : ℕ} (hN : (runOf (dual K) (ext s) (d.slit K w g) N).state.done = true) :
    d.walks K w g s = (runOf (dual K) (ext s) (d.slit K w g) N).state.past := by
  have h1 : Outward.result (dual K) ((d.slit K w g).stepMean (dual K)) (ext s) (d.slit K w g).state.h = runOf (dual K) (ext s) (d.slit K w g) N :=
    (atStage_ended (Nat.sInf_le (Or.inl hN)) (Nat.sInf_mem (s := {n | (Outward.atStage (dual K) ((d.slit K w g).stepMean (dual K)) (ext s)
      (d.slit K w g).state.h n).ended (ext s)}) ⟨N, Or.inl hN⟩)).symm
  exact congrArg (fun x : Outward => x.state.past) h1

/-- **The runs of strict plans at the tip stay on the chord.** -/
theorem runs_in (h42 : Open42_2) (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.strict) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ n, (runOf (dual K) (after V (d.slit K w g).log) (d.slit K w g) n).state.past.trace ⊆
      ((N47_2Fin.tipChord (d.slit K w g) K).map exchange).trace := by
  have hk := dual_flowing hK
  have hVa := strict_abs hV
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded hk.1
  have h1 := ae_prg hK hC hw hd hV.1 hVa
  have h2 : ∀ᵐ g ∂w.field K, ∀ j : ℕ, ∀ i, V[j]? = some i → d.available K w g →
      Prg (dual K) C (clean (w.outerSteps K)) (N47_2Fin.Pie.root d) (after (hat V j i) (d.slit K w g).log) (d.slit K w g) (centeredOut (dual K) g) := by
    refine ae_all_iff.2 fun j => ?_
    cases hj : V[j]? with
    | none => exact ae_of_all _ fun g i h => absurd h (by simp)
    | some i₀ =>
      have hi := List.mem_of_getElem? hj
      filter_upwards [ae_prg hK hC hw hd (hat_valid hV.1 hi (j := j)) fun a ha => (hat_mem ha).elim (hVa a) fun e => e ▸ hVa i₀ hi] with g h i h3
      rw [← Option.some_injective _ h3]; exact h
  have h3 : ∀ᵐ g ∂w.field K, ∀ s : Side, d.available K w g →
      Prg (dual K) C (clean (w.outerSteps K)) (N47_2Fin.Pie.root d) (after (ext s) (d.slit K w g).log) (d.slit K w g) (centeredOut (dual K) g) := by
    have key := fun s : Side => ae_prg hK hC hw hd (side_valid s) fun a ha => by rw [List.mem_singleton.1 ha]; exact abs_θ s
    filter_upwards [key .left, key .right] with g a1 a2 s
    cases s
    exacts [a1, a2]
  have h4 : ∀ᵐ g ∂w.field K, ∀ (j m : ℕ) (q : ℚ) (i : BoundaryTurn), V[j]? = some i → d.available K w g → ∀ n,
      (runOf (dual K) (after (capP V j i m (qt q)) (d.slit K w g).log) (d.slit K w g) n).state.past.trace ⊆ closure half ∧
      ((runOf (dual K) (after (capP V j i m (qt q)) (d.slit K w g).log) (d.slit K w g) n).ended (after (capP V j i m (qt q)) (d.slit K w g).log) →
        (runOf (dual K) (after (capP V j i m (qt q)) (d.slit K w g).log) (d.slit K w g) n).insideTip →
          Tip K ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h (runOf (dual K) (after (capP V j i m (qt q)) (d.slit K w g).log) (d.slit K w g) n)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 fun q => ?_
    cases hj : V[j]? with
    | none => exact ae_of_all _ fun g i h => absurd h (by simp)
    | some i₀ =>
      have hs := capP_strict hV hj (m := m) (q := qt q)
      filter_upwards [slit_first h42 hK hw hd hs, ae_prg hK hC hw hd hs.1 (strict_abs hs)] with g h h' i h3 ha n
      rw [← Option.some_injective _ h3]; exact ⟨(h' ha).sub n, h ha n⟩
  filter_upwards [h1, h2, h3, h4, slit_chord h42 hK hw hd, walkStep h42 K w d hK hw hd] with g a1 a2 a3 a4 a5 a6 ha
  replace a1 := a1 ha
  replace a5 := a5 ha
  obtain ⟨b1, b2, b3⟩ := a6 ha
  have htip : (d.slit K w g).state.past.finish ∈ half := ha.1
  set c := d.slit K w g with hc
  set l := c.log with hl
  set T := N47_2Fin.tipChord c K with hT
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hee := N3_2.exchange_exchange
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts a5 hex
  have hbv : (clean (w.outerSteps K)).valid := clean_valid (N47_2Fin.outerSteps_valid K w)
  have hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, (clean (w.outerSteps K)).value z = c) → y ∉ (clean (w.outerSteps K)).changes := fun y c h1 h2 =>
    clean_jump (N47_2Fin.outerSteps_valid K w) h2 h1
  have hsome : ∀ {n : ℕ} {i : BoundaryTurn}, (after V l)[n]? = some i → ∃ i₀, V[n]? = some i₀ ∧ i = shiftT l i₀ := fun h => by
    rw [after_get] at h
    obtain ⟨i₀, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨i₀, h1, h2.symm⟩
  refine run_in hk a1.ang a1.path (N9_8.isClosed_trace _) ?_ ?_ ?_ ?_
  · rw [m3]; exact ⟨_, N7_3Fin.finish_mem _, by rw [b2]; exact N59_2Fin.exchange_pole⟩
  · rw [m3]; exact ⟨_, N7_3Fin.start_mem _, by rw [b1]; exact N59_2Fin.exchange_zero⟩
  · intro n i he hidx hr r hr1 hH
    obtain ⟨i₀, hi₀, rfl⟩ := hsome hidx
    set x := runOf (dual K) (after V l) c n with hx
    have hg : StrandOK (dual K) (x.state.turn (dual K) (shiftT l i₀).θ) (x.state.strand (dual K) (shiftT l i₀).θ) := (a1.path.launch n _ hidx hr).ok
    have hfit : Fit (dual K) (c.stepMean (dual K)) (after V l) x.state.chart x.state.past x.state.w x.state.last :=
      ((a1.path.st n).live (exists_turn he).1).1
    set X := x.state.strand (dual K) (shiftT l i₀).θ with hX
    have hcont : Continuous fun s : ℝ≥0 => x.state.chart (pt (X.η s)) :=
      hfit.geo.cont.comp_continuous (OnePoint.continuous_coe.comp hg.reg.cont) fun s => N47_3Fin.mem_cl (N47_3Fin.eta_im hg.reg s)
    have hr0 : 0 < r := by
      refine pos_iff_ne_zero.2 fun e => ?_
      change X.η r ∈ H at hH
      rw [e, hg.reg.gen.1.1] at hH
      exact absurd (show (0 : ℝ) < (0 : ℂ).im from hH) (by simp)
    refine (N9_8.isClosed_trace _).closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
    have e1 : ∀ᶠ s : ℝ≥0 in 𝓝 r, x.state.chart (pt (X.η s)) ∈ U := hcont.continuousAt.eventually hU
    have e2 : ∀ᶠ s : ℝ≥0 in 𝓝 r, X.η s ∈ H := hg.reg.cont.continuousAt.eventually (QuantumZipper.isOpen_H.mem_nhds hH)
    have e3 : ∀ᶠ s : ℝ≥0 in 𝓝 r, (s : ℝ≥0∞) < ftime x (dual K) (shiftT l i₀) := ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hr1)
    obtain ⟨q, ⟨⟨f1, f2⟩, f3⟩, f4⟩ : ∃ q : ℚ, ((x.state.chart (pt (X.η (qt q))) ∈ U ∧ X.η (qt q) ∈ H) ∧ (qt q : ℝ≥0∞) < ftime x (dual K) (shiftT l i₀)) ∧ 0 < qt q := by
      obtain ⟨O, hO1, hO2, hO3⟩ := eventually_nhds_iff.1 (((e1.and e2).and e3).and (lt_mem_nhds hr0))
      obtain ⟨q, hq⟩ := qt_dense.exists_mem_open hO2 ⟨r, hO3⟩
      exact ⟨q, hO1 _ hq⟩
    refine ⟨_, f1, ?_⟩
    obtain ⟨g1, g2, g3⟩ := cap_tip (capP_caps hi₀ l n (q := qt q)) a1.path he rfl hr f4 f3 f2
    obtain ⟨hsub, ht⟩ := a4 x.index (l.length + n) q i₀ hi₀ ha (n + 1)
    replace ht := (ht g1 g2).2.2.1
    have g4 : (runOf (dual K) (after (capP V x.index i₀ (l.length + n) (qt q)) l) c (n + 1)).state.past.finish = x.state.chart (pt (X.η (qt q))) := g3
    rw [(N7_3Fin.map_facts hsub hex).2.1, g4] at ht
    rw [m3]
    exact ⟨_, ht, hee _⟩
  · intro n i he hidx hr ih x hx hx'
    obtain ⟨i₀, hi₀, rfl⟩ := hsome hidx
    set y := runOf (dual K) (after V l) c n with hy
    have hlive : y.state.done = false := (exists_turn he).1
    obtain ⟨q, f, θ, hAt⟩ := a1.exists_at hlive
    have hi : shiftT l i₀ ∈ after V l := List.mem_of_getElem? hidx
    have hin : c.state.chart y.state.past.finish ∉ half := fun h => hr ⟨hlive, ready_of c hk hAt.fit (by
      have h5 : (c.state.chart ∘ y.state.chart) (pt 0) = q.finish := hAt.fit.geo.tip
      rw [← h5]
      have h6 : y.state.chart (pt 0) = y.state.past.finish := ((a1.path.st n).live hlive).1.geo.tip
      show c.state.chart (y.state.chart (pt 0)) ∈ half
      rw [h6]; exact h) hi⟩
    obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, p ≠ 0 ∧ y.state.past.finish = realPt p := by
      rcases N7_3Fin.closed_cases (a1.sub n (N7_3Fin.finish_mem _)) with h | h | ⟨p, h⟩
      · exact absurd (a1.fit.geo.up h).1 hin
      · exact absurd (h ▸ N7_3Fin.finish_mem y.state.past) ((a1.path.st n).live hlive).1.geo.fin
      · refine ⟨p, fun e => hin ?_, h⟩
        rw [h, e, N7_3Fin.realPt_zero, a1.fit.geo.tip]; exact htip
    obtain ⟨s, hs⟩ := N19_2.exists_side hp0
    obtain ⟨N, hE⟩ : ∃ N, Run (dual K) C (clean (w.outerSteps K)) (N47_2Fin.Pie.root d) (ext s) c (centeredOut (dual K) g) N 0 (foreverTurn s.θ s) :=
      Prg.hat_run (pl := []) (j := 0) (i := foreverTurn s.θ s) (a3 s ha) le_rfl
    have hWk : d.walks K w g s = (runOf (dual K) (ext s) c N).state.past := walks_eq hE.done
    have hpT : realPt p ∈ (T.map exchange).trace := ih (hp ▸ N7_3Fin.finish_mem _)
    have hpW := real_wall b3 hs hpT
    rw [hWk] at hpW
    have hP2 := a2 _ i₀ hi₀ ha
    rw [after_hat] at hP2
    have hang : |(shiftT l i₀).θ| ≤ π / 2 := hVa i₀ (List.mem_of_getElem? hi₀)
    rcases stage_cover a1 hP2 hidx hang hE hbv hb htip hlive rfl hr hs hp hpW hx hx' with h | h
    · exact ih h
    · rw [← hWk] at h
      have hB : (d.walks K w g s).trace ⊆ (T.map exchange).trace := by
        cases s
        · exact b3.2.2.2.2.2.2.2.2.1.1
        · exact b3.2.2.2.2.2.2.2.2.2.1.1
      exact hB h

/-- **InStep.** -/
theorem inStep : InStep := by
  intro h42 D K w u p d hc hs _ hd
  have hK : 4 < K := by linarith [hc.hK]
  obtain ⟨hPc, hPi, hPb, hPp⟩ := placeStep d u hc.hu hd.1 hd.2.1
  have hbd : ∀ᵐ g ∂(w.field K).restrict {g | d.available K w g}, N47_2Fin.firstAt (d.slit K w g) K (d.place u) (boundary d K w u g) :=
    (h42 K w disc _ _ d.e (roundIn u) d.x d.plan hK hc.hw.1 (strip_roundIn hc.hu) hd.1 hd.2.1 (fun _ => hc.hw) hd.2.2.1 hd.2.2.2).2.1
  have hV : BoundaryPlan.strict (PV p D d u) := by
    have h1 := take_strict hc hs hd (PV p D d u).length
    rwa [List.take_of_length_le (Nat.le_succ _)] at h1
  filter_upwards [ae_fine hc hd, runs_in h42 hK hc.hw hd hV, slit_chord h42 hK hc.hw hd, ae_imp_of_ae_restrict hbd] with g a1 a2 a3 a4 ha
  have hF := a1 ha
  have hg := hF.geo
  obtain ⟨N, hN, -⟩ := hF.outcome hK hc hd
  obtain ⟨-, b2, b3, b4, b5⟩ := a4 ha
  have hFc : ContinuousOn (d.place u ∘ (d.slit K w g).state.chart) (closure half) := hPc.comp hg.cont hg.maps
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hexm := N17_2Raw.mapsTo_exchange
  have hZ : p.path D K w u g d = (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).state.past.map
      (d.place u ∘ (d.slit K w g).state.chart) := by unfold HitProgram.path; rw [hN]; rfl
  have hX : cut d K w u g = (N47_2Fin.tipChord (d.slit K w g) K).map (d.place u ∘ (d.slit K w g).state.chart ∘ exchange) := by
    have hd1 := (N7_3Fin.map_facts hg.sub hPc).2.1
    rw [hd1] at b4
    exact b4
  have hsub : (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).state.past.trace ⊆ closure half := (hF.path.st N).tame.sub
  rw [hZ, hX, (N7_3Fin.map_facts hsub hFc).2.2, (N7_3Fin.map_facts (f := d.place u ∘ (d.slit K w g).state.chart ∘ exchange) (a3 ha) (hFc.comp hex hexm)).2.2]
  rintro _ ⟨x, hx, rfl⟩
  have h1 := a2 ha N hx
  rw [(N7_3Fin.map_facts (a3 ha) hex).2.2] at h1
  obtain ⟨y, hy, rfl⟩ := h1
  exact ⟨y, hy, rfl⟩

end IGBlueprint.Lib.N47_4Fin
