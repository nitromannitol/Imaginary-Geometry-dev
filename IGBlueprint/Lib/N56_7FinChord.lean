import IGBlueprint.Lib.N56_7FinCrit
import IGBlueprint.Lib.N38_5FinArm
import IGBlueprint.Lib.N17_3Fin
import IGBlueprint.Lib.N15_2Fill

/-!
# Node 56.7: a chord with two weights above the critical one visits no boundary point twice

Given its two walls, the chord is a chain of critical chords in the gaps. Its real points are on the walls, so they are a
null set `N` which is known with the walls. This set is null in the chart of every gap (`null_pull`), so no piece visits a
point of `N` twice (`crit_null`), and all visits of a repeated point are in one piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Rep (ccl)
open IGBlueprint.Lib.N38_1Fin (Vis Many chartStep vis_trace visits_of_many)
open IGBlueprint.Lib.N38_5Fin (part_vis map_ident crit_map crit_prob fixedStep)
open IGBlueprint.Lib.N17_3Fin

attribute [-instance] curveTopology

variable {K : ℝ} {L R c : Curve} {ζ : Sph}

local notation "cl" => closure (half : Set Sph)

/-- The real points of the walls. -/
def wallSet (L R : Curve) : Set ℝ := {x | realPt x ∈ L.trace ∨ realPt x ∈ R.trace}

theorem between_sub {p q : Sph} (h : c.precedes p q) : (c.between p q).trace ⊆ c.trace := by
  obtain ⟨h1, h2, h3⟩ := h
  show (c.part (c.firstTime {p}) (c.firstTime {q})).trace ⊆ _
  rw [N15_1.trace_part c (N17_2Step.firstTime_spec h1).1.1 h3 (N17_2Step.firstTime_spec h2).1.2]
  rintro _ ⟨s, -, rfl⟩; exact N9_8.run_mem_trace c s

/-- **A repeated real point is on a wall and is repeated by one piece.** -/
theorem gap_twice (h : frontierOrder L R c) (hc : c.trace ⊆ cl) {x : ℝ} (hm : Many c 2 (realPt x)) :
    x ∈ wallSet L R ∧ ∃ C : Chamber, C.gap L R ∧ Many (C.piece c) 2 (realPt x) := by
  have hz : realPt x ∈ c.trace := by
    obtain ⟨δ, -, hv⟩ := hm; exact vis_trace hv (by norm_num)
  have h1 : realPt x ∉ L.trace ∩ R.trace := fun hZ => by
    have h3 := visits_of_many hm
    rw [h.2.2.2.2.2.2.2.2.2.2.2.1 _ hZ] at h3
    norm_num at h3
  obtain ⟨C, ⟨hC, k1, k2⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2 _ ⟨hz, h1⟩
  have hC' : C.gap L R := hC
  have k3 := (h.2.2.2.2.2.2.2.1.1 C hC).2
  refine ⟨?_, C, hC, ?_⟩
  · have ho : IsOpen C.U := (chart_spec hC'.1).1.1.1.2.1.1
    have h2 : realPt x ∈ frontier C.U := by
      rw [ho.frontier_eq]
      exact ⟨k1, fun hU => N7_3Fin.realPt_not_half x (N17_1Fin.gap_half hC' hU)⟩
    obtain ⟨-, -, p1, p2, p3, -⟩ := hC'
    rw [p3] at h2
    exact h2.imp (fun h => between_sub p1 h) fun h => between_sub p2 h
  · obtain ⟨δ, hδ, hv⟩ := hm
    refine ⟨δ, hδ, ?_⟩
    have h1 := part_vis (G := id) (ζ := realPt x) hc continuousOn_id (injOn_id _) k3.2.2.1 (hc hz) k2 (by norm_num : 1 ≤ 2)
      (by rw [map_ident]; exact hv)
    rwa [map_ident] at h1

/-- **A critical chord in a chart visits no point of a real null set twice.** -/
theorem chart_null (hK : narrow K) {f : SphereMap} {U : Region} {p q : Sph} (hf : StripChart f U p q) (hU : U ⊆ half)
    {N : Set ℝ} (hN : volume N = 0) : ∀ᵐ d ∂inChart f (critical K), ∀ x ∈ N, ¬ Many d 2 (realPt x) := by
  have := crit_prob hK
  refine N19_1Cor.frame_ae (crit_map hK hf.1.1.2) ?_
  filter_upwards [crit_null hK (null_pull hf hU hN), fixedStep K hK pole N17_2Far.pole_mem_frontier,
    (scaled_crit hK).trace] with c h1 h2 h3 x hx hm
  have h4 : realPt x ∈ (c.map f).trace := by
    obtain ⟨δ, -, hv⟩ := id hm; exact vis_trace hv (by norm_num)
  rw [N6_4Fin.trace_map_on ccl h3 hf.1.1.2] at h4
  obtain ⟨ξ, h5, h6⟩ := h4
  rw [← h6, chartStep f c hf.1.1.2 hf.2 h3 ξ (h3 h5) 2] at hm
  rcases N5_2Fin.closure_half_cases' (h3 h5) with h7 | rfl | ⟨t, rfl⟩
  · exact N7_3Fin.realPt_not_half x (hU (h6 ▸ hf.1.1.1.2.2.1.mapsTo h7))
  · exact h2 hm
  · exact h1 t ⟨x, hx, h6⟩ hm

/-- The real points of a random curve which avoids each real point are null. -/
theorem trace_null {Q : Measure Curve} [SFinite Q] (h : ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂Q, realPt x ∉ c.trace) :
    ∀ᵐ c ∂Q, volume {x : ℝ | realPt x ∈ c.trace} = 0 := by
  have hm : MeasurableSet {q : ℝ × Curve | realPt q.1 ∉ q.2.trace} := by
    have e : {q : ℝ × Curve | realPt q.1 ∉ q.2.trace} = {q | Vis q.2 0 1 (realPt q.1)}ᶜ := by
      ext q
      refine not_congr ⟨fun ⟨t, ht, he⟩ => ?_, fun hv => vis_trace hv one_pos⟩
      exact ⟨fun _ => ⟨t, ht⟩, monotone_const, fun _ _ => (N17_2Chart.run_coe _ ⟨t, ht⟩).symm.trans he,
        fun i hi => absurd hi (by omega)⟩
    rw [e]
    exact ((N38_1Fin.isClosed_vis 0 1).preimage (continuous_snd.prodMk
      (N8_1Fin.continuous_realPt.comp continuous_fst))).measurableSet.compl
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ c ∂Q, realPt x ∉ c.trace := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx using h x hx
  filter_upwards [(Measure.ae_ae_comm hm).1 h1] with c hc
  exact measure_eq_zero_iff_ae_notMem.2 hc

/-- The absence of repeated real points is a measurable event. -/
theorem measurable_none : MeasurableSet {c : Curve | ∀ x : ℝ, ¬ Many c 2 (realPt x)} := by
  have h1 : ∀ j : ℕ, MeasurableSet {c : Curve | ∃ x : ℝ, (1 : ℝ) * x ∈ (univ : Set ℝ) ∧
      Vis c (1 / ((j : ℝ) + 1)) 2 (realPt x)} := fun j =>
    (measurable_dil isOpen_univ).preimage (measurable_const.prodMk measurable_id)
  convert (MeasurableSet.iUnion h1).compl using 1
  ext c
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_univ, true_and, not_exists]
  constructor
  · exact fun h j x hv => h x ⟨_, by positivity, hv⟩
  · rintro h x ⟨δ, hδ, hv⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    exact h j x (vis_scale hj.le hv)

/-- The chord read from `∞`. -/
theorem chord_flip (hK : narrow K) {l r : ℝ} (hl : crit K < l) (hr : crit K < r) :
    ∀ᵐ c ∂inChart exchange (adjLaw K l r), ∀ x : ℝ, ¬ Many c 2 (realPt x) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk := flow_dual hK
  have hc := N38_4Fin.crit_gt hK
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := N17_1Fin.exists_frame hK.1 (duo_valid (K := K) (l := l) (r := r))
    (N7_1.legal_adj (by linarith) (by linarith)) (duo_word hK0)
  obtain ⟨p1, p2⟩ := wall_legal hK .left hl.le hr.le (by simp) fun _ => hr
  obtain ⟨q1, q2⟩ := wall_legal hK .right hl.le hr.le (fun _ => hl) (by simp)
  have w1 := wall_word (K := K) (l := l) (r := r) .left
  have w2 := wall_word (K := K) (l := l) (r := r) .right
  obtain ⟨Γ, ζ, f1, f2⟩ := first_line hK F .left (by rw [w1]; exact N7_1.legal_adj p1 p2)
  obtain ⟨Δ, ξ, g1, g2⟩ := first_line hK F .right (by rw [w2]; exact N7_1.legal_adj q1 q2)
  have m1 := line_law hK p1 p2 w1 f1
  have m2 := line_law hK q1 q2 w2 g1
  have hw : ∀ᵐ ω ∂P, N17_3Fin.Walls K (duo K l r) X E (fun ω => (lineOf Γ ζ ω, lineOf Δ ξ ω)) ω := by
    filter_upwards [f2, g2, F.front (by linarith [hK.1])] with ω a1 a2 ⟨L, R, a3, a4, a5⟩
    obtain rfl := front_line a1.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a4 ▸ a1.2.2)
    obtain rfl := front_line a2.1 ⟨a3.order.2.1, a3.order.2.2.2.1⟩ (a5 ▸ a2.2.2)
    exact ⟨a1.1, a2.1, a3, a4, a5⟩
  have hv : ∀ᵐ ω ∂P, N17_1Fin.Lined K (duo K l r) E ω := by
    filter_upwards [f2, g2, hw] with ω a1 a2 a3
    exact ⟨fun p hp hn => absurd (a2.2.1 (a3.2.2.2.2.symm ▸ hp)) hn,
      fun p hp _ hn => absurd (a1.2.1 (a3.2.2.2.1.symm ▸ hp)) hn⟩
  have hA := m1.1.prodMk m2.1
  obtain ⟨θ, hθ, e1, e2, e3⟩ := frame_pair hK F hv hA hw
  set Λ := P.map fun ω => (lineOf Γ ζ ω, lineOf Δ ξ ω) with hΛ
  have : IsProbabilityMeasure Λ := (Measure.isProbabilityMeasure_map_iff hA).2 inferInstance
  have hQ : IsProbabilityMeasure (adjLaw K l r) := N3_2.prob_adj hK0 _ _
  have hsc := scaled_adj hK l r
  have hec := N17_2Rev.continuous_exchange
  have hexm : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap hec
  have hex : IsProbabilityMeasure (inChart exchange (adjLaw K l r)) :=
    (Measure.isProbabilityMeasure_map_iff hexm.aemeasurable).2 hQ
  have t1 : ∀ᵐ c ∂inChart exchange (adjLaw K l r), c.trace ⊆ cl :=
    N19_1Rep.ae_inChart hsc.trace hec.continuousOn N3_2.mapsTo_exchange
  have t2 : ∀ᵐ c ∂inChart exchange (adjLaw K l r), volume {x : ℝ | realPt x ∈ c.trace} = 0 := by
    refine trace_null fun x hx => ?_
    obtain ⟨s, hs⟩ := N5_3Fin.ray_cases (neg_ne_zero.2 (inv_ne_zero hx))
    have h1 := (N15_2Fill.n15_2 K l r hK (by linarith) (by linarith) s).2 (by cases s; exacts [hl, hr]) _
      ⟨_, hs, rfl⟩
    refine N19_1Cor.frame_ae hexm.aemeasurable (h1.mono fun c h2 h3 => h2 ?_)
    rw [N6_3Fin.map_trace_of hec] at h3
    obtain ⟨z, hz, he⟩ := h3
    have h4 := congrArg exchange he
    rw [N3_2.exchange_exchange, N9_4Fin.exch_real hx] at h4
    exact h4 ▸ hz
  have hm : Measurable (Prod.snd : (Curve × Curve) × Curve → Curve) := measurable_snd
  have h1 := t1.and t2
  rw [show inChart exchange (adjLaw K l r) = _ from e1.symm] at h1 ⊢
  refine AeFactor.ae_map_of_ae hm ?_
  have h2 := Measure.ae_ae_of_ae_compProd ((ae_of_ae_map hm.aemeasurable h1).and e3)
  refine (Measure.ae_compProd_iff (p := fun z : (Curve × Curve) × Curve => ∀ x : ℝ, ¬ Many z.2 2 (realPt x)) ?_).2 ?_
  · exact measurable_none.preimage measurable_snd
  filter_upwards [h2, e2] with a h3 h4
  obtain ⟨c₀, ⟨-, h5⟩, h6⟩ := h3.exists
  have hN : volume (wallSet a.1 a.2) = 0 := by
    refine measure_mono_null ?_ h5
    rintro x (hx | hx)
    · exact h6.2.2.2.2.2.2.2.2.1.1 hx
    · exact h6.2.2.2.2.2.2.2.2.2.1.1 hx
  have hcount := tiled_countable h6.2.2.2.2.2.2.2.1
  have h7 : ∀ᵐ c ∂θ a, ∀ C ∈ {C : Chamber | C.gap a.1 a.2}, ∀ x ∈ wallSet a.1 a.2, ¬ Many (C.piece c) 2 (realPt x) := by
    refine (ae_ball_iff hcount).2 fun C hC => ?_
    have hC' : C.gap a.1 a.2 := hC
    obtain ⟨b1, b2⟩ := h4.1 C hC
    have h8 := chart_null hK (chart_spec hC'.1) (N17_1Fin.gap_half hC') hN
    change (θ a).map C.piece = inChart C.chart (critical K) at b2
    rw [← b2] at h8
    exact MeasureTheory.ae_of_ae_map b1 h8
  filter_upwards [h7, h3] with c h8 ⟨⟨h9, _⟩, h10⟩ x hx
  obtain ⟨k1, C, k2, k3⟩ := gap_twice h10 h9 hx
  exact h8 C k2 x k1 k3

/-- **A chord with two weights above the critical one visits no real point other than `0` twice.** -/
theorem chord_once (hK : narrow K) {l r : ℝ} (hl : crit K < l) (hr : crit K < r) :
    ∀ᵐ c ∂adjLaw K l r, ∀ x : ℝ, x ≠ 0 → ¬ Many c 2 (realPt x) := by
  have hec := N17_2Rev.continuous_exchange
  have hexm : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap hec
  filter_upwards [MeasureTheory.ae_of_ae_map hexm.aemeasurable (chord_flip hK hl hr), (scaled_adj hK l r).trace]
    with c h1 h2 x hx hm
  refine h1 (-x⁻¹) ?_
  rw [← N9_4Fin.exch_real hx]
  have hi : Function.Injective exchange := fun a b h => by
    rw [← N3_2.exchange_exchange a, h, N3_2.exchange_exchange]
  exact (chartStep exchange c hec.continuousOn hi.injOn h2 _ (N9_8.realPt_mem_closure_half x) 2).2 hm

end IGBlueprint.Lib.N56_7Fin
