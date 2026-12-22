import IGBlueprint.Lib.N11_2FinStaTube
import IGBlueprint.Lib.N5_4FinSample
import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N13_1FinLvl

/-!
# Node 11.2, the step `Start`: far marks and the path up to a circle

`path_through`: two stages with the same trace up to a visit of a closed set have the same path up to that set.
`through_reweight`: a change of the weights of marks beyond `5 L + 1` keeps the positivity of all events of the path up
to the circle of radius `L`. The proof is that of `N5_4Fin.land_reweight`, with the circle in place of a landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_2FinSta

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_2FinDefs
open IGBlueprint.Lib.N5_4Fin IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N61_1 InteractingSLE

variable {k : ℝ} {w : Word}

/-- **Infinite lifetime** of a sample. -/
theorem sample_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Drive} {η : Ω → ℝ≥0 → ℂ}
    (S : Sample k w P X η) (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∀ᵐ ω ∂P, (X ω).life = ⊤ := by
  obtain ⟨F, B, hEv⟩ := S.ev
  filter_upwards [hEv.2.2.2.2.2] with ω hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, hT⟩ := hp
  obtain ⟨hW, hV⟩ := S.cont ω
  by_contra hne
  have hT' : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hne
  rcases (zero_le : (0 : ℝ≥0) ≤ (X ω).life.toNNReal).eq_or_lt with h | h
  · refine N15_2.not_threshold_of_neg hL hR 0 _ _ (h0 ?_)
    show (X ω).life = 0
    rw [← hT', ← h]
    rfl
  · refine N15_2.not_threshold_of_neg hL hR ((X ω).W (X ω).life.toNNReal)
      (fun i => (X ω).left w i (X ω).life.toNNReal) (fun i => (X ω).right w i (X ω).life.toNNReal)
      (hT _ h hT' _ _ _ ((Continuous.tendsto ?_ _).mono_left nhdsWithin_le_nhds))
    exact hW.prodMk ((continuous_pi fun (i : Fin w.left.length) => hV .left i.val).prodMk
      (continuous_pi fun (i : Fin w.right.length) => hV .right i.val))

/-- The segment of a generated stage, as a raw curve. -/
theorem seg_raw {a : Stage} (ha : a.generated) (T : ℝ≥0) : ∃ p : RawCurve, a.segment T = Curve.ofRaw p ∧
    ∀ u : unitInterval, p u = pt (a.η ((T : ℝ) * u).toNNReal) :=
  ⟨⟨fun u => pt (a.η ((T : ℝ) * u).toNNReal), OnePoint.continuous_coe.comp
    ((N2_5.continuous_eta_of_generated ha).comp (by fun_prop))⟩, N17_2Chart.ofFun_eq fun _ => rfl, fun _ => rfl⟩

theorem seg_visit {K : Set Sph} {a : Stage} (ha : a.generated) (T : ℝ≥0) :
    a.segment T ∈ (N15_4Fin.setStop K).hits ↔ ∃ s ≤ T, pt (a.η s) ∈ K := by
  obtain ⟨p, e, hp⟩ := seg_raw ha T
  have h1 : (a.segment T).trace = range p := by rw [e, N19_2.trace_ofRaw]
  constructor
  · rintro ⟨u, hu⟩
    have h2 : (a.segment T).rep u ∈ (a.segment T).trace := N17_2Chart.rep_mem_trace _ u
    rw [h1] at h2
    obtain ⟨v, hv⟩ := h2
    refine ⟨((T : ℝ) * v).toNNReal, Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.2 v.2.2), ?_⟩
    rw [← hp v, hv]; exact hu
  · rintro ⟨s, hs, h⟩
    have hv : (s : ℝ) / T ∈ unitInterval := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hs) T.2⟩
    have h2 : p ⟨_, hv⟩ = pt (a.η s) := by
      rw [hp]
      show pt (a.η ((T : ℝ) * ((s : ℝ) / T)).toNNReal) = _
      rcases eq_or_ne T 0 with h0 | h0
      · have : s = 0 := le_antisymm (h0 ▸ hs) bot_le
        rw [h0, this]; simp
      · rw [mul_div_cancel₀ _ (by exact_mod_cast h0), Real.toNNReal_coe]
    have h3 : pt (a.η s) ∈ (a.segment T).trace := by rw [h1, ← h2]; exact mem_range_self _
    obtain ⟨x, hx, ex⟩ := h3
    exact ⟨⟨x, hx⟩, by rw [← N17_2Chart.run_coe, ex]; exact h⟩

/-- **The path up to a closed set depends only on the trace up to a visit.** -/
theorem path_through {K : Set Sph} (hK : IsClosed K) {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hal : a.life = ⊤) (hbl : b.life = ⊤) {T : ℝ≥0} (hT : pt (a.η T) ∈ K) (h : ∀ s ≤ T, b.η s = a.η s) :
    b.path.through K = a.path.through K := by
  have hS := N15_4Fin.setStop_valid hK
  have e : b.segment T = a.segment T := by
    obtain ⟨p, e1, hp⟩ := seg_raw ha T
    obtain ⟨q, e2, hq⟩ := seg_raw hb T
    rw [e1, e2]
    refine congrArg _ (ContinuousMap.ext fun u => ?_)
    rw [hp, hq, h _ (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.2 u.2.2))]
  have hh : a.segment T ∈ (N15_4Fin.setStop K).hits := (seg_visit ha T).2 ⟨T, le_rfl, hT⟩
  have h1 := (cut_segment hS ha hal hh).2
  have h2 := (cut_segment hS hb hbl (t := T) (by rw [e]; exact hh)).2
  rw [e] at h2
  exact h2.trans h1.symm

/-- The first time on the circle. -/
theorem first_circ {L : ℝ} (hL : 0 < L) {f : ℝ≥0 → ℂ} (hf : Continuous f) (h0 : f 0 = 0) {t : ℝ≥0} (ht : ‖f t‖ = L) :
    ∃ T : ℝ≥0, ‖f T‖ = L ∧ ∀ s ≤ T, ‖f s‖ ≤ L := by
  set A : Set ℝ≥0 := {s | ‖f s‖ = L} with hA
  have hAc : IsClosed A := isClosed_eq hf.norm continuous_const
  have hT : sInf A ∈ A := hAc.csInf_mem ⟨t, ht⟩ (OrderBot.bddBelow _)
  refine ⟨sInf A, hT, fun s hs => ?_⟩
  by_contra hlt
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (zero_le : 0 ≤ s) hf.norm.continuousOn
    (show L ∈ Icc ‖f 0‖ ‖f s‖ from ⟨by rw [h0, norm_zero]; exact hL.le, (not_le.1 hlt).le⟩)
  have h1 : s = u := le_antisymm (hs.trans (csInf_le (OrderBot.bddBelow _) hu')) hu.2
  exact hlt (by rw [h1]; exact le_of_eq hu')

theorem met_circ {L : ℝ} (hL : 0 < L) : N13_1Fin.Met (circ L) where
  shut := circ_closed L
  off := by
    rintro ⟨z, hz, e⟩
    rw [N13_1Fin.pt_injective e, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact hL.ne hz
  hit := fun c hc => by
    obtain ⟨u, hu, h⟩ := (N13_1Fin.met_first N7_3Fin.Emb.id rfl (-Real.log L)).hit c hc
    refine ⟨u, hu, ?_⟩
    rw [← circ_level hL]
    have := h.2
    rwa [neg_neg] at this

section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Drive} {η : Ω → ℝ≥0 → ℂ}

/-- **The law of the path of a sample.** -/
theorem sample_law (hk : ordinary k) (hw : w.ready) (S : Sample k w P X η) :
    ∃ f : Ω → Curve, Measurable f ∧ chordal k w = P.map f ∧ ∀ᵐ ω ∂P, f ω = Stage.path ⟨X ω, η ω⟩ := by
  obtain ⟨F', B, hE⟩ := S.ev
  have hm : Measurable fun ω => (X ω).killed w := N2_1.measurable_killed w S.mX fun ω => S.cont ω
  refine ⟨fun ω => pathOf ((X ω).killed w), measurable_pathOf.comp hm, ?_, ?_⟩
  · rw [N6_1.chordal_eq_of_evolves hk.1 hw.1 hE, Measure.map_map measurable_pathOf hm]
    rfl
  · filter_upwards [S.ae_path] with ω hω
    exact pathOf_killed (a := ⟨X ω, η ω⟩) w hω.1 (S.cont ω).1 hω.2.1

end

/-- **The path up to a circle under a change of the weights of far marks.** -/
theorem through_reweight (hk : ordinary k) (hw : w.ready) {v : Word} (hv : v.ready)
    (hl : w.left.length = v.left.length) (hr : w.right.length = v.right.length)
    (hxL : ∀ i, v.xL (Fin.cast hl i) = w.xL i) (hxR : ∀ i, v.xR (Fin.cast hr i) = w.xR i) {L : ℝ} (hL : 0 < L)
    (hfL : ∀ i, v.ρL (Fin.cast hl i) ≠ w.ρL i → w.xL i ≤ -(5 * L + 1))
    (hfR : ∀ i, v.ρR (Fin.cast hr i) ≠ w.ρR i → 5 * L + 1 ≤ w.xR i)
    (hwL : -2 < ∑ i, min (w.ρL i) 0) (hwR : -2 < ∑ i, min (w.ρR i) 0)
    (hvL : -2 < ∑ i, min (v.ρL i) 0) (hvR : -2 < ∑ i, min (v.ρR i) 0)
    (hmid : ∀ᵐ c ∂chordal k w, Middle c) {G : Set Curve} (hG : MeasurableSet G)
    (hpos : chordal k w {X | X.through (circ L) ∈ G} ≠ 0) : chordal k v {X | X.through (circ L) ∈ G} ≠ 0 := by
  have hE : MeasurableSet {X : Curve | X.through (circ L) ∈ G} := N37_3.measurable_through (circ_closed L) hG
  obtain ⟨Ω, mΩ, P, X, η, S⟩ := exists_sample hk.1 hw.1
  obtain ⟨Q, X', η', hPQ, S', hag⟩ := S.reweight hk.1 hw hv.1 hl hr hxL hxR
    (fun i hi => by have := hfL i hi; linarith) (fun i hi => by have := hfR i hi; linarith)
    one_pos (L ^ 2).toNNReal
  obtain ⟨f, hfm, hf, hfe⟩ := sample_law hk hw S
  obtain ⟨g, hgm, hg, hge⟩ := sample_law hk hv S'
  rw [hf] at hmid
  rw [hf, Measure.map_apply hfm hE] at hpos
  rw [hg, Measure.map_apply hgm hE]
  refine fun h0 => hpos ?_
  refine measure_mono_null_ae ?_ (hPQ h0)
  filter_upwards [S.ae_path, hag, hPQ.ae_le S'.ae_path, hfe, hPQ.ae_le hge, ae_of_ae_map hfm.aemeasurable hmid,
    sample_top S hwL hwR, hPQ.ae_le (sample_top S' hvL hvR)] with ω hω hagω hω' ef eg hm htop htop' hin
  obtain ⟨hgen, hW0, b, hp⟩ := hω
  obtain ⟨hgen', hW0', -⟩ := hω'
  have hWc := (S.cont ω).1
  have hWc' := (S'.cont ω).1
  rw [ef] at hm
  obtain ⟨t, ht⟩ := exists_hit (N15_4Fin.setStop_valid (circ_closed L)) hgen htop (N13_1Fin.live_of (met_circ hL) hm)
  obtain ⟨t₁, -, z, hz, ez⟩ := (seg_visit hgen t).1 ht
  obtain ⟨T, hT, hball⟩ := first_circ hL (N2_5.continuous_eta_of_generated hgen) hgen.1.1 (t := t₁) (by
    rw [← N13_1Fin.pt_injective ez]; exact mem_sphere_zero_iff_norm.1 hz)
  have hball' : ∀ s ≤ T, η ω s ∈ closedBall (0 : ℂ) L := fun s hs => mem_closedBall_zero_iff.2 (hball s hs)
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < (X ω).life := fun s => by rw [htop]; exact ENNReal.coe_lt_top
  have hW5 : ∀ t < T, |(X ω).W t| ≤ 5 * L := fun t ht =>
    abs_W_le_of_trace (a := ⟨X ω, η ω⟩) hgen hWc hW0 (hlt t) hL fun s hs => hball' s (hs.trans ht.le)
  have hT2 : T ≤ (L ^ 2).toNNReal := by
    have := time_le_of_trace (a := ⟨X ω, η ω⟩) hgen hWc hW0 (hlt T) hL hball'
    refine NNReal.coe_le_coe.1 ?_
    rw [Real.coe_toNNReal _ (sq_nonneg L)]
    linarith [T.coe_nonneg]
  have hpu := hp.isSLEPathUpTo (le_refl (X ω).life)
  obtain ⟨-, hW'⟩ := hagω T hT2 (hlt T).le fun t ht => by
    have hWt := abs_le.1 (hW5 t ht)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h2 : (X ω).left w i t ≤ w.xL i := LocalExt.vL_le_of_lt hpu i (hlt t)
      have h3 := hfL i hi
      exact le_trans (by linarith) (le_abs_self _)
    · have h2 : w.xR i ≤ (X ω).right w i t := LocalExt.le_vR_of_lt hpu i (hlt t)
      have h3 := hfR i hi
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  have he := eta_congr (a := ⟨X' ω, η' ω⟩) (b := ⟨X ω, η ω⟩) hgen' hWc' hW0' hgen hWc hW0
    (by rw [htop']; exact le_top) (hlt T).le hW'
  have key := path_through (circ_closed L) (a := ⟨X ω, η ω⟩) (b := ⟨X' ω, η' ω⟩) hgen hgen' htop htop' (T := T)
    ⟨_, mem_sphere_zero_iff_norm.2 hT, rfl⟩ he
  show (g ω).through (circ L) ∈ G
  have hin' : (f ω).through (circ L) ∈ G := hin
  rw [eg, key, ← ef]
  exact hin'

end IGBlueprint.Lib.N11_2FinSta
