import IGBlueprint.Lib.N6_5Avoid
import IGBlueprint.Lib.N6_5FirstCaseMain
import IGBlueprint.Lib.StrongMarkovWord
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N4_6LaunchMatch
import IGBlueprint.Lib.N6_4IntThrough
import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.Lib.N15_4SurvivingBank
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N6_3Leg
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N6_3Arg
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.S04Local

/-!
# Node 6.5, part 10: initial-pocket and terminal-pocket positive-probability couplings

In the proof of Proposition 6.5 (`IG.tex:2641–2657`), when an end (`pt 0` or `pole`) does NOT have
cofinal right visits, the two holders `x₁, x₂` (which agree near that end) each have an end right
pocket `p₁, p₂` touching that end.

* `restart_word_legal`: the strong Markov restart property at a valid `PrefixStop` (`c0 ∉ S.hits`)
  for ANY legal word `w` (discharging `GoodSt` and `wordM` via `N61_1.life_eq_top_of_legal`,
  without needing `-2 < ∑ min ρ 0`), with the restarted word `segWord w c` legal a.s.
* `pos_avoid_after_cut`: for any compact crosscut `E ⊆ closure half` separating `pt 0` from `pole`
  whose real intersection is a finite set of nonzero points, conditional on the first-hit prefix
  `c.through E`, the continuation `c.after (c.through E)` avoids `realPt '' [-M, 0]` with strictly
  positive probability a.s. (using `restart_word_legal`, `N4_1.closed_inverse_at_surviving_real`,
  and `N6_5Avoid.pos_miss_left_Icc`).
* `initial_pocket_transition_equiv`: given simple half-chords `x₁, x₂` agreeing on an initial arc
  and initial right pockets `p₁, p₂`, the transition chart `Φ = p₂.chart⁻¹ ∘ p₁.chart` is a valid
  `Launch` on a small concentric semicircular `Nest`, so `n4_1` yields `Equivalent` laws of the
  stopped prefixes `Yᵢ.through K_cut`.
* `initial_pocket_couple`: produces a probability measure `J` on `Curve × Curve` with marginals
  `≪ inChart p₁.chart (chordal k v₁)` and `≪ inChart p₂.chart (chordal k v₂)` giving strictly
  positive mass to pairs `(y₁, y₂)` agreeing on a nontrivial initial arc whose suffixes avoid
  `closure (.left.physicalRay)`.
* `terminal_pocket_couple`: the symmetric coupling for terminal right pockets at `pole`, reduced
  to `initial_pocket_couple` via the circle-inversion involution `c ↦ (changeEnds c).map mirror`
  and `firstCase_direct`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

@[simp] private theorem elim_pt {α : Type} (z : ℂ) (d : α) (f : ℂ → α) :
    OnePoint.elim (pt z) d f = f z := rfl

@[simp] private theorem value_pt (z : ℂ) : value (pt z) = z := rfl

/-! ### Local helper lemmas -/

private theorem ac_map_aemeasurable {μ ν : Measure Curve} {f : Curve → Curve}
    (h : μ ≪ ν) (hf : AEMeasurable f ν) : μ.map f ≪ ν.map f := by
  rw [Measure.map_congr (h.ae_le hf.ae_eq_mk), Measure.map_congr hf.ae_eq_mk]
  exact h.map hf.measurable_mk

private theorem trace_map_of_continuousOn {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).trace = f '' c.trace := by
  rw [N17_2Chart.map_eq hK hc hf, N4_1.trace_ofRaw, N4_1.trace_eq_range]
  ext z; constructor
  · rintro ⟨u, rfl⟩; exact ⟨c.rep u, ⟨u, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩

private theorem start_map {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).start = f c.start := by
  rw [N17_2Chart.map_eq hK hc hf, N4_3Rep.start_ofRaw]
  show f (c.rep 0) = f c.start
  rw [N7_1C.rep_zero]; rfl

private theorem finish_map {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) :
    (c.map f).finish = f c.finish := by
  rw [N17_2Chart.map_eq hK hc hf, N4_3Rep.finish_ofRaw]
  show f (c.rep 1) = f c.finish
  rw [N7_1C.rep_one]; rfl

private theorem simple_map {c : Curve} {f : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hc : c.trace ⊆ K) (hf : ContinuousOn f K) (hinj : InjOn f K)
    (hs : c.Simple) : (c.map f).Simple := by
  rw [N17_2Chart.map_eq hK hc hf]
  refine N4_5B.simple_ofRaw fun u v h => ?_
  exact N7_1C.injective_rep hs (hinj (hc (N17_2Chart.rep_mem_trace c u))
    (hc (N17_2Chart.rep_mem_trace c v)) h)

private theorem trace_ofFun_eq {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    (Curve.ofFun F).trace = F '' unitInterval := by
  let raw : RawCurve := ⟨fun u => F u, hF.comp_continuous continuous_subtype_val Subtype.prop⟩
  rw [N17_2Chart.ofFun_eq (p := raw) fun _ => rfl, N4_1.trace_ofRaw]
  ext z; constructor
  · rintro ⟨u, rfl⟩; exact ⟨u, u.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩

private theorem inverseOn_eq {f : SphereMap} {K : Set Sph} (hinj : InjOn f K)
    {x : Sph} (hx : x ∈ K) {y : Sph} (hy : f x = y) :
    InverseOn f K y = x := by
  have hex : ∃ w, w ∈ K ∧ f w = y := ⟨x, hx, hy⟩
  have hs := Classical.epsilon_spec hex
  exact hinj hs.1 hx (hs.2.trans hy.symm)

private theorem through_of_disjoint {c : Curve} {E : Set Sph} (hd : Disjoint c.trace E) :
    c.through E = c := by
  have h1 : c.firstTime E = 1 := by
    refine le_antisymm (N4_1.firstTime_mem c E).2 (le_csInf ⟨1, mem_insert _ _⟩ ?_)
    rintro t (rfl | ⟨ht, hmem⟩)
    · exact le_rfl
    · exact (Set.disjoint_left.1 hd ⟨t, ht, rfl⟩ hmem).elim
  rw [Curve.through, h1, N1_1.part_zero_one]

private theorem isComp_onSphere {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    IsComp (half \ c.trace) (onSphere p.dom) := by
  obtain ⟨z, hz, hcomp⟩ := hp.2.2.2.1
  have hmem : pt z ∈ half \ c.trace := ⟨N4_5.pt_mem_half hz.1, hz.2⟩
  refine ⟨pt z, hmem, ?_⟩
  have hsub : onSphere p.dom ⊆ half \ c.trace := N6_6Region.dom_in hp
  have hpre : IsPreconnected (onSphere p.dom) :=
    (hcomp ▸ isPreconnected_connectedComponentIn).image pt OnePoint.continuous_coe.continuousOn
  refine Subset.antisymm (hpre.subset_connectedComponentIn ⟨z, hcomp ▸ mem_connectedComponentIn hz, rfl⟩ hsub) ?_
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (N4_1.isOpen_onSphere p.dom)
    ⟨pt z, mem_connectedComponentIn hmem, ⟨z, hcomp ▸ mem_connectedComponentIn hz, rfl⟩⟩ ?_
  rintro w ⟨hwcl, hwc⟩
  exact N6_6Region.dom_closed hp ⟨hwcl, connectedComponentIn_subset _ _ hwc⟩

private theorem heightOf_realPt_inj {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : N3_2.heightOf (realPt x) = N3_2.heightOf (realPt y)) : x = y := by
  have hxS : realPt x ∈ N5_3.sideShore .right := by
    rcases hx.eq_or_lt with rfl | hpos
    · have hseq : Tendsto (fun n : ℕ => realPt (1 / ((n : ℝ) + 1))) atTop (𝓝 (realPt 0)) := by
        have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.comp h0
      exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n =>
        ⟨1 / ((n : ℝ) + 1), by show 0 < (1 : ℝ) * (1 / ((n : ℝ) + 1)); positivity, rfl⟩)
    · exact subset_closure ⟨x, by show 0 < (1 : ℝ) * x; linarith, rfl⟩
  have hyS : realPt y ∈ N5_3.sideShore .right := by
    rcases hy.eq_or_lt with rfl | hpos
    · have hseq : Tendsto (fun n : ℕ => realPt (1 / ((n : ℝ) + 1))) atTop (𝓝 (realPt 0)) := by
        have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.comp h0
      exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n =>
        ⟨1 / ((n : ℝ) + 1), by show 0 < (1 : ℝ) * (1 / ((n : ℝ) + 1)); positivity, rfl⟩)
    · exact subset_closure ⟨y, by show 0 < (1 : ℝ) * y; linarith, rfl⟩
  exact Complex.ofReal_injective (OnePoint.coe_injective (N5_3.shore_height_inj hxS hyS h))

private theorem heightOf_realPt_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    N3_2.heightOf (realPt x) < N3_2.heightOf (realPt y) :=
  N5_3.height_radius_order (by rw [abs_of_nonneg hx, abs_of_pos (hx.trans_lt h)]; exact h)

private theorem heightOf_realPt_lt_of_pos {x : ℝ} (hx : 0 < x) :
    N3_2.heightOf (pt 0) < N3_2.heightOf (realPt x) := by
  have : pt 0 = realPt 0 := by simp [realPt]
  rw [this]; exact heightOf_realPt_lt le_rfl hx

private theorem heightOf_realPt_lt_pole (x : ℝ) :
    N3_2.heightOf (realPt x) < N3_2.heightOf pole := by
  rw [N3_2.height_infty]; exact N3_2.real_height_lt x

private theorem pocketWord_site_mem {p : Pocket} {c : Curve} (hp : p.ofChord c)
    {w : Word} (hw : w.legal) {b : ℝ} {s : Side} {x : ℝ}
    (hx : x ∈ (N5_3.pocketWord p w b).sites s) (hx0 : x ≠ 0) :
    s = p.side ∧ ∃ m ∈ w.atSide p.side, p.atReal x = m.1 := by
  obtain ⟨bv, hmv⟩ := hx
  have hm := N5_3.pocket_atReal_strictMono hp
  set l := N5_3.sortedPullMarks (N5_3.pocketRadius p) (w.atSide p.side)
  have hmem_l : s = p.side ∧ ∃ m0 ∈ l, x = p.side.sign * m0.1 := by
    cases hs : p.side with
    | left =>
      cases s with
      | right =>
        have : (N5_3.pocketWord p w b).atSide .right = [(0, b)] := by simp [N5_3.pocketWord, hs, Word.atSide, Side.select]
        rw [this] at hmv; simp at hmv; exact (hx0 hmv.1).elim
      | left =>
        have : (N5_3.pocketWord p w b).atSide .left = l.map (fun m => (-m.1, m.2)) := by
          simp [N5_3.pocketWord, l, hs, Word.atSide, Side.select]
        rw [this, List.mem_map] at hmv
        obtain ⟨m0, hm0, hme⟩ := hmv
        exact ⟨rfl, m0, hm0, by have := congrArg Prod.fst hme; dsimp at this; simp [Side.sign, ← this]⟩
    | right =>
      cases s with
      | left =>
        have : (N5_3.pocketWord p w b).atSide .left = [(0, b)] := by simp [N5_3.pocketWord, hs, Word.atSide, Side.select]
        rw [this] at hmv; simp at hmv; exact (hx0 hmv.1).elim
      | right =>
        have : (N5_3.pocketWord p w b).atSide .right = l := by
          simp [N5_3.pocketWord, l, hs, Word.atSide, Side.select]
        rw [this] at hmv
        exact ⟨rfl, (x, bv), hmv, by simp [Side.sign]⟩
  obtain ⟨rfl, m0, hm0, hx_eq⟩ := hmem_l
  have hm0_nn : 0 ≤ m0.1 :=
    N5_3.sortedPullMarks_nonneg (N5_3.continuousOn_pocketRadius hp) (N5_3.strictMonoOn_pocketRadius hp hm) hm0
  have hm0_pos : 0 < m0.1 := lt_of_le_of_ne hm0_nn fun h0 => hx0 (by rw [hx_eq, ← h0, mul_zero])
  obtain ⟨v, hv, hrad⟩ :=
    N5_3.sortedPullMarks_source (N5_3.continuousOn_pocketRadius hp) (N5_3.strictMonoOn_pocketRadius hp hm) hm0 hm0_pos
  refine ⟨rfl, v, hv, ?_⟩
  unfold N5_3.pocketRadius at hrad
  rw [← hx_eq] at hrad
  have hbase : p.chart (realPt x) ∈ p.base :=
    ⟨realPt x, ⟨x, by show 0 < p.side.sign * x; rw [hx_eq, ← mul_assoc, N6_6.sign_mul_self, one_mul]; exact hm0_pos, rfl⟩, rfl⟩
  obtain ⟨y, hy, hye⟩ := hp.2.2.2.2.2.1 hbase
  have hat_y : p.atReal x = y := by unfold Pocket.atReal; rw [← hye]; exact Complex.ofReal_re y
  rw [hat_y] at hrad ⊢
  cases hs : p.side with
  | left =>
    rw [hs] at hy hv
    have hy_neg : y < 0 := by have : (0 : ℝ) < (-1 : ℝ) * y := hy; linarith
    have hv_np : v.1 ≤ 0 := N14_1.left_nonpos hw.1 hv
    rw [abs_of_neg hy_neg, abs_of_nonpos hv_np] at hrad; linarith
  | right =>
    rw [hs] at hy hv
    have hy_pos : 0 < y := by have : (0 : ℝ) < (1 : ℝ) * y := hy; linarith
    have hv_nn : 0 ≤ v.1 := N14_1.right_nonneg hw.1 hv
    rw [abs_of_pos hy_pos, abs_of_nonneg hv_nn] at hrad; exact hrad

private theorem pocketWord_cum_zero_of_entry_zero {p : Pocket} {c : Curve} (hp : p.ofChord c)
    (hps : p.side = .right) (hent : p.entry = pt 0) (w : Word) (b : ℝ) :
    (N5_3.pocketWord p w b).cum .right 0 = w.cum .right 0 := by
  have hm := N5_3.pocket_atReal_strictMono hp
  obtain ⟨r1, hr1_eq, hr1_pos⟩ := ((N5_3.eventually_cum (N5_3.pocketWord p w b) .right 0).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, hδ_eq⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (N5_3.eventually_cum w .right 0))
  have hcont_at : ContinuousWithinAt p.atReal (Ioi 0) 0 := by
    have hc1 : ContinuousWithinAt p.chart (closure half) (realPt 0) :=
      hp.2.2.2.2.1.1.1.2 (realPt 0) (N9_8.realPt_mem_closure_half 0)
    have hc2 : ContinuousWithinAt (fun t : ℝ => realPt t) (Ioi 0) 0 :=
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
    have hc3 : ContinuousWithinAt (fun t : ℝ => p.chart (realPt t)) (Ioi 0) 0 :=
      ContinuousWithinAt.comp (g := p.chart) (f := fun t : ℝ => realPt t) hc1 hc2
        (fun t _ => N9_8.realPt_mem_closure_half t)
    have hne : p.chart (realPt 0) ≠ pole := by
      have : p.chart (realPt 0) = p.entry := by
        show p.chart (pt (0 : ℂ)) = p.entry; rfl
      rw [this, hent]; exact OnePoint.coe_ne_infty 0
    have hcv : ContinuousAt (fun z : Sph => (value z).re) (p.chart (realPt 0)) :=
      Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value hne)
    show Tendsto (fun t : ℝ => (value (p.chart (realPt t))).re) (𝓝[Ioi 0] 0)
      (𝓝 ((value (p.chart (realPt 0))).re))
    exact hcv.tendsto.comp hc3.tendsto
  have hat0 : p.atReal 0 = 0 := by
    unfold Pocket.atReal
    have : p.chart (realPt 0) = p.entry := by show p.chart (pt (0 : ℂ)) = p.entry; rfl
    rw [this, hent]; simp [value, pt]
  obtain ⟨η, hη, hη_ball⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hat0 ▸ hcont_at.tendsto) δ hδ
  -- Pick `r ∈ (0, min r1 η)` where BOTH `pocketWord.cum` equals its value at `0` AND `p.atReal r < δ`!
  obtain ⟨r, ⟨hr_eq, hr_lt⟩, hr_pos⟩ :=
    (((N5_3.eventually_cum (N5_3.pocketWord p w b) .right 0).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hη))).and self_mem_nhdsWithin).exists
  have hpos_r : 0 < r := hr_pos
  have h_cum := N5_3.pocketWord_cum_pos hp hm w b hpos_r
  rw [hps] at h_cum
  have hrad_lt : N5_3.pocketRadius p r < δ := by
    unfold N5_3.pocketRadius; rw [hps, Side.sign, one_mul]
    have h := hη_ball hpos_r (by rw [Real.dist_eq, sub_zero, abs_of_pos hpos_r]; exact hr_lt)
    rwa [Real.dist_eq, sub_zero] at h
  have hrad_pos : 0 < N5_3.pocketRadius p r := N5_3.pocketRadius_pos hp hpos_r
  rw [← hr_eq, h_cum]
  exact hδ_eq (by rw [Real.dist_eq, sub_zero, abs_of_pos hrad_pos]; exact hrad_lt) hrad_pos

private theorem dom_of_base_mem {c : Curve} (hs : c.Simple) (hc : halfChord c)
    {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c)
    {x : ℝ} (hx_p : realPt x ∈ p.base) (hx_q : realPt x ∈ q.base) :
    p.dom = q.dom := by
  have hne : realPt x ∉ c.trace := fun hm => Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hx_p hm
  have heq := N6_6Region.region_at (N6_6Region.dom_region hp) (N6_6Region.dom_region hq)
    (N6_6Region.dom_in hp) (N6_6Region.dom_in hq) (N6_6Region.dom_closed hp) (N6_6Region.dom_closed hq)
    hne (N6_6Region.base_closure hp hx_p) (N6_6Region.base_closure hq hx_q)
  exact TopologicalSpace.Opens.ext (set_eq_of_onSphere_eq heq)

private theorem dilation_comp_apply {a b : ℝ} (z : Sph) :
    dilation a (dilation b z) = dilation (a * b) z := by
  cases z using OnePoint.rec with
  | infty =>
    have : ∀ c : ℝ, dilation c OnePoint.infty = OnePoint.infty := fun c => by
      simp [dilation, atInfinity]
    rw [this, this, this]
  | coe w =>
    have : ∀ (c : ℝ) (ζ : ℂ), dilation c (ζ : Sph) = ((c * ζ : ℂ) : Sph) := fun c ζ => by
      simp [dilation, atInfinity]
    rw [this, this, this]; congr 1; push_cast; ring

private theorem pocket_chart_dilation {c : Curve} {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord c) (hdom : p.dom = q.dom)
    (he : p.entry = q.entry) (hx : p.exit = q.exit) :
    ∃ a : ℝ, 0 < a ∧ EqOn q.chart (p.chart ∘ dilation a) (closure half) := by
  have hsc1 : StripChart p.chart (onSphere p.dom) (c.run p.first) (c.run p.last) := hp.2.2.2.2.1
  have hsc2 : StripChart q.chart (onSphere p.dom) (c.run p.first) (c.run p.last) := by
    have hf : c.run q.first = c.run p.first := by
      rw [← hq.2.2.2.2.1.1.2.1, ← hp.2.2.2.2.1.1.2.1]; exact he.symm
    have hl : c.run q.last = c.run p.last := by
      rw [← hq.2.2.2.2.1.1.2.2, ← hp.2.2.2.2.1.1.2.2]; exact hx.symm
    rw [hdom, ← hf, ← hl]; exact hq.2.2.2.2.1
  have hpole : pole ∉ onSphere p.dom := fun h => N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp h).1
  obtain ⟨a, ha, hch⟩ := N17_2Chart.stripChart_unique hpole hsc1 hsc2
  exact ⟨a⁻¹, inv_pos.2 ha, fun z hz => by
    have hdil_cl : dilation a⁻¹ z ∈ closure half := by
      rw [N17_2Chart.dilation_eq a⁻¹]
      exact closure_mono (N17_2Chart.mapsTo_aff_half (inv_pos.2 ha) 0).image_subset
        ((N17_2Chart.continuous_aff (inv_pos.2 ha) 0).continuousOn.image_closure ⟨z, hz, rfl⟩)
    have h1 := hch hdil_cl
    simp only [Function.comp_apply, id_eq] at h1 ⊢
    rw [dilation_comp_apply, mul_inv_cancel₀ ha.ne', ChartChoice.dilation_one] at h1
    exact h1.symm⟩

private theorem cum_check_congr {w₁ w₂ : Word} (h1 : w₁.ordered) (h2 : w₂.ordered)
    (hcum : ∀ s r, 0 ≤ r → w₁.cum s r = w₂.cum s r) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    w₁.check.cum s r = w₂.check.cum s r := by
  obtain ⟨t, ht0, ht⟩ := N7_1K.exists_cut (w₁.atSide s.opp ++ w₂.atSide s.opp) hr
  have he1 : w₁.check.atSide s = w₁.checkSide s.opp := by cases s <;> rfl
  have he2 : w₂.check.atSide s = w₂.checkSide s.opp := by cases s <;> rfl
  rw [N14_1.cum_list', N14_1.cum_list', he1, he2, N7_1K.cum_checkSide w₁ s.opp hr,
    N7_1K.cum_checkSide w₂ s.opp hr]
  have hEq1 : ((w₁.atSide s.opp).map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum = w₁.cum s.opp t := by
    rw [N14_1.cum_list']; congr 1; refine List.map_congr_left fun m hm => ?_
    by_cases h : |m.1| ≤ t
    · rw [if_pos h, if_pos ((ht m (List.mem_append_left _ hm)).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((ht m (List.mem_append_left _ hm)).2 h'))]
  have hEq2 : ((w₂.atSide s.opp).map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum = w₂.cum s.opp t := by
    rw [N14_1.cum_list']; congr 1; refine List.map_congr_left fun m hm => ?_
    by_cases h : |m.1| ≤ t
    · rw [if_pos h, if_pos ((ht m (List.mem_append_right _ hm)).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((ht m (List.mem_append_right _ hm)).2 h'))]
  rw [hEq1, hEq2, hcum s.opp t ht0]

private theorem cum_check_adjacent (a b : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (Word.adjacent a b).check.cum s r = (Word.adjacent b a).cum s r := by
  obtain ⟨t, ht0, ht⟩ := N7_1K.cum_check (Word.adjacent a b) s.opp hr
  have hso : s.opp.opp = s := by cases s <;> rfl
  rw [hso] at ht; rw [ht, N3_2.cum_adjacent_side _ _ _ ht0, N3_2.cum_adjacent_side _ _ _ hr]
  cases s <;> rfl

private theorem tendsto_cum_right_zero (w : Word) (s : Side) :
    Tendsto (fun r => w.cum s r) (𝓝[>] 0) (𝓝 (w.cum s 0)) :=
  tendsto_nhds_of_eventually_eq (N5_3.eventually_cum w s 0)

private theorem arcF_mem_trace {ρ s : ℝ} (hs : s ∈ unitInterval) {z : ℂ} (hz : z = N6_3Nest.arcF ρ s) :
    pt z ∈ (N6_3Nest.arc ρ).trace := by
  rw [N6_3Nest.arc_trace, hz]
  exact ⟨⟨s, hs⟩, rfl⟩

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- Explicit characterization of the closed left physical shore on the sphere. -/
theorem closure_left_physicalRay :
    closure Side.left.physicalRay = realPt '' Iic 0 ∪ {pole} := by
  ext z; constructor
  · intro hz
    have hcl : IsClosed (realPt '' Iic 0 ∪ {pole}) := by
      have h1 : (realPt '' Iic 0 ∪ {pole})ᶜ =
          pt '' ({w : ℂ | w.im ≠ 0} ∪ {w : ℂ | 0 < w.re}) := by
        ext y; cases y using OnePoint.rec with
        | infty => simp [pole, pt]
        | coe w =>
          simp only [mem_compl_iff, mem_union, mem_image, mem_Iic, mem_singleton_iff,
            OnePoint.coe_ne_infty, or_false, mem_setOf_eq]
          constructor
          · intro h
            refine ⟨w, ?_, rfl⟩
            by_cases him : w.im = 0
            · right; by_contra hle; push_neg at hle
              exact h (Or.inl ⟨w.re, hle, congrArg pt (Complex.ext rfl (by simp [him]))⟩)
            · exact Or.inl him
          · rintro ⟨w', hw', hww⟩ (⟨x, hx, hxe⟩ | hinf)
            · have h1 := OnePoint.coe_injective hww
              have h2 := OnePoint.coe_injective hxe
              subst h1; rw [← h2] at hw'
              rcases hw' with hne | hpos
              · exact hne (by simp)
              · simp only [Complex.ofReal_re] at hpos; linarith
            · exact OnePoint.coe_ne_infty w hinf
      rw [← isOpen_compl_iff, h1]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _
        ((isOpen_ne_fun Complex.continuous_im continuous_const).union
          (isOpen_lt continuous_const Complex.continuous_re))
    refine closure_minimal ?_ hcl hz
    rintro _ ⟨x, hx, rfl⟩
    have hx_neg : x < 0 := by
      have : (0 : ℝ) < (-1 : ℝ) * x := hx; linarith
    exact Or.inl ⟨x, hx_neg.le, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · rcases (show x ≤ 0 from hx).lt_or_eq with hlt | rfl
      · exact subset_closure ⟨x, by show 0 < (-1 : ℝ) * x; linarith, rfl⟩
      · have hseq : Tendsto (fun n : ℕ => realPt (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (realPt 0)) := by
          have h0 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
            rwa [neg_zero] at this
          exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.comp h0
        exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n =>
          ⟨-(1 / ((n : ℝ) + 1)), by show 0 < (-1 : ℝ) * (-(1 / ((n : ℝ) + 1))); rw [neg_one_mul, neg_neg]; positivity, rfl⟩)
    · have hseq : Tendsto (fun n : ℕ => realPt (-((n : ℝ) + 1))) atTop (𝓝 pole) := by
        have h1 : Tendsto (fun n : ℕ => ((-((n : ℝ) + 1) : ℝ) : ℂ)) atTop (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
          refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
          change (n : ℝ) ≤ ‖((-((n : ℝ) + 1) : ℝ) : ℂ)‖
          rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
          linarith
        have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
        rw [coclosedCompact_eq_cocompact] at h2
        exact h2.comp h1
      exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n =>
        ⟨-((n : ℝ) + 1), by show 0 < (-1 : ℝ) * (-((n : ℝ) + 1)); linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity], rfl⟩)

/-! ### Strong Markov restart for any legal word -/

theorem ae_goodSt_legal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ᵐ a ∂stageLaw k w, a ∈ StrongMarkov.GoodSt := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  obtain ⟨e, X, hrun, -, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hEv⟩, hfrz⟩ := id hrun
  have hlife := N61_1.life_eq_top_of_legal hw hrun
  have hM : ∀ᵐ a ∂stageLaw k w, a ∈ StrongMarkov.goodM := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ StrongMarkov.goodM) hXm.aemeasurable
      StrongMarkov.measurableSet_goodM]
    filter_upwards [hfrz, hlife, hEv.2.2.2.2.2] with ω h1 h2 hp
    exact StrongMarkov.mem_goodM ⟨h1.2, h2, ⟨h1.1.1, h1.1.2.1⟩, hp.1⟩
  filter_upwards [hM] with a ha using StrongMarkov.goodM_sub ha

theorem ae_wordM_legal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ᵐ a ∂stageLaw k w, a ∈ StrongMarkov.wordM w := by
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  obtain ⟨e, X, hrun, -, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hEv⟩, hfrz⟩ := id hrun
  have hlife := N61_1.life_eq_top_of_legal hw hrun
  rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ StrongMarkov.wordM w) hXm.aemeasurable
    (StrongMarkov.measurableSet_wordM w)]
  filter_upwards [hfrz, hlife, hEv.2.2.2.2.2] with ω h1 h2 hp
  intro q
  set t : ℝ≥0 := (q : ℝ).toNNReal
  have hζ : ENNReal.ofReal (t : ℝ) < (Drive.life ∘ Stage.toDrive ∘ X) ω := by
    show ENNReal.ofReal (t : ℝ) < (X ω).life
    rw [h2]; exact ENNReal.ofReal_lt_top
  have hWc : ContinuousOn (X ω).W (Iic t) := h1.1.1.continuousOn
  rw [InteractingSLE.Theorem14.GW2Bh.imgStateRead_eq _ _ hWc]
  unfold StrongMarkov.imgSt InteractingSLE.Theorem14.GW2Sdg.imgState
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · exact InteractingSLE.Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hζ le_rfl i
  · exact InteractingSLE.Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hζ le_rfl j

theorem ae_tied_all_legal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, N6_3.Tied w t a := by
  have hq : ∀ q : ℚ, ∀ᵐ a ∂stageLaw k w, N6_3.Tied w (q : ℝ).toNNReal a := by
    intro q
    set t : ℝ≥0 := (q : ℝ).toNNReal
    have hS : IsStageLaw k w (stageLaw k w) :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
    obtain ⟨e, X, hR, hXa, hlaw₀⟩ := hS
    have hlaw : e.law.map X = stageLaw k w := hlaw₀
    have hlife := N61_1.life_eq_top_of_legal hw hR
    rw [← hlaw, ae_map_iff (p := fun a : Stage => N6_3.Tied w t a) hXa (N6_3.measurableSet_tied w t)]
    have hRt : ∀ᵐ ω ∂e.law, ∀ i j : Fin w.right.length, w.xR i = w.xR j →
        (X ω).life = ⊤ → (X ω).V .right i = (X ω).V .right j := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      by_cases hx : w.xR i = w.xR j
      · rcases le_total i j with hij | hij
        · filter_upwards [N2_6.ae_right_eq hR i j hij hx] with ω h _ hl; exact h hl
        · filter_upwards [N2_6.ae_right_eq hR j i hij hx.symm] with ω h _ hl; exact (h hl).symm
      · exact Eventually.of_forall fun _ hx' => absurd hx' hx
    obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
    have hLt : ∀ᵐ ω ∂e.law, ∀ i j : Fin w.left.length, w.xL i = w.xL j →
        (X ω).life = ⊤ → (X ω).V .left i = (X ω).V .left j := by
      filter_upwards [hEv.2.2.2.2.2] with ω hp i j hx hl
      rcases le_total i j with hij | hij
      · exact N6_3.left_eq_of_same_start hp hl i j hij hx
      · exact (N6_3.left_eq_of_same_start hp hl j i hij hx.symm).symm
    filter_upwards [hEv.2.2.2.2.2, hlife, hRt, hLt] with ω hp hl hr hl'
    have ht : (t : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
    refine ⟨fun i => hp.2.2.2.2.2.2.2.1 t ht i,
      fun i j hij => hp.2.2.2.2.2.2.1 t ht hij,
      fun j => hp.2.2.2.2.2.2.2.2.1 t ht j,
      fun i j hij => hp.2.2.2.2.2.2.2.2.2.1 t ht hij,
      fun i j hx => congrFun (hl' i j hx hl) t,
      fun i j hx => congrFun (hr i j hx hl) t⟩
  filter_upwards [ae_goodSt_legal hk hw, ae_all_iff.2 hq] with a ha hqa t
  obtain ⟨hW, hV⟩ := ha.2.2.1
  obtain ⟨u, -, hu_mono, hu_lim⟩ := Real.exists_seq_rat_strictMono_tendsto (t : ℝ)
  have hlim_nn : Tendsto (fun n => ((u n : ℚ) : ℝ).toNNReal) atTop (𝓝 t) := by
    have h1 : Tendsto (fun n => ((u n : ℚ) : ℝ).toNNReal) atTop (𝓝 (t : ℝ).toNNReal) :=
      (continuous_real_toNNReal.tendsto (t : ℝ)).comp hu_lim
    simpa only [Real.toNNReal_coe] using h1
  have hle_lim : ∀ {f g : ℝ≥0 → ℝ}, Continuous f → Continuous g →
      (∀ n, f ((u n : ℚ) : ℝ).toNNReal ≤ g ((u n : ℚ) : ℝ).toNNReal) → f t ≤ g t :=
    fun hf hg hle => le_of_tendsto_of_tendsto (hf.tendsto t |>.comp hlim_nn)
      (hg.tendsto t |>.comp hlim_nn) (Eventually.of_forall hle)
  have heq_lim : ∀ {f g : ℝ≥0 → ℝ}, Continuous f → Continuous g →
      (∀ n, f ((u n : ℚ) : ℝ).toNNReal = g ((u n : ℚ) : ℝ).toNNReal) → f t = g t :=
    fun hf hg heq => tendsto_nhds_unique (hf.tendsto t |>.comp hlim_nn)
      ((hg.tendsto t |>.comp hlim_nn).congr fun n => (heq n).symm)
  exact ⟨fun i => hle_lim (hV .left i.val) hW fun n => (hqa (u n)).1 i,
    fun i j hij => hle_lim (hV .left j.val) (hV .left i.val) fun n => (hqa (u n)).2.1 i j hij,
    fun j => hle_lim hW (hV .right j.val) fun n => (hqa (u n)).2.2.1 j,
    fun i j hij => hle_lim (hV .right i.val) (hV .right j.val) fun n => (hqa (u n)).2.2.2.1 i j hij,
    fun i j hx => heq_lim (hV .left i.val) (hV .left j.val) fun n => (hqa (u n)).2.2.2.2.1 i j hx,
    fun i j hx => heq_lim (hV .right i.val) (hV .right j.val) fun n => (hqa (u n)).2.2.2.2.2 i j hx⟩

/-- **Strong Markov restart for ANY legal word `w`** at a valid prefix stop avoiding `c0`. -/
theorem restart_word_legal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    {S : PrefixStop} (hS : S.Valid) (hc0 : StrongMarkov.c0 ∉ S.hits) :
    IGBlueprint.Conditional ((chordal k w).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        (∃ a : Stage, ∃ t : ℝ≥0, a ∈ StrongMarkov.GoodSt ∧ 0 < t ∧
          a.segment t = c ∧ EqOn f (a.zipChart t) (closure half)) ∧
        (StrongMarkov.segWord w c).legal ∧ ν' = chordal k (StrongMarkov.segWord w c) ∧
        HasLawOn ν' (fun d => d.map f) ν) := by
  have hgood := ae_goodSt_legal hk hw
  have hwm := ae_wordM_legal hk hw
  have htied := ae_tied_all_legal hk hw
  have hΛ : ∀ᵐ a ∂stageLaw k w, a.path ∈ S.live →
      chordal k (a.reword w (StrongMarkov.hitE S a).toNNReal) =
        chordal k (StrongMarkov.segWord w (S.cut a.path)) := by
    filter_upwards [hgood, hwm] with a ha hm hp
    have hpos : 0 < (StrongMarkov.hitE S a).toNNReal :=
      ENNReal.toNNReal_pos (StrongMarkov.hitE_ne_zero hS hc0 ha)
        (StrongMarkov.hitE_lt_top hS ha hp).ne
    rw [StrongMarkov.reword_eq_segWord w ha hm hpos, StrongMarkov.segment_hitE hS ha hp]
  have hR : ∀ᵐ a ∂stageLaw k w, a.path ∈ S.live →
      (∃ a' : Stage, ∃ t : ℝ≥0, a' ∈ StrongMarkov.GoodSt ∧ 0 < t ∧
        a'.segment t = S.cut a.path ∧ EqOn (StrongMarkov.segChart (S.cut a.path)) (a'.zipChart t) (closure half)) ∧
      (StrongMarkov.segWord w (S.cut a.path)).legal ∧
      chordal k (StrongMarkov.segWord w (S.cut a.path)) = chordal k (StrongMarkov.segWord w (S.cut a.path)) := by
    filter_upwards [hgood, hwm, htied] with a ha hm ht hp
    have hpos : 0 < (StrongMarkov.hitE S a).toNNReal :=
      ENNReal.toNNReal_pos (StrongMarkov.hitE_ne_zero hS hc0 ha)
        (StrongMarkov.hitE_lt_top hS ha hp).ne
    have hseg := StrongMarkov.segment_hitE hS ha hp
    refine ⟨⟨a, (StrongMarkov.hitE S a).toNNReal, ha, hpos, hseg, ?_⟩, ?_, rfl⟩
    · rw [← hseg]; exact StrongMarkov.segChart_spec ha hpos
    · rw [← hseg, ← StrongMarkov.reword_eq_segWord w ha hm hpos]
      exact N6_3.legal_reword hw (ht _)
  obtain ⟨K, hGK, hRK⟩ := StrongMarkov.restart_live hk hw.1 hS hgood hc0
    (Λ := fun c => chordal k (StrongMarkov.segWord w c))
    (R := fun c f ν' =>
      (∃ a' : Stage, ∃ t : ℝ≥0, a' ∈ StrongMarkov.GoodSt ∧ 0 < t ∧
        a'.segment t = c ∧ EqOn f (a'.zipChart t) (closure half)) ∧
      (StrongMarkov.segWord w c).legal ∧ ν' = chordal k (StrongMarkov.segWord w c))
    hΛ hR
  exact ⟨K, hGK, hRK.mono fun _ ⟨U, f, ν', h1, h2, ⟨h3, h4, h5⟩, h6⟩ => ⟨U, f, ν', h1, h2, h3, h4, h5, h6⟩⟩

/-! ### Real-line sign separation under `a.zipChart t` -/

/-- For a good stage `a` and `t > 0`, `a.zipChart t` CANNOT map a positive real `u > 0` to a
negative real point `realPt x` (`x < 0`) off `(a.segment t).trace`. -/
theorem zipChart_pos_ne_neg_real {a : Stage} (ha : a ∈ StrongMarkov.GoodSt)
    {t : ℝ≥0} (ht : 0 < t) {u x : ℝ} (hu : 0 < u) (hx : x < 0)
    (hmiss : realPt x ∉ (a.segment t).trace) :
    a.zipChart t (realPt u) ≠ realPt x := by
  intro heq
  have hW : Continuous a.toDrive.realDriver := ha.2.2.1.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, ha.2.2.2]
  have hZspec := Classical.epsilon_spec (N6_3.ext_unzip ha.2.2.1.1 ha.2.2.2 ha.1 ha.2.1 ht)
  obtain ⟨U, hUcomp, hUch⟩ := StrongMarkov.zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  -- `U = pt '' (H \ fwdHull W t)`.
  have hU_eq : U = pt '' (QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver t) := by
    rw [← QuantumZipper.RS.image_fwdMapInv_H hW hW0 (NNReal.coe_nonneg t)]
    have him := hUch.1.1.2.2.1.image_eq
    rw [← him]
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨ζ, hζ, rfl⟩ := hw
      exact ⟨a.unzip t ζ, ⟨ζ, hζ, rfl⟩, (hZspec.2 ζ hζ).symm⟩
    · rintro ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      exact ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hZspec.2 ζ hζ⟩
  -- Since `realPt x = a.zipChart t (realPt u) ∈ closure U` and `realPt x ∉ (a.segment t).trace`,
  -- `(x : ℂ) ∉ closure (fwdHull W t)`.
  have hx_not_hull : (x : ℂ) ∉ closure (QuantumZipper.fwdHull a.toDrive.realDriver t) := by
    have hcl_tr : IsClosed (a.segment t).trace := (N4_1.isCompact_trace _).isClosed
    have hopen : IsOpen ((a.segment t).traceᶜ) := hcl_tr.isOpen_compl
    have hx_open : (x : ℂ) ∈ pt ⁻¹' (a.segment t).traceᶜ := hmiss
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage OnePoint.continuous_coe) (x : ℂ) hx_open
    have hconn : IsConnected (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) := by
      have hconv : Convex ℝ (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) :=
        (convex_ball (x : ℂ) δ).inter (convex_halfSpace_im_gt 0)
      refine ⟨⟨(x : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩, hconv.isPreconnected⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · show 0 < ((x : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I).im; simp; linarith
    have hsub_compl : pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) ⊆ half \ (a.segment t).trace := by
      rintro _ ⟨z, ⟨hzb, hzH⟩, rfl⟩
      exact ⟨⟨z, hzH, rfl⟩, hball hzb⟩
    have hx_clU : realPt x ∈ closure U := by
      rw [← heq]
      have hmaps : MapsTo (a.zipChart t) half U := hUch.1.1.2.2.1.mapsTo
      exact closure_mono hmaps.image_subset
        (hUch.1.2.image_closure ⟨realPt u, N9_8.realPt_mem_closure_half u, rfl⟩)
    have hne_inter : (pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) ∩ U).Nonempty := by
      have hnb : pt '' Metric.ball (x : ℂ) δ ∈ 𝓝 (realPt x) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨(x : ℂ), Metric.mem_ball_self hδ, rfl⟩
      obtain ⟨y, ⟨z, hzb, rfl⟩, hyU⟩ := mem_closure_iff_nhds.1 hx_clU _ hnb
      have hzH : z ∈ QuantumZipper.H := by
        rw [hU_eq] at hyU; obtain ⟨w, hw, hwz⟩ := hyU
        exact OnePoint.coe_injective hwz ▸ hw.1
      exact ⟨pt z, ⟨z, ⟨hzb, hzH⟩, rfl⟩, hyU⟩
    have hball_sub_U : pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) ⊆ U := by
      have hconn_pt : IsPreconnected (pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H)) :=
        hconn.isPreconnected.image pt OnePoint.continuous_coe.continuousOn
      obtain ⟨z0, hz0_sub, hz0_eq⟩ := hUcomp
      obtain ⟨w, hw1, hw2⟩ := hne_inter
      rw [hz0_eq] at hw2 ⊢
      exact (hconn_pt.subset_connectedComponentIn hw1 hsub_compl).trans
        (by rw [← connectedComponentIn_eq hw2])
    intro hmem_cl
    obtain ⟨w, hwb, hwh⟩ := mem_closure_iff_nhds.1 hmem_cl (Metric.ball (x : ℂ) δ)
      (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    have hwH : w ∈ QuantumZipper.H := hwh.1
    have hptU : pt w ∈ U := hball_sub_U ⟨w, ⟨hwb, hwH⟩, rfl⟩
    rw [hU_eq] at hptU
    obtain ⟨w', hw', hww⟩ := hptU
    exact hw'.2 (OnePoint.coe_injective hww ▸ hwh)
  -- Since `(x : ℂ) ∉ closure (fwdHull W t)` and `x < 0`, `IsForwardSol` exists at `x`,
  -- and `(fwdMap W t x).re < 0`, contradicting `fwdMap W t (fwdMapInv W t (u + i/n)) = u + i/n → u > 0`!
  obtain ⟨v, hv⟩ := InteractingSLE.Supp8.BHMean.exists_isForwardSol_of_notMem_closure
    hW hW0 (NNReal.coe_nonneg t) hx_not_hull hx.ne
  have hre_neg : (QuantumZipper.fwdMap a.toDrive.realDriver t (x : ℂ)).re < 0 := by
    rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨NNReal.coe_nonneg t, le_rfl⟩]
    exact QuantumZipper.re_neg_isForwardSol_real hW (NNReal.coe_nonneg t) hv (by rw [hW0]; exact hx)
      t ⟨NNReal.coe_nonneg t, le_rfl⟩
  have hlim_fwd := InteractingSLE.tendsto_fwdMap_of_isForwardSol_real hW hW0 (NNReal.coe_nonneg t) hv
  rw [← InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨NNReal.coe_nonneg t, le_rfl⟩] at hlim_fwd
  -- Take `z_n = u + i / (n + 1) ∈ H`, converging to `u` in `closure half`.
  let zn : ℕ → ℂ := fun n => (u : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hznH : ∀ n, zn n ∈ QuantumZipper.H := fun n => by
    show 0 < (zn n).im; simp only [zn, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    rw [Complex.ofReal_re]; positivity
  have hzn_lim : Tendsto zn atTop (𝓝 (u : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [zn] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul tendsto_const_nhds)
  have hpt_lim : Tendsto (fun n => pt (zn n)) atTop (𝓝[closure half] (realPt u)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨OnePoint.continuous_coe.continuousAt.tendsto.comp hzn_lim,
      Eventually.of_forall fun n => subset_closure ⟨zn n, hznH n, rfl⟩⟩
  have hwn_lim_pt : Tendsto (fun n => pt (a.unzip t (zn n))) atTop (𝓝 (realPt x)) := by
    let Zf : SphereMap := Classical.epsilon fun y => ContinuousOn y (closure half) ∧
      ∀ z ∈ QuantumZipper.H, y (pt z) = pt (a.unzip t z)
    have h1 : Tendsto (fun n => Zf (pt (zn n))) atTop (𝓝 (Zf (realPt u))) :=
      (hZspec.1 (realPt u) (N9_8.realPt_mem_closure_half u)).tendsto.comp hpt_lim
    have hzu : Zf (realPt u) = realPt x := heq
    rw [hzu] at h1
    exact h1.congr fun n => hZspec.2 (zn n) (hznH n)
  have hwn_lim : Tendsto (fun n => a.unzip t (zn n)) atTop (𝓝[QuantumZipper.H] (x : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => QuantumZipper.RS.fwdMapInv_mem_H hW hW0 (NNReal.coe_nonneg t) (hznH n)⟩
    have hpt' : Tendsto (OnePoint.some ∘ fun n => a.unzip t (zn n)) atTop (𝓝 (OnePoint.some (x : ℂ))) := hwn_lim_pt
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 hpt'
  have hlim1 : Tendsto (fun n => QuantumZipper.fwdMap a.toDrive.realDriver t (a.unzip t (zn n)))
      atTop (𝓝 (QuantumZipper.fwdMap a.toDrive.realDriver t (x : ℂ))) := hlim_fwd.comp hwn_lim
  have hlim2 : Tendsto (fun n => QuantumZipper.fwdMap a.toDrive.realDriver t (a.unzip t (zn n)))
      atTop (𝓝 (u : ℂ)) :=
    hzn_lim.congr fun n => (QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 (NNReal.coe_nonneg t) (hznH n)).symm
  have heq_u : (u : ℂ) = QuantumZipper.fwdMap a.toDrive.realDriver t (x : ℂ) :=
    tendsto_nhds_unique hlim2 hlim1
  have := congrArg Complex.re heq_u
  simp only [Complex.ofReal_re] at this
  linarith

/-! ### Positive conditional probability of avoiding `[-M, 0]` after a cut -/

/-- For a legal word `w`, a compact cut `E ⊆ closure half` missing `pt 0` and `pole` whose real
intersection is a finite set of nonzero reals, and `M > 0`: assuming `chordal k w`-a.e. curve hits
`E`, for almost every cut `γ` the regular conditional law of `c` given `c.through E = γ` assigns
strictly positive probability to `{c | c.Simple ∧ halfChord c ∧ c.through E = γ ∧ (c.through E).finish ∈ half ∧
Disjoint (c.after (c.through E)).trace (realPt '' Icc (-M) 0)}`. -/
theorem pos_avoid_after_cut {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    {E : Set Sph} (hE_comp : IsCompact E) (h0E : pt 0 ∉ E) (hpE : pole ∉ E)
    (hE_real : (E ∩ realPt '' univ).Finite)
    (hE_hit : ∀ᵐ c ∂chordal k w, ¬ Disjoint c.trace E) (M : ℝ) (hM : 0 < M)
    (κ : Kernel Curve Curve) [IsMarkovKernel κ]
    (hpair_eq : (chordal k w).map (fun c => ((N4_6ClosedHit.closedHit E).cut c, c)) =
      ((chordal k w).map (N4_6ClosedHit.closedHit E).cut) ⊗ₘ κ) :
    let S := N4_6ClosedHit.closedHit E
    let μ := chordal k w
    ∀ᵐ γ ∂μ.map S.cut,
      0 < κ γ {c | c.Simple ∧ halfChord c ∧ S.cut c = γ ∧ (S.cut c).finish ∈ half ∧
        Disjoint (S.tail c).trace (realPt '' Icc (-M) 0)} := by
  intro S μ
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  haveI : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hS : S.Valid := N4_6ClosedHit.closedHit_valid hE_comp.isClosed
  haveI : Nonempty Curve := ⟨StrongMarkov.c0⟩
  haveI : IsProbabilityMeasure (μ.map (fun c => (S.cut c, c))) :=
    (Measure.isProbabilityMeasure_map_iff (hS.2.1.prodMk measurable_id).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (μ.map S.cut) :=
    (Measure.isProbabilityMeasure_map_iff hS.2.1.aemeasurable).2 inferInstance
  have hc0 : StrongMarkov.c0 ∉ S.hits := by
    change ¬ ¬ Disjoint StrongMarkov.c0.trace E
    rw [not_not, StrongMarkov.trace_c0, Set.disjoint_singleton_left]
    exact h0E
  -- Almost every curve is in `S.live`, simple, `halfChord`, and hits `E` in `half`.
  have hae_miss_real : ∀ᵐ c ∂μ, ∀ z ∈ E ∩ realPt '' univ, z ∉ c.trace := by
    rw [ae_ball_iff hE_real.countable]
    rintro z ⟨hzE, ⟨x, -, rfl⟩⟩
    have hx0 : x ≠ 0 := by rintro rfl; exact h0E hzE
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact N5_3.ae_ordinary_word_polar hk' hw (side := .left) (x := x)
        (by show 0 < (-1 : ℝ) * x; linarith)
    · exact N5_3.ae_ordinary_word_polar hk' hw (side := .right) (x := x)
        (by show 0 < (1 : ℝ) * x; linarith)
  have hae_live : ∀ᵐ c ∂μ, c ∈ S.live ∧ c.Simple ∧ halfChord c ∧ (S.cut c).finish ∈ half := by
    filter_upwards [hE_hit, N5_3.ae_legal_chord hk' hw, hae_miss_real] with c hhit ⟨hsimp, hch⟩ hmr
    have hfinE : (S.cut c).finish ∈ E := by
      change (c.through E).finish ∈ E
      rw [Curve.through, N1_1J.part_finish]
      exact N4_6ClosedHit.first_hits hE_comp.isClosed hhit
    have hlive : c ∈ S.live := by
      refine ⟨hhit, fun heq => ?_⟩
      have := congrArg Curve.finish heq
      rw [hch.2.1] at this
      exact hpE (this ▸ hfinE)
    have hfin_tr : (S.cut c).finish ∈ c.trace := by
      change (c.through E).finish ∈ c.trace
      rw [Curve.through, N1_1J.part_finish]
      exact N9_8.run_mem_trace c _
    have hfin_half : (S.cut c).finish ∈ half := by
      have hcl := hch.2.2 hfin_tr
      cases hf : (S.cut c).finish using OnePoint.rec with
      | infty => exact (hpE (by change OnePoint.infty ∈ E; rw [← hf]; exact hfinE)).elim
      | coe z =>
        have hz : 0 ≤ z.im := N1_1.mem_closure_half (by show pt z ∈ closure half; change (z : Sph) ∈ closure half; rw [← hf]; exact hcl)
        rcases hz.lt_or_eq with hpos | hzero
        · exact ⟨z, hpos, rfl⟩
        · exfalso
          have hzr : (z : Sph) = realPt z.re := congrArg pt (Complex.ext rfl (by simp [hzero]))
          exact hmr (realPt z.re) ⟨by rw [← hzr, ← hf]; exact hfinE, ⟨z.re, mem_univ _, rfl⟩⟩ (by rw [← hzr, ← hf]; exact hfin_tr)
    exact ⟨hlive, hsimp, hch, hfin_half⟩
  have hlive_eq : μ.restrict S.live = μ :=
    Measure.restrict_eq_self_of_ae_mem (hae_live.mono fun _ h => h.1)
  -- Apply `restart_word_legal`.
  obtain ⟨K, hGivenK, hRK⟩ := restart_word_legal hk.1 hw hS hc0
  rw [hlive_eq] at hGivenK hRK
  have hcut_m : Measurable S.cut := hS.2.1
  have htail_aem : AEMeasurable S.tail μ := hGivenK.2.1
  have hcut_id_m : Measurable (fun c : Curve => (S.cut c, c)) := hcut_m.prodMk measurable_id
  -- Under `κ γ`, `S.cut c = γ`, `c.Simple`, `halfChord c`, `(S.cut c).finish ∈ half` hold a.e. for `μ.map S.cut`-a.e. `γ`.
  have hgood_κ : ∀ᵐ γ ∂μ.map S.cut,
      ∀ᵐ c ∂κ γ, c.Simple ∧ halfChord c ∧ S.cut c = γ ∧ (S.cut c).finish ∈ half ∧
        (S.tail c).trace ∩ (S.cut c).trace ⊆ {(S.cut c).finish} := by
    have hE_ae : ∀ᵐ c ∂μ, c.Simple ∧ halfChord c ∧ S.cut c = S.cut c ∧ (S.cut c).finish ∈ half ∧
        (S.tail c).trace ∩ (S.cut c).trace ⊆ {(S.cut c).finish} := by
      filter_upwards [hae_live] with c ⟨hlive, hsimp, hch, hfh⟩
      refine ⟨hsimp, hch, rfl, hfh, ?_⟩
      -- Simple curve: `(c.after (c.through E)).trace ∩ (c.through E).trace ⊆ {(c.through E).finish}`!
      intro z ⟨hz1, hz2⟩
      set τ := c.firstTime E
      have hτ : τ ∈ unitInterval := N4_1.firstTime_mem c E
      have hcut_eq : S.cut c = c.part 0 τ := rfl
      have htail_eq : S.tail c = c.part τ 1 := by
        unfold PrefixStop.tail
        rw [hcut_eq]
        have hLc : 0 < N1_1.Lc c := by
          have hne : c.start ≠ c.finish := by rw [hch.1, hch.2.1]; exact OnePoint.coe_ne_infty 0
          exact N1_1.Lc_pos_of_ne hne
        exact N1_1.after_part c hτ hLc
      rw [hcut_eq, N15_1.trace_part c le_rfl hτ.1 hτ.2] at hz2
      rw [htail_eq, N15_1.trace_part c hτ.1 hτ.2 le_rfl] at hz1
      obtain ⟨s, hs, rfl⟩ := hz1
      obtain ⟨r, hr, hrs⟩ := hz2
      have hsr : s = r := hsimp ⟨hτ.1.trans hs.1, hs.2⟩ ⟨hr.1, hr.2.trans hτ.2⟩ hrs.symm
      have hsτ : s = τ := le_antisymm (hsr ▸ hr.2) hs.1
      rw [mem_singleton_iff, hsτ, hcut_eq, N1_1J.part_finish]
    -- Lift the full-measure event to `Curve × Curve` via a measurable null envelope on `Curve`.
    let B₀ := toMeasurable μ {c : Curve | ¬ (c.Simple ∧ halfChord c ∧ (S.cut c).finish ∈ half ∧
      (S.tail c).trace ∩ (S.cut c).trace ⊆ {(S.cut c).finish})}
    have hB₀m : MeasurableSet B₀ := measurableSet_toMeasurable _ _
    have hB₀_zero : μ B₀ = 0 := by
      rw [measure_toMeasurable, ae_iff.1 (hE_ae.mono fun c hc => ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2⟩)]
    let BadM : Set (Curve × Curve) :=
      {p : Curve × Curve | S.cut p.2 ≠ p.1} ∪ (univ ×ˢ B₀)
    have hBadMm : MeasurableSet BadM :=
      (measurableSet_eq_fun (hcut_m.comp measurable_snd) measurable_fst).compl.union
        (MeasurableSet.univ.prod hB₀m)
    have hBadM_zero : (μ.map (fun c => (S.cut c, c))) BadM = 0 := by
      rw [Measure.map_apply hcut_id_m hBadMm]
      have hsub : (fun c => (S.cut c, c)) ⁻¹' BadM ⊆ B₀ := by
        rintro c (h1 | ⟨-, h2⟩)
        · exact (h1 rfl).elim
        · exact h2
      exact measure_mono_null hsub hB₀_zero
    have hae_comp : ∀ᵐ p ∂(μ.map S.cut) ⊗ₘ κ, p ∉ BadM := by
      rw [← hpair_eq]; exact measure_eq_zero_iff_ae_notMem.1 hBadM_zero
    rw [Measure.ae_compProd_iff (p := fun p => p ∉ BadM) hBadMm.compl] at hae_comp
    filter_upwards [hae_comp] with γ hγ
    filter_upwards [hγ] with c hc
    have h1 : S.cut c = γ := by by_contra hne; exact hc (Or.inl hne)
    have h2 : c ∉ B₀ := fun h => hc (Or.inr ⟨trivial, h⟩)
    have h3 : c.Simple ∧ halfChord c ∧ (S.cut c).finish ∈ half ∧
        (S.tail c).trace ∩ (S.cut c).trace ⊆ {(S.cut c).finish} := by
      by_contra hnot; exact h2 (subset_toMeasurable _ _ hnot)
    exact ⟨h3.1, h3.2.1, h1, h3.2.2.1, h3.2.2.2⟩
  -- Relate `(κ γ).map S.tail` to `K γ` via `Given` uniqueness (`compProd` + `condKernel`).
  set tailM := htail_aem.mk S.tail with htailM_def
  have htailM_m : Measurable tailM := htail_aem.measurable_mk
  have htail_ae_eq : ∀ᵐ c ∂μ, S.tail c = tailM c := htail_aem.ae_eq_mk
  have htail_κ_ae : ∀ᵐ γ ∂μ.map S.cut, ∀ᵐ c ∂κ γ, S.tail c = tailM c := by
    let B₁ := toMeasurable μ {c : Curve | S.tail c ≠ tailM c}
    have hB₁m : MeasurableSet B₁ := measurableSet_toMeasurable _ _
    have hB₁_zero : μ B₁ = 0 := by rw [measure_toMeasurable, ae_iff.1 htail_ae_eq]
    have hBad1 : (μ.map (fun c => (S.cut c, c))) (univ ×ˢ B₁) = 0 := by
      rw [Measure.map_apply hcut_id_m (MeasurableSet.univ.prod hB₁m)]
      exact measure_mono_null (fun c hc => hc.2) hB₁_zero
    have hae1 : ∀ᵐ p ∂(μ.map S.cut) ⊗ₘ κ, p ∉ (univ ×ˢ B₁) := by
      rw [← hpair_eq]; exact measure_eq_zero_iff_ae_notMem.1 hBad1
    rw [Measure.ae_compProd_iff (p := fun p => p ∉ (univ ×ˢ B₁)) (MeasurableSet.univ.prod hB₁m).compl] at hae1
    filter_upwards [hae1] with γ hγ
    filter_upwards [hγ] with c hc
    by_contra hne; exact hc ⟨trivial, subset_toMeasurable _ _ hne⟩
  obtain ⟨κK, hκK_mk, hκK_eq, hκK_prod⟩ := N1_1.map_pair_eq_compProd hGivenK
  haveI : IsMarkovKernel κK := hκK_mk
  haveI : IsMarkovKernel (κ.map tailM) := Kernel.IsMarkovKernel.map κ htailM_m
  have hmap_eq : (μ.map S.cut) ⊗ₘ (κ.map tailM) = (μ.map S.cut) ⊗ₘ κK := by
    have hpm : Measurable (fun p : Curve × Curve => (p.1, tailM p.2)) :=
      measurable_fst.prodMk (htailM_m.comp measurable_snd)
    have h1 : (μ.map (fun c => (S.cut c, c))).map (fun p => (p.1, tailM p.2)) =
        (μ.map S.cut) ⊗ₘ (κ.map tailM) := by
      rw [hpair_eq]
      refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
      · rintro _ ⟨A, hA, B, hB, rfl⟩
        have hAm : MeasurableSet A := hA
        have hBm : MeasurableSet B := hB
        rw [Measure.map_apply hpm (hAm.prod hBm), Measure.compProd_apply_prod hAm hBm]
        have hpre : (fun p : Curve × Curve => (p.1, tailM p.2)) ⁻¹' (A ×ˢ B) = A ×ˢ (tailM ⁻¹' B) := rfl
        rw [hpre, Measure.compProd_apply_prod hAm (htailM_m hBm)]
        refine setLIntegral_congr_fun hAm fun γ _ => ?_
        exact (Kernel.map_apply' κ htailM_m γ hBm).symm
      · rw [Measure.map_apply hpm MeasurableSet.univ,
          preimage_univ, Measure.compProd_apply_univ, Measure.compProd_apply_univ]
    rw [← h1, Measure.map_map hpm hcut_id_m, ← hκK_prod]
    refine Measure.map_congr ?_
    filter_upwards [htail_ae_eq] with c hc
    exact Prod.ext rfl hc.symm
  have hκ_map_K : ∀ᵐ γ ∂μ.map S.cut, (κ γ).map tailM = K γ := by
    let ρ := (μ.map S.cut) ⊗ₘ κK
    have hρ_fst : ρ.fst = μ.map S.cut := Measure.fst_compProd (μ.map S.cut) κK
    have h1 : κ.map tailM =ᵐ[ρ.fst] ρ.condKernel :=
      eq_condKernel_of_measure_eq_compProd (κ.map tailM) (by rw [hρ_fst]; exact hmap_eq.symm)
    have h2 : κK =ᵐ[ρ.fst] ρ.condKernel :=
      eq_condKernel_of_measure_eq_compProd κK (by rw [hρ_fst])
    rw [hρ_fst] at h1 h2
    filter_upwards [h1, h2, hκK_eq] with γ hγ1 hγ2 hγK
    have h3 : (κ.map tailM) γ = K γ := by rw [hγ1, ← hγ2, hγK]
    rw [← h3, Kernel.map_apply κ htailM_m]
  -- Combine all a.e. properties of `γ` under `μ.map S.cut`.
  filter_upwards [hRK, hgood_κ, htail_κ_ae, hκ_map_K] with γ hRγ hgoodγ htailγ hmapγ
  obtain ⟨U, f, ν', hUcomp, hUch, ⟨a, t, haGood, ht0, hseg, hf_eq⟩, hleg, rfl, hflaw⟩ := hRγ
  have hfin_half : γ.finish ∈ half := by
    obtain ⟨c, hc⟩ := hgoodγ.exists
    rw [← hc.2.2.1]; exact hc.2.2.2.1
  -- The set `S_neg := {u : ℝ | u ≤ 0 ∧ f (realPt u) ∈ realPt '' Icc (-M) 0}` is bounded inside `[a0, b0] ⊂ (-∞, 0)`.
  have hK_comp : IsCompact (realPt '' Icc (-M) 0) :=
    isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have h0_not : f (pt 0) ∉ realPt '' Icc (-M) 0 := by
    rw [hUch.2.1]
    rintro ⟨x, -, hx⟩
    obtain ⟨z, hz, hzf⟩ := hfin_half
    rw [← hx] at hzf
    have := OnePoint.coe_injective hzf
    have him := congrArg Complex.im this
    simp only [Complex.ofReal_im] at him
    exact hz.ne' him
  have hp_not : f pole ∉ realPt '' Icc (-M) 0 := by
    rw [hUch.2.2]
    rintro ⟨x, -, hx⟩
    exact OnePoint.coe_ne_infty _ hx
  have hf_cont : ContinuousOn f (closure half) := hUch.1.2
  have h0_nhd : ∃ δ > 0, ∀ u ∈ Icc (-δ) 0, f (realPt u) ∉ realPt '' Icc (-M) 0 := by
    have hcont0 : ContinuousAt (fun u : ℝ => f (realPt u)) 0 := by
      have h1 : Continuous (fun u : ℝ => f (realPt u)) :=
        hf_cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
          N9_8.realPt_mem_closure_half
      exact h1.continuousAt
    have hopen : IsOpen ((fun u : ℝ => f (realPt u)) ⁻¹' (realPt '' Icc (-M) 0)ᶜ) :=
      (hK_comp.isClosed.isOpen_compl).preimage
        (hf_cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
          N9_8.realPt_mem_closure_half)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa [realPt] using h0_not)
    refine ⟨δ / 2, by positivity, fun u hu => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hu.2]; linarith [hu.1]
  have hp_nhd : ∃ R > 0, ∀ u ≤ -R, f (realPt u) ∉ realPt '' Icc (-M) 0 := by
    have hlim_p : Tendsto (fun u : ℝ => realPt u) atBot (𝓝[closure half] pole) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall N9_8.realPt_mem_closure_half⟩
      have h1 : Tendsto (fun u : ℝ => ((u : ℂ))) atBot (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
        have hnorm : (norm ∘ fun u : ℝ => ((u : ℂ))) = fun u => |u| := by
          ext u; simp [Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm]; exact tendsto_abs_atBot_atTop
      have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h2
      exact h2.comp h1
    have hlim_f : Tendsto (fun u : ℝ => f (realPt u)) atBot (𝓝 (f pole)) :=
      (hf_cont pole N4_5.pole_mem_closure_half).tendsto.comp hlim_p
    have hev : ∀ᶠ u in atBot, f (realPt u) ∈ (realPt '' Icc (-M) 0)ᶜ :=
      hlim_f (hK_comp.isClosed.isOpen_compl.mem_nhds hp_not)
    rw [eventually_atBot] at hev
    obtain ⟨a1, ha1⟩ := hev
    exact ⟨max (-a1) 1, by positivity, fun u hu => ha1 u (by linarith [le_max_left (-a1) 1])⟩
  obtain ⟨δ, hδ, hδ_miss⟩ := h0_nhd
  obtain ⟨R, hR, hR_miss⟩ := hp_nhd
  set a0 := -(R + 1)
  set b0 := -(min (δ / 2) (1 / 2))
  have ha0b0 : a0 ≤ b0 := by
    dsimp [a0, b0]; linarith [min_le_right (δ / 2) (1 / 2)]
  have hb0_neg : b0 < 0 := by
    dsimp [b0]; linarith [lt_min (show 0 < δ / 2 by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)]
  -- Show `{r | Disjoint r.realTrace (Icc a0 b0)}` maps under `·.map f` into `{d | Disjoint d.trace (realPt '' Icc (-M) 0)}`
  -- modulo the full-measure event `{d | d.trace ∩ γ.trace ⊆ {γ.finish}}`!
  have hpos_r : 0 < chordal k (StrongMarkov.segWord w γ) {r : Curve | Disjoint r.realTrace (Icc a0 b0)} :=
    (pos_miss_left_Icc hk hleg ha0b0 hb0_neg).1
  have hmap_pos : 0 < K γ {d : Curve | Disjoint d.trace (realPt '' Icc (-M) 0)} := by
    have hK_disj : K γ {d : Curve | Disjoint d.trace (realPt '' Icc (-M) 0)} =
        chordal k (StrongMarkov.segWord w γ) ((fun r : Curve => r.map f) ⁻¹'
          {d : Curve | Disjoint d.trace (realPt '' Icc (-M) 0)}) := by
      rw [← hflaw.2, Measure.map_apply_of_aemeasurable hflaw.1 (N4_1.measurableSet_disjoint_trace hK_comp)]
    -- Note `hgoodγ` gives `κ γ`-a.e. `(tailM c).trace ∩ γ.trace ⊆ {γ.finish}`, so under `K γ = (κ γ).map tailM`
    -- AND hence under `chordal k (segWord w γ)` mapped by `·.map f`, `(r.map f).trace ∩ γ.trace ⊆ {γ.finish}` holds a.e.!
    have hae_inter_K : ∀ᵐ d ∂K γ, d.trace ∩ γ.trace ⊆ {γ.finish} := by
      -- Since `d.trace ∩ γ.trace ⊆ {γ.finish} ↔ Disjoint d.trace (γ.trace \ {γ.finish})`, wait:
      -- `γ.trace \ {γ.finish} = ⋃ n : ℕ, γ.trace ∩ (Metric.ball γ.finish (1 / (n + 1)))ᶜ` is a countable union of compacts!
      have heq_set : {d : Curve | d.trace ∩ γ.trace ⊆ {γ.finish}} =
          ⋂ n : ℕ, {d : Curve | Disjoint d.trace (γ.trace ∩ (Metric.ball γ.finish (1 / ((n : ℝ) + 1)))ᶜ)} := by
        ext d; simp only [mem_setOf_eq, mem_iInter, Set.disjoint_left, mem_inter_iff, mem_compl_iff,
          Metric.mem_ball, not_lt]
        constructor
        · intro h n z hzd ⟨hzγ, hdist⟩
          have hzf : z = γ.finish := h ⟨hzd, hzγ⟩
          rw [hzf, dist_self] at hdist
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        · intro h z ⟨hzd, hzγ⟩
          by_contra hne
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
          exact h n hzd ⟨hzγ, hn.le⟩
      have hmeas_int : MeasurableSet {d : Curve | d.trace ∩ γ.trace ⊆ {γ.finish}} := by
        rw [heq_set]
        exact MeasurableSet.iInter fun n => N4_1.measurableSet_disjoint_trace
          ((N4_1.isCompact_trace γ).inter_right Metric.isOpen_ball.isClosed_compl)
      rw [← hmapγ, ae_map_iff htailM_m.aemeasurable hmeas_int]
      filter_upwards [hgoodγ, htailγ] with c hc htc
      rw [← htc, ← hc.2.2.1]; exact hc.2.2.2.2
    have hae_inter_r : ∀ᵐ r ∂chordal k (StrongMarkov.segWord w γ),
        (r.map f).trace ∩ γ.trace ⊆ {γ.finish} := by
      rw [← hflaw.2] at hae_inter_K
      exact ae_of_ae_map hflaw.1 hae_inter_K
    rw [hK_disj]
    have hsub_ae : ∀ᵐ r ∂chordal k (StrongMarkov.segWord w γ),
        Disjoint r.realTrace (Icc a0 b0) → Disjoint (r.map f).trace (realPt '' Icc (-M) 0) := by
      filter_upwards [N3_2.ae_trace hk.1 hleg.1, hae_inter_r] with r hr_tr hr_int hmiss
      rw [Set.disjoint_left]
      rintro z hz ⟨x, hxI, rfl⟩
      -- Since `r.trace ⊆ closure half` and `f` is continuous on `closure half`, `(r.map f).trace = f '' r.trace`.
      have htr_map : (r.map f).trace = f '' r.trace :=
        trace_map_of_continuousOn isClosed_closure.isCompact hr_tr hf_cont
      rw [htr_map] at hz
      obtain ⟨w0, hw0_tr, hw0_eq⟩ := hz
      have hw0_cl : w0 ∈ closure half := hr_tr hw0_tr
      cases hw0 : w0 using OnePoint.rec with
      | infty => exact hp_not (by rw [hw0] at hw0_eq; exact hw0_eq ▸ mem_image_of_mem _ hxI)
      | coe ζ =>
        have hζ_im : 0 ≤ ζ.im := N1_1.mem_closure_half (by show (ζ : Sph) ∈ closure half; rw [← hw0]; exact hw0_cl)
        rcases hζ_im.lt_or_eq with hpos_im | hzero_im
        · -- `pt ζ ∈ half`, so `f (pt ζ) ∈ U ⊆ half`, impossible since `realPt x ∉ half`.
          have hmemU : f (pt ζ) ∈ U := hUch.1.1.2.2.1.mapsTo ⟨ζ, hpos_im, rfl⟩
          have hfeq : f (pt ζ) = realPt x := by show f (ζ : Sph) = realPt x; rw [← hw0]; exact hw0_eq
          obtain ⟨z0, hz0_sub, hz0_eq⟩ := hUcomp
          have hmemH : realPt x ∈ half := (connectedComponentIn_subset _ _ (hz0_eq ▸ hfeq ▸ hmemU)).1
          obtain ⟨z', hz', hz'e⟩ := hmemH
          have := congrArg Complex.im (OnePoint.coe_injective hz'e)
          simp only [Complex.ofReal_im] at this; exact hz'.ne' this
        · have hζ_eq : (ζ : Sph) = realPt ζ.re := congrArg pt (Complex.ext rfl (by simp [hzero_im]))
          rw [hw0, hζ_eq] at hw0_tr hw0_eq
          rcases lt_trichotomy ζ.re 0 with hneg | hzero | hpos
          · -- `ζ.re < 0`: must lie in `[a0, b0]` (since outside `[a0, b0]` we have `f (realPt ζ.re) ∉ realPt '' [-M, 0]`), contradicting `hmiss`!
            have hge : a0 ≤ ζ.re := by
              by_contra hlt; push_neg at hlt
              exact hR_miss ζ.re (by dsimp [a0] at hlt; linarith) (hw0_eq ▸ mem_image_of_mem _ hxI)
            have hle : ζ.re ≤ b0 := by
              by_contra hgt; push_neg at hgt
              exact hδ_miss ζ.re ⟨by dsimp [b0] at hgt; linarith [min_le_left (δ / 2) (1 / 2)], hneg.le⟩
                (hw0_eq ▸ mem_image_of_mem _ hxI)
            exact Set.disjoint_left.1 hmiss hw0_tr ⟨hge, hle⟩
          · rw [hzero] at hw0_eq
            exact h0_not (by simpa [realPt] using hw0_eq ▸ mem_image_of_mem _ hxI)
          · -- `ζ.re > 0`: if `realPt x ∈ γ.trace`, then `realPt x ∈ (r.map f).trace ∩ γ.trace ⊆ {γ.finish}`, impossible since `γ.finish ∈ half`!
            -- Otherwise `realPt x ∉ γ.trace = (a.segment t).trace` and `x < 0` (since `pt 0 = γ.start ∈ γ.trace`),
            -- contradicting `zipChart_pos_ne_neg_real`!
            by_cases hmemγ : realPt x ∈ γ.trace
            · have hfin_eq : realPt x = γ.finish := hr_int ⟨htr_map ▸ ⟨realPt ζ.re, hw0_tr, hw0_eq⟩, hmemγ⟩
              obtain ⟨z', hz', hz'e⟩ := hfin_half
              rw [← hfin_eq] at hz'e
              have := congrArg Complex.im (OnePoint.coe_injective hz'e)
              simp only [Complex.ofReal_im] at this; exact hz'.ne' this
            · have hx_ne0 : x ≠ 0 := by
                rintro rfl
                have hstart : pt 0 ∈ γ.trace := by
                  rw [← hseg]
                  have : (a.segment t).start = pt 0 := by
                    rw [StrongMarkov.segment_eq_part haGood.1 haGood.2.1 t, N1_1J.part_start]
                    have hraw := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated haGood.1)
                    change a.path.start = pt 0
                    rw [hraw, N4_3Rep.start_ofRaw]
                    rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated haGood.1)]
                    exact (N6_2.fromTime_zero a).trans (by rw [haGood.1.1.1])
                  exact this ▸ N9_8.run_mem_trace _ 0
                exact hmemγ (by simpa [realPt] using hstart)
              have hx_neg : x < 0 := lt_of_le_of_ne hxI.2 hx_ne0
              have hzeq : a.zipChart t (realPt ζ.re) = realPt x :=
                (hf_eq (N9_8.realPt_mem_closure_half ζ.re)).symm.trans hw0_eq
              exact zipChart_pos_ne_neg_real haGood ht0 hpos hx_neg (hseg ▸ hmemγ) hzeq
    have hle_m : chordal k (StrongMarkov.segWord w γ) {r : Curve | Disjoint r.realTrace (Icc a0 b0)} ≤
        chordal k (StrongMarkov.segWord w γ) ((fun r : Curve => r.map f) ⁻¹'
          {d : Curve | Disjoint d.trace (realPt '' Icc (-M) 0)}) :=
      measure_mono_ae hsub_ae
    exact hpos_r.trans_le hle_m
  -- Transfer positivity from `K γ = (κ γ).map tailM` back to `κ γ`!
  have hmeas_av : MeasurableSet {d : Curve | Disjoint d.trace (realPt '' Icc (-M) 0)} :=
    N4_1.measurableSet_disjoint_trace hK_comp
  have h1 : κ γ (tailM ⁻¹' {d : Curve | Disjoint d.trace (realPt '' Icc (-M) 0)}) =
      K γ {d : Curve | Disjoint d.trace (realPt '' Icc (-M) 0)} := by
    rw [← hmapγ, Measure.map_apply htailM_m hmeas_av]
  have hle_κ : κ γ (tailM ⁻¹' {d : Curve | Disjoint d.trace (realPt '' Icc (-M) 0)}) ≤
      κ γ {c | c.Simple ∧ halfChord c ∧ S.cut c = γ ∧ (S.cut c).finish ∈ half ∧
        Disjoint (S.tail c).trace (realPt '' Icc (-M) 0)} := by
    refine measure_mono_ae ?_
    filter_upwards [hgoodγ, htailγ] with c hc htc hdisj
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, htc.symm ▸ hdisj⟩
  exact (h1 ▸ hmap_pos).trans_le hle_κ

/-! ### Local transition launch and prefix-law equivalence for initial right pockets -/

/-- If a continuous real function `φ` on `halfDisk S` is a `Lift` of a holomorphic function `g`
with positive real derivative at every `x ∈ Ioo (-S) S`, then there is a single integer `n : ℤ`
such that `φ z → n * (2 * π)` as `z → x` in `halfDisk S` for all `x ∈ Ioo (-S) S`. -/
theorem tendsto_lift_const_turn_on_Ioo {S : ℝ} (hS : 0 < S) {f : ℂ → ℂ} {φ : ℂ → ℝ}
    (hLift : Lift (halfDisk S) f φ)
    {g : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U) (hgd : DifferentiableOn ℂ g U)
    (hsub : ∀ z : ℂ, (z ∈ halfDisk S ∨ (z.im = 0 ∧ z.re ∈ Ioo (-S) S)) → z ∈ U)
    (heq : EqOn g f (halfDisk S))
    (hder : ∀ x ∈ Ioo (-S) S, ∃ d : ℝ, 0 < d ∧ deriv g (x : ℂ) = (d : ℂ)) :
    ∃ n : ℤ, ∀ x ∈ Ioo (-S) S,
      Tendsto φ (𝓝[halfDisk S] (x : ℂ)) (𝓝 ((n : ℝ) * (2 * Real.pi))) := by
  -- For each `x ∈ (-S, S)`, `deriv g` is continuous near `x` with value `d > 0`, so on a small
  -- ball `B(x, r) ∩ halfDisk S`, `(deriv f z).arg → 0` and `(φ z - (deriv f z).arg) / (2π) ∈ ℤ` is constant `n x`.
  have hloc : ∀ x ∈ Ioo (-S) S, ∃ r > 0, ∃ n : ℤ,
      Ioo (x - r) (x + r) ⊆ Ioo (-S) S ∧
      ∀ z ∈ Metric.ball (x : ℂ) r ∩ halfDisk S,
        φ z = (n : ℝ) * (2 * Real.pi) + (deriv f z).arg := by
    intro x hx
    obtain ⟨d, hd, hdx⟩ := hder x hx
    have hcont_d : ContinuousAt (deriv g) (x : ℂ) :=
      ((hgd.analyticOnNhd hUo).deriv.continuousOn).continuousAt
        (hUo.mem_nhds (hsub (x : ℂ) (Or.inr ⟨by simp, by simpa using hx⟩)))
    have hpos_re : ∀ᶠ z in 𝓝 (x : ℂ), 0 < (deriv g z).re := by
      have h1 : Tendsto (fun z => (deriv g z).re) (𝓝 (x : ℂ)) (𝓝 d) := by
        have hc : Tendsto (fun z => (deriv g z).re) (𝓝 (x : ℂ)) (𝓝 (deriv g (x : ℂ)).re) :=
          (Complex.continuous_re.tendsto _).comp hcont_d.tendsto
        rwa [hdx, Complex.ofReal_re] at hc
      exact h1 (Ioi_mem_nhds hd)
    obtain ⟨r1, hr1, hball1⟩ := Metric.eventually_nhds_iff.1 hpos_re
    set r := min r1 (min (x - (-S)) (S - x)) / 2
    have hr : 0 < r := div_pos (lt_min hr1 (lt_min (by linarith [hx.1]) (by linarith [hx.2]))) (by norm_num)
    have hIoo : Ioo (x - r) (x + r) ⊆ Ioo (-S) S := fun t ht => by
      have hr_l : r ≤ (x - (-S)) / 2 := by
        dsimp [r]; linarith [min_le_right r1 (min (x - (-S)) (S - x)), min_le_left (x - (-S)) (S - x)]
      have hr_r : r ≤ (S - x) / 2 := by
        dsimp [r]; linarith [min_le_right r1 (min (x - (-S)) (S - x)), min_le_right (x - (-S)) (S - x)]
      exact ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩
    set V := Metric.ball (x : ℂ) r ∩ halfDisk S
    have hV_conv : Convex ℝ V := by
      refine (convex_ball (x : ℂ) r).inter ?_
      have : halfDisk S = QuantumZipper.H ∩ Metric.ball (0 : ℂ) S := rfl
      rw [this]
      exact (convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) S)
    have hV_ne : V.Nonempty := by
      refine ⟨(x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith
      · refine ⟨by show 0 < ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I).im; simp only [Complex.add_im,
            Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            zero_add, add_zero]; exact half_pos hr, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖(x : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I‖ ≤ |x| + r / 2 := by
          calc _ ≤ ‖(x : ℂ)‖ + ‖((r / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |x| + r / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        have h2 : |x| + r ≤ S := by
          have hr_l : r ≤ (x - (-S)) / 2 := by
            dsimp [r]; linarith [min_le_right r1 (min (x - (-S)) (S - x)), min_le_left (x - (-S)) (S - x)]
          have hr_r : r ≤ (S - x) / 2 := by
            dsimp [r]; linarith [min_le_right r1 (min (x - (-S)) (S - x)), min_le_right (x - (-S)) (S - x)]
          rcases le_total 0 x with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [hx.2]
          · rw [abs_of_nonpos h0]; linarith [hx.1]
        linarith
    have hderiv_eq : ∀ z ∈ V, deriv f z = deriv g z := fun z hz => by
      have hopenH : IsOpen (halfDisk S) := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
      exact (Filter.eventuallyEq_iff_exists_mem.2 ⟨halfDisk S, hopenH.mem_nhds hz.2, heq.symm⟩).deriv_eq
    have hre_pos_V : ∀ z ∈ V, 0 < (deriv f z).re := fun z hz => by
      rw [hderiv_eq z hz]
      exact hball1 (lt_of_lt_of_le (Metric.mem_ball.1 hz.1)
        (by dsimp [r]; linarith [min_le_left r1 (min (x - (-S)) (S - x))]))
    have hcont_q : ContinuousOn (fun z => (φ z - (deriv f z).arg) / (2 * Real.pi)) V := by
      refine ((hLift.1.mono inter_subset_right).sub ?_).div_const _
      intro z hz
      have hopenH : IsOpen (halfDisk S) := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
      have h1 : ContinuousAt (fun w => (deriv g w).arg) z :=
        (Complex.continuousAt_arg (Or.inl (hderiv_eq z hz ▸ hre_pos_V z hz))).comp
          (((hgd.analyticOnNhd hUo).deriv.continuousOn).continuousAt
            (hUo.mem_nhds (hsub z (Or.inl hz.2))))
      exact (h1.congr (Filter.eventuallyEq_iff_exists_mem.2 ⟨halfDisk S, hopenH.mem_nhds hz.2, fun w hw => by
          have := (Filter.eventuallyEq_iff_exists_mem.2 ⟨halfDisk S, hopenH.mem_nhds hw, heq.symm⟩).deriv_eq
          rw [this]⟩)).continuousWithinAt
    have hint_V : ∀ z ∈ V, ∃ m : ℤ, (φ z - (deriv f z).arg) / (2 * Real.pi) = m := fun z hz => by
      have harg := hLift.2 z hz.2
      have hne0 : deriv f z ≠ 0 := harg.1
      have h1 : Complex.exp ((φ z : ℂ) * Complex.I) = Complex.exp (((deriv f z).arg : ℂ) * Complex.I) := by
        have harg2 : deriv f z = (‖deriv f z‖ : ℂ) * Complex.exp ((φ z : ℂ) * Complex.I) := harg.2
        have hn : (‖deriv f z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne0)
        exact mul_left_cancel₀ hn (harg2.symm.trans (Complex.norm_mul_exp_arg_mul_I (deriv f z)).symm)
      rw [Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨m, hm⟩ := h1
      refine ⟨m, ?_⟩
      have h2 : ((φ z - (deriv f z).arg : ℝ) : ℂ) * Complex.I = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination hm
      have h3 : φ z - (deriv f z).arg = (m : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
      rw [h3, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    obtain ⟨z0, hz0⟩ := hV_ne
    obtain ⟨n, hn⟩ := hint_V z0 hz0
    refine ⟨r, hr, n, hIoo, fun z hz => ?_⟩
    -- Connectedness of `V` forces the integer-valued continuous function to be constant `n`!
    have hconst : (φ z - (deriv f z).arg) / (2 * Real.pi) = n := by
      have hconn := hV_conv.isPreconnected
      set F : ℂ → ℝ := fun w => (φ w - (deriv f w).arg) / (2 * Real.pi)
      have him_conn : IsPreconnected (F '' V) := hconn.image F hcont_q
      have hFn : F z0 = n := hn
      by_contra hne
      have hlt_or_gt : F z < (n : ℝ) - 1 / 2 ∨ (n : ℝ) + 1 / 2 < F z := by
        obtain ⟨m, hm⟩ := hint_V z hz
        have hmn : m ≠ n := fun h => hne (hm.trans (by rw [h]))
        have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
          rw [show (m : ℝ) - (n : ℝ) = ((m - n : ℤ) : ℝ) by push_cast; ring, ← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmn)
        have hFm : F z = m := hm
        rw [← hFm] at h1
        rcases le_or_gt 0 (F z - n) with h0 | h0
        · rw [abs_of_nonneg h0] at h1; right; linarith
        · rw [abs_of_neg h0] at h1; left; linarith
      have hmem_mid : ∀ t ∈ F '' V, t ≠ (n : ℝ) - 1 / 2 ∧ t ≠ (n : ℝ) + 1 / 2 := by
        rintro _ ⟨w', hw', rfl⟩
        obtain ⟨m, hm⟩ := hint_V w' hw'
        have hFm : F w' = m := hm
        constructor <;> intro heq <;> {
          have h2 : (m : ℝ) = (n : ℝ) - 1 / 2 ∨ (m : ℝ) = (n : ℝ) + 1 / 2 := by
            rw [← hFm]; first | exact Or.inl heq | exact Or.inr heq
          rcases h2 with h2 | h2
          · have : (2 * (m - n) : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (m - n) : ℝ) = -1)
            omega
          · have : (2 * (m - n) : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (m - n) : ℝ) = 1)
            omega
        }
      rcases hlt_or_gt with hlt | hgt
      · have hmem := him_conn.ordConnected.out (mem_image_of_mem F hz) (hFn ▸ mem_image_of_mem F hz0)
          ⟨hlt.le, by linarith⟩
        exact (hmem_mid _ hmem).1 rfl
      · have hmem := him_conn.ordConnected.out (hFn ▸ mem_image_of_mem F hz0) (mem_image_of_mem F hz)
          ⟨by linarith, hgt.le⟩
        exact (hmem_mid _ hmem).2 rfl
    have hmul := congrArg (· * (2 * Real.pi)) hconst
    rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at hmul
    linarith
  -- The integer `n` at `x = 0` works for EVERY `x ∈ Ioo (-S) S` by connectedness of `Ioo (-S) S`!
  choose r hr n hIoo hφ using fun x : Ioo (-S) S => hloc x.1 x.2
  have hn_const : ∀ x : Ioo (-S) S, n x = n ⟨0, ⟨by linarith, hS⟩⟩ := by
    let S0 : Set ℝ := {t ∈ Ioo (-S) S | ∃ h : t ∈ Ioo (-S) S, n ⟨t, h⟩ = n ⟨0, ⟨by linarith, hS⟩⟩}
    let S1 : Set ℝ := {t ∈ Ioo (-S) S | ∃ h : t ∈ Ioo (-S) S, n ⟨t, h⟩ ≠ n ⟨0, ⟨by linarith, hS⟩⟩}
    have hloc_eq : ∀ x y : Ioo (-S) S, |x.1 - y.1| < min (r x) (r y) → n x = n y := by
      intro x y hxy
      set ε := min (r x) (r y) - |x.1 - y.1|
      have hε : 0 < ε := sub_pos.2 hxy
      set z : ℂ := ((x.1 + y.1) / 2 : ℝ) + ((min (ε / 2) (S / 4) : ℝ) : ℂ) * Complex.I
      -- `z ∈ ball x (r x) ∩ ball y (r y) ∩ halfDisk S`
      -- Simpler: pick `z = x + i * t` with `0 < t < min (r x) (r y - |x - y|) / 2` and `t < S - |x|`!
      set δ0 := min (r x) (min (r y - |x.1 - y.1|) (S - |x.1|)) / 2
      have hδ0 : 0 < δ0 := div_pos (lt_min (hr x) (lt_min (sub_pos.2 (hxy.trans_le (min_le_right _ _)))
        (sub_pos.2 (abs_lt.2 x.2)))) (by norm_num)
      set w : ℂ := (x.1 : ℂ) + (δ0 : ℂ) * Complex.I
      have hwH : w ∈ halfDisk S := by
        refine ⟨by show 0 < w.im; simp [w, hδ0], ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖w‖ ≤ |x.1| + δ0 := by
          calc ‖w‖ ≤ ‖(x.1 : ℂ)‖ + ‖(δ0 : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |x.1| + δ0 := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        have hδ_le : δ0 ≤ (S - |x.1|) / 2 := by
          dsimp [δ0]; linarith [min_le_right (r x) (min (r y - |x.1 - y.1|) (S - |x.1|)),
            min_le_right (r y - |x.1 - y.1|) (S - |x.1|)]
        linarith
      have hwx : w ∈ Metric.ball (x.1 : ℂ) (r x) := by
        rw [Metric.mem_ball, dist_eq_norm, show w - (x.1 : ℂ) = (δ0 : ℂ) * Complex.I by ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        have hδ_le : δ0 ≤ r x / 2 := by dsimp [δ0]; linarith [min_le_left (r x) (min (r y - |x.1 - y.1|) (S - |x.1|))]
        linarith [hr x]
      have hwy : w ∈ Metric.ball (y.1 : ℂ) (r y) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h2 : w - (y.1 : ℂ) = ((x.1 - y.1 : ℝ) : ℂ) + (δ0 : ℂ) * Complex.I := by
          simp [w]; ring
        rw [h2]
        have h1 : ‖((x.1 - y.1 : ℝ) : ℂ) + (δ0 : ℂ) * Complex.I‖ ≤ |x.1 - y.1| + δ0 := by
          calc _ ≤ ‖((x.1 - y.1 : ℝ) : ℂ)‖ + ‖(δ0 : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |x.1 - y.1| + δ0 := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul,
                Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        have hδ_le : δ0 ≤ (r y - |x.1 - y.1|) / 2 := by
          dsimp [δ0]; linarith [min_le_right (r x) (min (r y - |x.1 - y.1|) (S - |x.1|)),
            min_le_left (r y - |x.1 - y.1|) (S - |x.1|)]
        have hpos_ry : 0 < r y - |x.1 - y.1| := sub_pos.2 (hxy.trans_le (min_le_right _ _))
        linarith
      have h1 := hφ x w ⟨hwx, hwH⟩
      have h2 := hφ y w ⟨hwy, hwH⟩
      have h3 : ((n x : ℝ) - (n y : ℝ)) * (2 * Real.pi) = 0 := by linarith
      have h4 : (n x : ℝ) = (n y : ℝ) := by
        have := (mul_eq_zero.1 h3).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        linarith
      exact_mod_cast h4
    have hopen0 : IsOpen S0 := by
      rw [Metric.isOpen_iff]
      rintro t ⟨ht, _, hnt⟩
      refine ⟨r ⟨t, ht⟩, hr ⟨t, ht⟩, fun s hs => ?_⟩
      have hsI : s ∈ Ioo (-S) S := hIoo ⟨t, ht⟩ ⟨by linarith [(abs_lt.1 (Metric.mem_ball.1 hs)).1],
        by linarith [(abs_lt.1 (Metric.mem_ball.1 hs)).2]⟩
      refine ⟨hsI, hsI, ?_⟩
      -- Wait: `|s - t| < r t` might not be `< r s`, so use intermediate point or directly open neighborhood where `φ = n t * 2π + arg`!
      -- Even simpler: pick `w = s + i * δ` inside `ball t (r t) ∩ ball s (r s) ∩ halfDisk S`!
      have hst : |s - t| < r ⟨t, ht⟩ := by simpa [Real.dist_eq] using Metric.mem_ball.1 hs
      set δ0 := min (r ⟨s, hsI⟩) (min (r ⟨t, ht⟩ - |s - t|) (S - |s|)) / 2
      have hδ0 : 0 < δ0 := div_pos (lt_min (hr ⟨s, hsI⟩) (lt_min (sub_pos.2 hst)
        (sub_pos.2 (abs_lt.2 hsI)))) (by norm_num)
      set w : ℂ := (s : ℂ) + (δ0 : ℂ) * Complex.I
      have hwH : w ∈ halfDisk S := by
        refine ⟨by show 0 < w.im; simp [w, hδ0], ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖w‖ ≤ |s| + δ0 := by
          calc ‖w‖ ≤ ‖(s : ℂ)‖ + ‖(δ0 : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |s| + δ0 := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        have hδ_le : δ0 ≤ (S - |s|) / 2 := by
          dsimp [δ0]; linarith [min_le_right (r ⟨s, hsI⟩) (min (r ⟨t, ht⟩ - |s - t|) (S - |s|)),
            min_le_right (r ⟨t, ht⟩ - |s - t|) (S - |s|)]
        linarith
      have hws : w ∈ Metric.ball (s : ℂ) (r ⟨s, hsI⟩) := by
        rw [Metric.mem_ball, dist_eq_norm, show w - (s : ℂ) = (δ0 : ℂ) * Complex.I by ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        have hδ_le : δ0 ≤ r ⟨s, hsI⟩ / 2 := by
          dsimp [δ0]; linarith [min_le_left (r ⟨s, hsI⟩) (min (r ⟨t, ht⟩ - |s - t|) (S - |s|))]
        linarith [hr ⟨s, hsI⟩]
      have hwt : w ∈ Metric.ball (t : ℂ) (r ⟨t, ht⟩) := by
        rw [Metric.mem_ball, dist_eq_norm, show w - (t : ℂ) = ((s - t : ℝ) : ℂ) + (δ0 : ℂ) * Complex.I by simp [w]; ring]
        have h1 : ‖((s - t : ℝ) : ℂ) + (δ0 : ℂ) * Complex.I‖ ≤ |s - t| + δ0 := by
          calc _ ≤ ‖((s - t : ℝ) : ℂ)‖ + ‖(δ0 : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |s - t| + δ0 := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        have hδ_le : δ0 ≤ (r ⟨t, ht⟩ - |s - t|) / 2 := by
          dsimp [δ0]; linarith [min_le_right (r ⟨s, hsI⟩) (min (r ⟨t, ht⟩ - |s - t|) (S - |s|)),
            min_le_left (r ⟨t, ht⟩ - |s - t|) (S - |s|)]
        linarith
      have h1 := hφ ⟨s, hsI⟩ w ⟨hws, hwH⟩
      have h2 := hφ ⟨t, ht⟩ w ⟨hwt, hwH⟩
      have h3 : ((n ⟨s, hsI⟩ : ℝ) - (n ⟨t, ht⟩ : ℝ)) * (2 * Real.pi) = 0 := by linarith
      have h4 : n ⟨s, hsI⟩ = n ⟨t, ht⟩ := by
        have := (mul_eq_zero.1 h3).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        exact_mod_cast (by linarith : (n ⟨s, hsI⟩ : ℝ) = (n ⟨t, ht⟩ : ℝ))
      exact h4.trans hnt
    have hopen1 : IsOpen S1 := by
      rw [Metric.isOpen_iff]
      rintro t ⟨ht, _, hnt⟩
      refine ⟨r ⟨t, ht⟩, hr ⟨t, ht⟩, fun s hs => ?_⟩
      have hsI : s ∈ Ioo (-S) S := hIoo ⟨t, ht⟩ ⟨by linarith [(abs_lt.1 (Metric.mem_ball.1 hs)).1],
        by linarith [(abs_lt.1 (Metric.mem_ball.1 hs)).2]⟩
      refine ⟨hsI, hsI, ?_⟩
      have hst : |s - t| < r ⟨t, ht⟩ := by simpa [Real.dist_eq] using Metric.mem_ball.1 hs
      set δ0 := min (r ⟨s, hsI⟩) (min (r ⟨t, ht⟩ - |s - t|) (S - |s|)) / 2
      have hδ0 : 0 < δ0 := div_pos (lt_min (hr ⟨s, hsI⟩) (lt_min (sub_pos.2 hst)
        (sub_pos.2 (abs_lt.2 hsI)))) (by norm_num)
      set w : ℂ := (s : ℂ) + (δ0 : ℂ) * Complex.I
      have hwH : w ∈ halfDisk S := by
        refine ⟨by show 0 < w.im; simp [w, hδ0], ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖w‖ ≤ |s| + δ0 := by
          calc ‖w‖ ≤ ‖(s : ℂ)‖ + ‖(δ0 : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |s| + δ0 := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        have hδ_le : δ0 ≤ (S - |s|) / 2 := by
          dsimp [δ0]; linarith [min_le_right (r ⟨s, hsI⟩) (min (r ⟨t, ht⟩ - |s - t|) (S - |s|)),
            min_le_right (r ⟨t, ht⟩ - |s - t|) (S - |s|)]
        linarith
      have hws : w ∈ Metric.ball (s : ℂ) (r ⟨s, hsI⟩) := by
        rw [Metric.mem_ball, dist_eq_norm, show w - (s : ℂ) = (δ0 : ℂ) * Complex.I by ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        have hδ_le : δ0 ≤ r ⟨s, hsI⟩ / 2 := by
          dsimp [δ0]; linarith [min_le_left (r ⟨s, hsI⟩) (min (r ⟨t, ht⟩ - |s - t|) (S - |s|))]
        linarith [hr ⟨s, hsI⟩]
      have hwt : w ∈ Metric.ball (t : ℂ) (r ⟨t, ht⟩) := by
        rw [Metric.mem_ball, dist_eq_norm, show w - (t : ℂ) = ((s - t : ℝ) : ℂ) + (δ0 : ℂ) * Complex.I by simp [w]; ring]
        have h1 : ‖((s - t : ℝ) : ℂ) + (δ0 : ℂ) * Complex.I‖ ≤ |s - t| + δ0 := by
          calc _ ≤ ‖((s - t : ℝ) : ℂ)‖ + ‖(δ0 : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |s - t| + δ0 := by rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        have hδ_le : δ0 ≤ (r ⟨t, ht⟩ - |s - t|) / 2 := by
          dsimp [δ0]; linarith [min_le_right (r ⟨s, hsI⟩) (min (r ⟨t, ht⟩ - |s - t|) (S - |s|)),
            min_le_left (r ⟨t, ht⟩ - |s - t|) (S - |s|)]
        linarith
      have h1 := hφ ⟨s, hsI⟩ w ⟨hws, hwH⟩
      have h2 := hφ ⟨t, ht⟩ w ⟨hwt, hwH⟩
      have h3 : ((n ⟨s, hsI⟩ : ℝ) - (n ⟨t, ht⟩ : ℝ)) * (2 * Real.pi) = 0 := by linarith
      have h4 : n ⟨s, hsI⟩ = n ⟨t, ht⟩ := by
        have := (mul_eq_zero.1 h3).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        exact_mod_cast (by linarith : (n ⟨s, hsI⟩ : ℝ) = (n ⟨t, ht⟩ : ℝ))
      exact fun heq => hnt (h4.symm.trans heq)
    intro x
    by_contra hne
    have hconn : IsPreconnected (Ioo (-S) S) := isPreconnected_Ioo
    have hcov : Ioo (-S) S ⊆ S0 ∪ S1 := fun t ht => by
      by_cases h : n ⟨t, ht⟩ = n ⟨0, ⟨by linarith, hS⟩⟩
      · exact Or.inl ⟨ht, ht, h⟩
      · exact Or.inr ⟨ht, ht, h⟩
    have hne0 : (Ioo (-S) S ∩ S0).Nonempty := ⟨0, ⟨by linarith, hS⟩, ⟨by linarith, hS⟩, ⟨by linarith, hS⟩, rfl⟩
    have hne1 : (Ioo (-S) S ∩ S1).Nonempty := ⟨x.1, x.2, x.2, x.2, hne⟩
    obtain ⟨t, -, ⟨-, ht0, h0⟩, ⟨-, ht1, h1⟩⟩ := hconn S0 S1 hopen0 hopen1 hcov hne0 hne1
    exact h1 h0
  refine ⟨n ⟨0, ⟨by linarith, hS⟩⟩, fun x hx => ?_⟩
  obtain ⟨d, hd, hdx⟩ := hder x hx
  have hlim_arg : Tendsto (fun z => (deriv g z).arg) (𝓝[halfDisk S] (x : ℂ)) (𝓝 0) := by
    have hcont_d : ContinuousAt (deriv g) (x : ℂ) :=
      ((hgd.analyticOnNhd hUo).deriv.continuousOn).continuousAt
        (hUo.mem_nhds (hsub (x : ℂ) (Or.inr ⟨by simp, by simpa using hx⟩)))
    have h1 : Tendsto (fun z => (deriv g z).arg) (𝓝 (x : ℂ)) (𝓝 ((d : ℂ).arg)) := by
      have hc := (Complex.continuousAt_arg (Or.inl (by rw [hdx]; exact hd))).comp hcont_d
      rw [← show (deriv g (x : ℂ)).arg = (d : ℂ).arg by rw [hdx]]
      exact hc.tendsto
    rw [Complex.arg_ofReal_of_nonneg hd.le] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hlim_sum : Tendsto (fun z => (n ⟨0, ⟨by linarith, hS⟩⟩ : ℝ) * (2 * Real.pi) + (deriv g z).arg)
      (𝓝[halfDisk S] (x : ℂ)) (𝓝 ((n ⟨0, ⟨by linarith, hS⟩⟩ : ℝ) * (2 * Real.pi) + 0)) :=
    tendsto_const_nhds.add hlim_arg
  have hlim_sum' : Tendsto (fun z => (n ⟨0, ⟨by linarith, hS⟩⟩ : ℝ) * (2 * Real.pi) + (deriv g z).arg)
      (𝓝[halfDisk S] (x : ℂ)) (𝓝 ((n ⟨0, ⟨by linarith, hS⟩⟩ : ℝ) * (2 * Real.pi))) := by
    simpa only [add_zero] using hlim_sum
  refine hlim_sum'.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr ⟨x, hx⟩))),
    self_mem_nhdsWithin] with z hzb hzH
  have hdeq : deriv f z = deriv g z :=
    (Filter.eventuallyEq_iff_exists_mem.2 ⟨halfDisk S,
      ((QuantumZipper.isOpen_H.inter Metric.isOpen_ball)).mem_nhds hzH, heq.symm⟩).deriv_eq
  rw [← hdeq, ← hn_const ⟨x, hx⟩, ← hφ ⟨x, hx⟩ z ⟨hzb, hzH⟩]

/-- **Transition chart and prefix-law equivalence for initial right pockets.**
Given simple half-chords `x₁, x₂` agreeing on an initial arc `x₁.part 0 u₀ = x₂.part 0 v₀` and
initial right pockets `p₁, p₂` (`pᵢ.first = 0`, `pᵢ.exit = realPt qᵢ`, `qᵢ > 0`), there exists
`r > 0` such that `K_cut := p₁.chart '' (N6_3Nest.semiCap r).edge.trace` is a compact crosscut
satisfying `Equivalent ((inChart p₁.chart (chordal k v₁)).map (·.through K_cut))
((inChart p₂.chart (chordal k v₂)).map (·.through K_cut))`, and the preimages of `K_cut` in both
pockets meet `realPt '' ℝ` in at most 2 nonzero points and are hit a.s. by `chordal k vᵢ`. -/
theorem initial_pocket_transition_equiv {k a : ℝ} (hk : flowing k) (ha0 : 0 < a) (ha2 : a < 2)
    {w : Word} (hw : w.legal)
    {x₁ x₂ : Curve} (hx₁ : x₁.Simple ∧ halfChord x₁) (hx₂ : x₂.Simple ∧ halfChord x₂)
    {u₀ v₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1)
    (hagree : x₁.part 0 u₀ = x₂.part 0 v₀)
    {p₁ p₂ : Pocket} (hp₁ : p₁.ofChord x₁) (hp₁s : p₁.side = .right) (hp₁f : p₁.first = 0)
    (hp₂ : p₂.ofChord x₂) (hp₂s : p₂.side = .right) (hp₂f : p₂.first = 0)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁e : p₁.exit = realPt q₁)
    (hq₂ : 0 < q₂) (hq₂e : p₂.exit = realPt q₂)
    {v₁ v₂ : Word} (hv₁_leg : v₁.legal) (hv₁_read : p₁.readsWord w v₁ (a - 2))
    (hv₂_leg : v₂.legal) (hv₂_read : p₂.readsWord w v₂ (a - 2)) :
    ∃ (r : ℝ) (Φ : SphereMap), 0 < r ∧
      (let K₁ := (N6_3Nest.semiCap r).edge.trace
       let K₂ := Φ '' K₁
       let K_cut := p₁.chart '' K₁
       IsCompact K₁ ∧ IsCompact K₂ ∧ IsCompact K_cut ∧
       K₂ ⊆ closure half ∧ p₂.chart '' K₂ = K_cut ∧
       pt 0 ∉ K₁ ∧ pole ∉ K₁ ∧ pt 0 ∉ K₂ ∧ pole ∉ K₂ ∧
       (K₁ ∩ realPt '' univ).Finite ∧ (K₂ ∩ realPt '' univ).Finite ∧
       (∀ᵐ c ∂chordal k v₁, ¬ Disjoint c.trace K₁) ∧
       (∀ᵐ c ∂chordal k v₂, ¬ Disjoint c.trace K₂) ∧
       (∀ y : Curve, y.trace ⊆ closure half → (y.map p₁.chart).through K_cut = (y.through K₁).map p₁.chart) ∧
       (∀ y : Curve, y.trace ⊆ closure half → (y.map p₂.chart).through K_cut = (y.through K₂).map p₂.chart) ∧
       (∀ y : Curve, y.trace ⊆ closure half → y.start ≠ y.finish → (y.map p₁.chart).after ((y.map p₁.chart).through K_cut) = (y.after (y.through K₁)).map p₁.chart) ∧
       (∀ y : Curve, y.trace ⊆ closure half → y.start ≠ y.finish → (y.map p₂.chart).after ((y.map p₂.chart).through K_cut) = (y.after (y.through K₂)).map p₂.chart) ∧
       Equivalent ((inChart p₁.chart (chordal k v₁)).map (fun y => y.through K_cut))
         ((inChart p₂.chart (chordal k v₂)).map (fun y => y.through K_cut))) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hp₁_ent : p₁.entry = pt 0 := by
    unfold Pocket.entry; rw [hp₁.2.2.2.2.1.1.2.1, hp₁f]; exact hx₁.2.1
  have hp₂_ent : p₂.entry = pt 0 := by
    unfold Pocket.entry; rw [hp₂.2.2.2.2.1.1.2.1, hp₂f]; exact hx₂.2.1
  -- Pick `δ > 0` separating `0` from `x₁.part u₀ 1`, `x₂.part v₀ 1`, `q₁`, `q₂`, and nonzero marks of `w`.
  have h0_not1 : pt 0 ∉ (x₁.part u₀ 1).trace := by
    rw [N15_1.trace_part x₁ hu₀.1.le hu₀.2.le le_rfl]
    rintro ⟨t, ht, hte⟩
    have h0 := hx₁.1 ⟨hu₀.1.le.trans ht.1, ht.2⟩ unitInterval.zero_mem (hte.trans hx₁.2.1.symm)
    linarith [ht.1, hu₀.1]
  have h0_not2 : pt 0 ∉ (x₂.part v₀ 1).trace := by
    rw [N15_1.trace_part x₂ hv₀.1.le hv₀.2.le le_rfl]
    rintro ⟨t, ht, hte⟩
    have h0 := hx₂.1 ⟨hv₀.1.le.trans ht.1, ht.2⟩ unitInterval.zero_mem (hte.trans hx₂.2.1.symm)
    linarith [ht.1, hv₀.1]
  have hopen1 : IsOpen (pt ⁻¹' (x₁.part u₀ 1).traceᶜ) :=
    (N4_1.isCompact_trace _).isClosed.isOpen_compl.preimage OnePoint.continuous_coe
  have hopen2 : IsOpen (pt ⁻¹' (x₂.part v₀ 1).traceᶜ) :=
    (N4_1.isCompact_trace _).isClosed.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.isOpen_iff.1 hopen1 (0 : ℂ) h0_not1
  obtain ⟨δ2, hδ2, hball2⟩ := Metric.isOpen_iff.1 hopen2 (0 : ℂ) h0_not2
  have hmark_pos : ∃ δ3 > 0, ∀ m ∈ w.right, m.1 ≠ 0 → δ3 < |m.1| := by
    let S := (w.right.filter fun m => m.1 ≠ 0).map fun m => |m.1|
    by_cases hS : S = []
    · refine ⟨1, one_pos, fun m hm hm0 => ?_⟩
      have : |m.1| ∈ S := List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, decide_eq_true hm0⟩, rfl⟩
      rw [hS] at this; exact absurd this (by simp)
    · have hne : S.toFinset.Nonempty := by
        cases h : S with
        | nil => exact (hS h).elim
        | cons a l => exact ⟨a, List.mem_toFinset.2 (by exact List.mem_cons_self)⟩
      set m0 := S.toFinset.min' hne
      have hm0_pos : 0 < m0 := by
        have hm := List.mem_toFinset.1 (Finset.min'_mem _ hne)
        obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
        have hm0_eq : m0 = |p.1| := hpe.symm
        rw [hm0_eq]
        exact abs_pos.2 (of_decide_eq_true (List.mem_filter.1 hp).2)
      refine ⟨m0 / 2, by positivity, fun m hm hm0 => ?_⟩
      have hle : m0 ≤ |m.1| := Finset.min'_le _ _
        (List.mem_toFinset.2 (List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, decide_eq_true hm0⟩, rfl⟩))
      linarith
  obtain ⟨δ3, hδ3, hδ3_mark⟩ := hmark_pos
  set δ := min (min δ1 δ2) (min (min q₁ q₂) δ3) / 2
  have hδ : 0 < δ := by positivity
  -- Choose `S > 0` small enough that `p₁.chart '' closure (onSphere (hCap S)) ⊆ pt '' ball 0 δ`.
  have hp1_cont0 : ContinuousWithinAt p₁.chart (closure half) (pt 0) :=
    hp₁.2.2.2.2.1.1.1.2 (pt 0) N6_6.pt_zero_mem_closure_half
  have hnb_δ : pt '' Metric.ball (0 : ℂ) δ ∈ 𝓝 (pt 0) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self hδ, rfl⟩
  have hpre_δ : p₁.chart ⁻¹' (pt '' Metric.ball (0 : ℂ) δ) ∈ 𝓝[closure half] (pt 0) := by
    have h1 : p₁.chart (pt 0) = pt 0 := hp₁_ent
    exact hp1_cont0 (h1.symm ▸ hnb_δ)
  rw [Metric.mem_nhdsWithin_iff] at hpre_δ
  -- Extract `S > 0` such that `pt '' K S ⊆ p₁.chart ⁻¹' (pt '' ball 0 δ)` and `p₁.atReal S < δ`.
  have hS_ex : ∃ S > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ S → p₁.chart (pt z) ∈ pt '' Metric.ball (0 : ℂ) δ := by
    have hcont_c : ContinuousWithinAt (p₁.chart ∘ pt) QuantumZipper.Hbar (0 : ℂ) :=
      hp1_cont0.comp OnePoint.continuous_coe.continuousWithinAt
        (fun z hz => StrongMarkov.pt_mem_closure_half' hz)
    have hmem : (p₁.chart ∘ pt) ⁻¹' (pt '' Metric.ball (0 : ℂ) δ) ∈ 𝓝[QuantumZipper.Hbar] (0 : ℂ) := by
      have : (p₁.chart ∘ pt) (0 : ℂ) = pt 0 := hp₁_ent
      exact hcont_c (this.symm ▸ hnb_δ)
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨S0, hS0, hS0_sub⟩ := hmem
    refine ⟨S0 / 2, by positivity, fun z hz hzn => hS0_sub ⟨?_, hz⟩⟩
    rw [Metric.mem_ball, dist_zero_right]; linarith
  obtain ⟨S, hS, hS_ball⟩ := hS_ex
  set r := S / 3
  have hr : 0 < r := by positivity
  set N : Nest := N6_3Nest.semiNest r
  have hN : N.valid := N6_3Nest.semiNest_valid hr
  have h3r : 3 * r = S := by dsimp [r]; ring
  have hcl_outer : closure (onSphere N.outer.inside) = pt '' N6_3Nest.cdisk S := by
    show closure (onSphere (hCap (3 * r))) = _
    rw [h3r, N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi hS]
  have hp1_in_ball : ∀ z ∈ closure (onSphere N.outer.inside), p₁.chart z ∈ pt '' Metric.ball (0 : ℂ) δ := by
    intro z hz
    rw [hcl_outer] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    exact hS_ball w0 hw0.1 hw0.2
  -- Show `x₁.trace` and `x₂.trace` coincide inside `pt '' ball 0 δ`.
  have htrace_eq_ball : ∀ z ∈ pt '' Metric.ball (0 : ℂ) δ, z ∈ x₁.trace ↔ z ∈ x₂.trace := by
    intro z hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    have hnot1 : pt w0 ∉ (x₁.part u₀ 1).trace := hball1 (lt_of_lt_of_le (Metric.mem_ball.1 hw0)
      (by dsimp [δ]; linarith [min_le_left (min δ1 δ2) (min (min q₁ q₂) δ3), min_le_left δ1 δ2]))
    have hnot2 : pt w0 ∉ (x₂.part v₀ 1).trace := hball2 (lt_of_lt_of_le (Metric.mem_ball.1 hw0)
      (by dsimp [δ]; linarith [min_le_left (min δ1 δ2) (min (min q₁ q₂) δ3), min_le_right δ1 δ2]))
    have h1 : pt w0 ∈ x₁.trace ↔ pt w0 ∈ (x₁.part 0 u₀).trace := by
      constructor
      · rintro ⟨t, ht, hte⟩
        rcases le_or_gt t u₀ with hle | hgt
        · rw [N15_1.trace_part x₁ le_rfl hu₀.1.le hu₀.2.le]; exact ⟨t, ⟨ht.1, hle⟩, hte⟩
        · exfalso; apply hnot1; rw [N15_1.trace_part x₁ hu₀.1.le hu₀.2.le le_rfl]
          exact ⟨t, ⟨hgt.le, ht.2⟩, hte⟩
      · intro h; rw [N15_1.trace_part x₁ le_rfl hu₀.1.le hu₀.2.le] at h
        obtain ⟨t, ht, hte⟩ := h; exact ⟨t, ⟨ht.1, ht.2.trans hu₀.2.le⟩, hte⟩
    have h2 : pt w0 ∈ x₂.trace ↔ pt w0 ∈ (x₂.part 0 v₀).trace := by
      constructor
      · rintro ⟨t, ht, hte⟩
        rcases le_or_gt t v₀ with hle | hgt
        · rw [N15_1.trace_part x₂ le_rfl hv₀.1.le hv₀.2.le]; exact ⟨t, ⟨ht.1, hle⟩, hte⟩
        · exfalso; apply hnot2; rw [N15_1.trace_part x₂ hv₀.1.le hv₀.2.le le_rfl]
          exact ⟨t, ⟨hgt.le, ht.2⟩, hte⟩
      · intro h; rw [N15_1.trace_part x₂ le_rfl hv₀.1.le hv₀.2.le] at h
        obtain ⟨t, ht, hte⟩ := h; exact ⟨t, ⟨ht.1, ht.2.trans hv₀.2.le⟩, hte⟩
    rw [h1, h2, hagree]
  -- Show `p₁.chart '' onSphere N.outer.inside ⊆ onSphere p₂.dom`!
  have hp1_sub_p2 : MapsTo p₁.chart (onSphere N.outer.inside) (onSphere p₂.dom) := by
    have hU1_eq : onSphere N.outer.inside = pt '' halfDisk S := by
      show onSphere (hCap (3 * r)) = _; rw [h3r, N6_3Nest.onSphere_hCap]
    have hconn : IsPreconnected (p₁.chart '' onSphere N.outer.inside) := by
      rw [hU1_eq]
      have hconv : Convex ℝ (halfDisk S) :=
        (convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) S)
      exact (hconv.isPreconnected.image pt OnePoint.continuous_coe.continuousOn).image p₁.chart
        (hp₁.2.2.2.2.1.1.1.2.mono (subset_closure.trans (closure_mono (by
          rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩))))
    have hsub_compl : p₁.chart '' onSphere N.outer.inside ⊆ half \ x₂.trace := by
      rintro _ ⟨z, hz, rfl⟩
      have hzH : z ∈ half := by
        rw [hU1_eq] at hz; obtain ⟨w0, hw0, rfl⟩ := hz; exact ⟨w0, hw0.1, rfl⟩
      have hdom1 : p₁.chart z ∈ onSphere p₁.dom := N9_8.image_half hp₁ ▸ mem_image_of_mem _ hzH
      have hnot_x1 : p₁.chart z ∉ x₁.trace := (N6_6Region.dom_in hp₁ hdom1).2
      have hhalf : p₁.chart z ∈ half := (N6_6Region.dom_in hp₁ hdom1).1
      have hballz := hp1_in_ball z (subset_closure hz)
      exact ⟨hhalf, fun hx2 => hnot_x1 ((htrace_eq_ball _ hballz).2 hx2)⟩
    -- Find a point in `(p₁.chart '' onSphere N.outer.inside) ∩ onSphere p₂.dom` near `p₁.chart (realPt (S / 2))`!
    have hmid_base1 : p₁.chart (realPt (S / 2)) ∈ p₁.base :=
      ⟨realPt (S / 2), ⟨S / 2, by rw [hp₁s]; show 0 < (1 : ℝ) * (S / 2); positivity, rfl⟩, rfl⟩
    obtain ⟨y0, hy0_ray, hy0_eq⟩ := hp₁.2.2.2.2.2.1 hmid_base1
    rw [hp₁s] at hy0_ray
    have hy0_pos : 0 < y0 := by have : (0 : ℝ) < (1 : ℝ) * y0 := hy0_ray; linarith
    have hy0_ball : realPt y0 ∈ pt '' Metric.ball (0 : ℂ) δ := by
      rw [hy0_eq]
      exact hp1_in_ball (realPt (S / 2)) (by
        rw [hcl_outer]; refine ⟨((S / 2 : ℝ) : ℂ), ⟨by simp, ?_⟩, rfl⟩
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
    have hy0_lt_δ : y0 < δ := by
      obtain ⟨w0, hw0, hwe⟩ := hy0_ball
      have hwe' : w0 = (y0 : ℂ) := OnePoint.coe_injective hwe
      rw [hwe', Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy0_pos] at hw0
      exact hw0
    have hy0_lt_q2 : y0 < q₂ := lt_of_lt_of_le hy0_lt_δ (by
      dsimp [δ]; linarith [min_le_right (min δ1 δ2) (min (min q₁ q₂) δ3),
        min_le_left (min q₁ q₂) δ3, min_le_right q₁ q₂])
    have hy0_base2 : realPt y0 ∈ p₂.base := by
      have hhb := N5_3.height_base hx₂ hp₂ hp₂s
      have h1 : N3_2.heightOf (realPt y0) ∈ Ioo (N3_2.heightOf (x₂.run p₂.first))
          (N3_2.heightOf (x₂.run p₂.last)) := by
        rw [hp₂f, show x₂.run 0 = x₂.start from rfl, hx₂.2.1]
        have hlast : x₂.run p₂.last = realPt q₂ := hp₂.2.2.2.2.1.1.2.2.symm.trans hq₂e
        rw [hlast]
        exact ⟨heightOf_realPt_lt_of_pos hy0_pos, heightOf_realPt_lt hy0_pos.le hy0_lt_q2⟩
      rw [← hhb] at h1
      obtain ⟨z', hz', hze⟩ := h1
      have hz'_ray : z' ∈ Side.right.physicalRay := hp₂s ▸ hp₂.2.2.2.2.2.1 hz'
      obtain ⟨y', hy', rfl⟩ := hz'_ray
      have hy'_pos : 0 < y' := by have : (0 : ℝ) < (1 : ℝ) * y' := hy'; linarith
      have : y' = y0 := heightOf_realPt_inj hy'_pos.le hy0_pos.le hze
      rwa [this] at hz'
    have hy0_not_x2 : realPt y0 ∉ x₂.trace := Set.disjoint_left.1 hp₂.2.2.2.2.2.2.1 hy0_base2
    obtain ⟨ε0, hε0, hball_x2⟩ := Metric.isOpen_iff.1
      ((N4_1.isCompact_trace x₂).isClosed.isOpen_compl.preimage OnePoint.continuous_coe) (y0 : ℂ) hy0_not_x2
    have hball_sub_p2 : pt '' (Metric.ball (y0 : ℂ) ε0 ∩ QuantumZipper.H) ⊆ onSphere p₂.dom := by
      have hconn_b : IsPreconnected (pt '' (Metric.ball (y0 : ℂ) ε0 ∩ QuantumZipper.H)) :=
        ((convex_ball (y0 : ℂ) ε0).inter (convex_halfSpace_im_gt 0)).isPreconnected.image
          pt OnePoint.continuous_coe.continuousOn
      have hsub_b : pt '' (Metric.ball (y0 : ℂ) ε0 ∩ QuantumZipper.H) ⊆ half \ x₂.trace := by
        rintro _ ⟨z, ⟨hzb, hzH⟩, rfl⟩; exact ⟨⟨z, hzH, rfl⟩, hball_x2 hzb⟩
      have hcl_p2 : realPt y0 ∈ closure (onSphere p₂.dom) := by
        obtain ⟨u, hu, hue⟩ := hy0_base2
        have h1 : MapsTo p₂.chart half (onSphere p₂.dom) := fun w hw =>
          N9_8.image_half hp₂ ▸ mem_image_of_mem _ hw
        have hu_cl : u ∈ closure half := by
          obtain ⟨t, -, rfl⟩ := hu; exact N9_8.realPt_mem_closure_half t
        rw [← hue]
        exact closure_mono h1.image_subset (hp₂.2.2.2.2.1.1.1.2.image_closure ⟨u, hu_cl, rfl⟩)
      have hnb_b : pt '' Metric.ball (y0 : ℂ) ε0 ∈ 𝓝 (realPt y0) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨(y0 : ℂ), Metric.mem_ball_self hε0, rfl⟩
      obtain ⟨z', ⟨w', hw', rfl⟩, hz'2⟩ := mem_closure_iff_nhds.1 hcl_p2 _ hnb_b
      have hw'H : w' ∈ QuantumZipper.H := by
        obtain ⟨ζ, hζ, hζe⟩ := (N6_6Region.dom_in hp₂ hz'2).1
        exact OnePoint.coe_injective hζe ▸ hζ
      obtain ⟨z0, hz0_sub, hz0_eq⟩ := isComp_onSphere hp₂
      rw [hz0_eq] at hz'2 ⊢
      exact (hconn_b.subset_connectedComponentIn ⟨w', ⟨hw', hw'H⟩, rfl⟩ hsub_b).trans
        (by rw [← connectedComponentIn_eq hz'2])
    -- Since `realPt y0 = p₁.chart (realPt (S / 2)) ∈ closure (p₁.chart '' onSphere N.outer.inside)`,
    -- `pt '' Metric.ball (y0 : ℂ) ε0` meets `p₁.chart '' onSphere N.outer.inside`!
    have hcl_im : realPt y0 ∈ closure (p₁.chart '' onSphere N.outer.inside) := by
      rw [hy0_eq]
      have hmem_cl : realPt (S / 2) ∈ closure (onSphere N.outer.inside) := by
        rw [hcl_outer]; refine ⟨((S / 2 : ℝ) : ℂ), ⟨by simp, ?_⟩, rfl⟩
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
      have hc1 : ContinuousOn p₁.chart (closure (onSphere N.outer.inside)) :=
        hp₁.2.2.2.2.1.1.1.2.mono (closure_mono (by
          rw [hU1_eq]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩))
      exact hc1.image_closure ⟨realPt (S / 2), hmem_cl, rfl⟩
    have hnb_b : pt '' Metric.ball (y0 : ℂ) ε0 ∈ 𝓝 (realPt y0) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨(y0 : ℂ), Metric.mem_ball_self hε0, rfl⟩
    have hne_inter : ((p₁.chart '' onSphere N.outer.inside) ∩ onSphere p₂.dom).Nonempty := by
      obtain ⟨z', ⟨w', hw', rfl⟩, hz'1⟩ := mem_closure_iff_nhds.1 hcl_im _ hnb_b
      have hw'H : w' ∈ QuantumZipper.H := by
        obtain ⟨ζ, hζ, hζe⟩ := (hsub_compl hz'1).1
        exact OnePoint.coe_injective hζe ▸ hζ
      exact ⟨pt w', hz'1, hball_sub_p2 ⟨w', ⟨hw', hw'H⟩, rfl⟩⟩
    obtain ⟨w1, hw1_1, hw1_2⟩ := hne_inter
    obtain ⟨z0, hz0_sub, hz0_eq⟩ := isComp_onSphere hp₂
    rw [hz0_eq] at hw1_2 ⊢
    exact fun z hz => ((hconn.subset_connectedComponentIn hw1_1 hsub_compl).trans
      (by rw [← connectedComponentIn_eq hw1_2])) (mem_image_of_mem _ hz)
  -- Define `Φ := InverseOn p₂.chart (closure half) ∘ p₁.chart`, `argΦ z := p₁.arg z - p₂.arg (localCoord Φ z)`.
  set Φ : SphereMap := InverseOn p₂.chart (closure half) ∘ p₁.chart with hΦ_def
  set argΦ : ℂ → ℝ := fun z => p₁.arg z - p₂.arg (localCoord Φ z) with hargΦ_def
  have hp2_bij : Set.BijOn p₂.chart (closure half) (closure (onSphere p₂.dom)) :=
    ⟨fun z hz => closure_mono (image_subset_iff.2 fun w hw => N9_8.image_half hp₂ ▸ mem_image_of_mem _ hw)
        (hp₂.2.2.2.2.1.1.1.2.image_closure ⟨z, hz, rfl⟩),
     hp₂.2.2.2.2.1.2,
     by
       intro y hy
       have hcl_sub : closure (onSphere p₂.dom) ⊆ p₂.chart '' closure half := by
         rw [← N9_8.image_half hp₂]
         exact closure_minimal (image_mono subset_closure)
           (isClosed_closure.isCompact.image_of_continuousOn hp₂.2.2.2.2.1.1.1.2).isClosed
       exact hcl_sub hy⟩
  have hp1_cl_sub : MapsTo p₁.chart (closure (onSphere N.outer.inside)) (closure (onSphere p₂.dom)) :=
    fun z hz => closure_mono hp1_sub_p2.image_subset
      ((hp₁.2.2.2.2.1.1.1.2.mono (closure_mono (by
        show onSphere (hCap (3 * r)) ⊆ half
        rw [h3r, N6_3Nest.onSphere_hCap]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩))).image_closure ⟨z, hz, rfl⟩)
  have hΦ_inv : ∀ z ∈ closure (onSphere N.outer.inside), p₂.chart (Φ z) = p₁.chart z ∧ Φ z ∈ closure half := by
    intro z hz
    have hm := hp1_cl_sub hz
    obtain ⟨w, hw, hwe⟩ := hp2_bij.2.2 hm
    have h1 : Φ z = w := inverseOn_eq hp₂.2.2.2.2.1.2 hw hwe
    exact ⟨by rw [h1, hwe], by rw [h1]; exact hw⟩
  have hΦ_half : MapsTo Φ (onSphere N.outer.inside) half := by
    intro z hz
    obtain ⟨hpe, hcl⟩ := hΦ_inv z (subset_closure hz)
    have hdom2 : p₂.chart (Φ z) ∈ onSphere p₂.dom := hpe ▸ hp1_sub_p2 hz
    obtain ⟨w, hwH, hwe⟩ := (N9_8.image_half hp₂).symm ▸ hdom2
    have := hp₂.2.2.2.2.1.2 hcl (subset_closure hwH) hwe.symm
    exact this ▸ hwH
  have hΦ_cont : ContinuousOn Φ (closure (onSphere N.outer.inside)) := by
    have hinv_c : ContinuousOn (InverseOn p₂.chart (closure half)) (closure (onSphere p₂.dom)) := by
      rw [← hp2_bij.image_eq]
      exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hp₂.2.2.2.2.1.1.1.2 hp₂.2.2.2.2.1.2
    exact hinv_c.comp (hp₁.2.2.2.2.1.1.1.2.mono (closure_mono (by
      show onSphere (hCap (3 * r)) ⊆ half
      rw [h3r, N6_3Nest.onSphere_hCap]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩))) hp1_cl_sub
  have hΦ_inj : InjOn Φ (closure (onSphere N.outer.inside)) := by
    intro a ha b hb hab
    have h1 := (hΦ_inv a ha).1.symm.trans ((congrArg p₂.chart hab).trans (hΦ_inv b hb).1)
    exact hp₁.2.2.2.2.1.2 (closure_mono (by
      show onSphere (hCap (3 * r)) ⊆ half
      rw [h3r, N6_3Nest.onSphere_hCap]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩) ha)
      (closure_mono (by
        show onSphere (hCap (3 * r)) ⊆ half
        rw [h3r, N6_3Nest.onSphere_hCap]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩) hb) h1
  have hΦ_zero : Φ (pt 0) = pt 0 := by
    have h0_cl : pt 0 ∈ closure (onSphere N.outer.inside) := by
      rw [hcl_outer]; exact ⟨0, ⟨by simp, by simp [hS.le]⟩, rfl⟩
    exact hp₂.2.2.2.2.1.2 (hΦ_inv _ h0_cl).2 N6_6.pt_zero_mem_closure_half
      ((hΦ_inv _ h0_cl).1.trans (hp₁_ent.trans hp₂_ent.symm))
  have hΦ_no_pole : pole ∉ Φ '' closure (onSphere N.outer.inside) := by
    rintro ⟨z, hz, hze⟩
    have h1 := (hΦ_inv z hz).1
    rw [hze] at h1
    have h2 : p₁.chart z = realPt q₂ := h1.symm.trans hq₂e
    have hballz := hp1_in_ball z hz
    rw [h2] at hballz
    obtain ⟨w0, hw0, hwe⟩ := hballz
    have hwe' : w0 = (q₂ : ℂ) := OnePoint.coe_injective hwe
    rw [hwe', Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq₂] at hw0
    have : δ < q₂ := by
      dsimp [δ]; linarith [min_le_right (min δ1 δ2) (min (min q₁ q₂) δ3),
        min_le_left (min q₁ q₂) δ3, min_le_right q₁ q₂]
    linarith
  -- Show `Φ` maps `realPt '' [-S, S]` into `realPt '' ℝ` (preserving signs!).
  have hΦ_real : ∀ x ∈ Icc (-S) S, ∃ y : ℝ, Φ (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y) := by
    intro x hx
    have hx_cl : realPt x ∈ closure (onSphere N.outer.inside) := by
      rw [hcl_outer]; refine ⟨(x : ℂ), ⟨by simp, ?_⟩, rfl⟩
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
    obtain ⟨hpe, hcl⟩ := hΦ_inv (realPt x) hx_cl
    have hne_pole : Φ (realPt x) ≠ pole := fun h => hΦ_no_pole ⟨realPt x, hx_cl, h⟩
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · -- `x < 0`: `p₁.chart (realPt x) ∈ bank p₁.chart .left = (p₁.arc x₁).openTrace ⊆ x₁.trace ∩ pt '' ball 0 δ = x₂.trace ∩ pt '' ball 0 δ`.
      have hbank1 : p₁.chart (realPt x) ∈ bank p₁.chart p₁.side.opp :=
        ⟨realPt x, ⟨x, by rw [hp₁s]; show 0 < (-1 : ℝ) * x; linarith, rfl⟩, rfl⟩
      rw [hp₁.2.2.2.2.2.2.2.1] at hbank1
      have hin_x1 : p₁.chart (realPt x) ∈ x₁.trace := by
        obtain ⟨t, ht, hte⟩ := hbank1
        have := N15_1.trace_part x₁ hp₁.1 hp₁.2.1.le hp₁.2.2.1
        have hmem : p₁.chart (realPt x) ∈ (p₁.arc x₁).trace := ⟨t, Ioo_subset_Icc_self ht, hte⟩
        rw [Pocket.arc, this] at hmem
        obtain ⟨s, hs, hse⟩ := hmem
        exact ⟨s, ⟨hp₁.1.trans hs.1, hs.2.trans hp₁.2.2.1⟩, hse⟩
      have hin_x2 : p₁.chart (realPt x) ∈ x₂.trace := (htrace_eq_ball _ (hp1_in_ball _ hx_cl)).1 hin_x1
      have hne0 : p₁.chart (realPt x) ≠ pt 0 := by
        intro h0
        have := hp₁.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half x) N6_6.pt_zero_mem_closure_half
          (h0.trans hp₁_ent.symm)
        exact hneg.ne (Complex.ofReal_injective (OnePoint.coe_injective this))
      -- Direct deduction of `∃ y < 0, Φ (realPt x) = realPt y` from `p₂.chart (Φ (realPt x)) ∈ x₂.trace`!
      cases hΦx : Φ (realPt x) using OnePoint.rec with
      | infty => exact (hne_pole hΦx).elim
      | coe ζ =>
        have hζ_im : 0 ≤ ζ.im := N1_1.mem_closure_half (by show (ζ : Sph) ∈ closure half; rw [← hΦx]; exact hcl)
        have hζ_notH : ¬ 0 < ζ.im := fun hpos_im => by
          have hdom2 : p₂.chart (ζ : Sph) ∈ onSphere p₂.dom := N9_8.image_half hp₂ ▸ mem_image_of_mem _ ⟨ζ, hpos_im, rfl⟩
          have hpe' : p₂.chart (ζ : Sph) = p₁.chart (realPt x) := by rw [← hΦx]; exact hpe
          rw [hpe'] at hdom2
          exact (N6_6Region.dom_in hp₂ hdom2).2 hin_x2
        have hζ_im0 : ζ.im = 0 := le_antisymm (not_lt.1 hζ_notH) hζ_im
        have hζ_eq : (ζ : Sph) = realPt ζ.re := congrArg pt (Complex.ext rfl (by simp [hζ_im0]))
        have hζ_ne0 : ζ.re ≠ 0 := by
          intro h0; rw [h0] at hζ_eq
          have hfx0 : Φ (realPt x) = pt 0 := hΦx.trans hζ_eq
          have h0_cl : pt 0 ∈ closure (onSphere N.outer.inside) :=
            hcl_outer ▸ ⟨0, ⟨by simp, by simp [hS.le]⟩, rfl⟩
          have := hΦ_inj hx_cl h0_cl (hfx0.trans hΦ_zero.symm)
          exact hneg.ne (Complex.ofReal_injective (OnePoint.coe_injective this))
        have hζ_notpos : ¬ 0 < ζ.re := fun hpos_re => by
          have hmem_b2 : p₂.chart (realPt ζ.re) ∈ p₂.base :=
            ⟨realPt ζ.re, ⟨ζ.re, by rw [hp₂s]; show 0 < (1 : ℝ) * ζ.re; linarith, rfl⟩, rfl⟩
          have hpe' : p₂.chart (realPt ζ.re) = p₁.chart (realPt x) := by
            rw [← hζ_eq, ← hΦx]; exact hpe
          rw [hpe'] at hmem_b2
          exact Set.disjoint_left.1 hp₂.2.2.2.2.2.2.1 hmem_b2 hin_x2
        exact ⟨ζ.re, hζ_eq, fun _ => lt_of_le_of_ne (not_lt.1 hζ_notpos) hζ_ne0, fun h => (hneg.not_gt h).elim⟩
    · exact ⟨0, hΦ_zero, fun h => (lt_irrefl 0 h).elim, fun h => (lt_irrefl 0 h).elim⟩
    · -- `x > 0`: `p₁.chart (realPt x) ∈ p₁.base ∩ pt '' ball 0 δ ⊆ p₂.base`, so `Φ (realPt x) ∈ .right.physicalRay`!
      have hmem_b1 : p₁.chart (realPt x) ∈ p₁.base :=
        ⟨realPt x, ⟨x, by rw [hp₁s]; show 0 < (1 : ℝ) * x; linarith, rfl⟩, rfl⟩
      obtain ⟨y1, hy1_ray, hy1_eq⟩ := hp₁.2.2.2.2.2.1 hmem_b1
      rw [hp₁s] at hy1_ray
      have hy1_pos : 0 < y1 := by have : (0 : ℝ) < (1 : ℝ) * y1 := hy1_ray; linarith
      have hy1_lt_q2 : y1 < q₂ := by
        obtain ⟨w0, hw0, hwe⟩ := hy1_eq ▸ hp1_in_ball (realPt x) hx_cl
        have hwe' : w0 = (y1 : ℂ) := OnePoint.coe_injective hwe
        rw [hwe', Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hy1_pos] at hw0
        dsimp [δ] at hw0
        linarith [min_le_right (min δ1 δ2) (min (min q₁ q₂) δ3), min_le_left (min q₁ q₂) δ3, min_le_right q₁ q₂]
      have hmem_b2 : realPt y1 ∈ p₂.base := by
        have hhb := N5_3.height_base hx₂ hp₂ hp₂s
        have h1 : N3_2.heightOf (realPt y1) ∈ Ioo (N3_2.heightOf (x₂.run p₂.first))
            (N3_2.heightOf (x₂.run p₂.last)) := by
          rw [hp₂f, show x₂.run 0 = x₂.start from rfl, hx₂.2.1, hp₂.2.2.2.2.1.1.2.2.symm.trans hq₂e]
          exact ⟨heightOf_realPt_lt_of_pos hy1_pos, heightOf_realPt_lt hy1_pos.le hy1_lt_q2⟩
        rw [← hhb] at h1
        obtain ⟨z', hz', hze⟩ := h1
        obtain ⟨y', hy', rfl⟩ := hp₂s ▸ hp₂.2.2.2.2.2.1 hz'
        have hy'_pos : 0 < y' := by have : (0 : ℝ) < (1 : ℝ) * y' := hy'; linarith
        rwa [heightOf_realPt_inj hy'_pos.le hy1_pos.le hze] at hz'
      obtain ⟨_, ⟨y, hy_ray, rfl⟩, hye⟩ := hmem_b2
      rw [hp₂s] at hy_ray
      have hy_pos : 0 < y := by have : (0 : ℝ) < (1 : ℝ) * y := hy_ray; linarith
      have hΦ_eq : Φ (realPt x) = realPt y :=
        hp₂.2.2.2.2.1.2 hcl (N9_8.realPt_mem_closure_half y) (hpe.trans (hy1_eq.symm.trans hye.symm))
      exact ⟨y, hΦ_eq, fun h => (hpos.not_gt h).elim, fun _ => hy_pos⟩
  -- Holomorphicity and `Lift` of `localCoord Φ` on `points N.outer.inside = halfDisk S`.
  have hpts_eq : points N.outer.inside = halfDisk S := by
    show points (hCap (3 * r)) = _; rw [h3r, N6_3Arg.points_hCap]
  have hΦ_diff : DifferentiableOn ℂ (localCoord Φ) (halfDisk S) := by
    intro z hz
    have hzH : z ∈ QuantumZipper.H := hz.1
    have hΦzH : localCoord Φ z ∈ QuantumZipper.H := by
      have hm := hΦ_half (by show pt z ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨z, hz, rfl⟩)
      obtain ⟨w0, hw0, hwe⟩ := hm
      show (value (Φ (pt z))).im > 0; rw [← hwe]; exact hw0
    have hd1 : DifferentiableAt ℂ (localCoord p₁.chart) z :=
      hp₁.2.2.2.2.1.1.1.1.2.2.2.2 z (mem_image_of_mem pt hzH) (by
        have hdom1 := N9_8.image_half hp₁ ▸ mem_image_of_mem _ (mem_image_of_mem pt hzH)
        exact fun hp => N17_2Comp.pole_not_mem_half (hp ▸ (N6_6Region.dom_in hp₁ hdom1).1))
    have hd2 : DifferentiableAt ℂ (localCoord p₂.chart) (localCoord Φ z) :=
      hp₂.2.2.2.2.1.1.1.1.2.2.2.2 (localCoord Φ z) (mem_image_of_mem pt hΦzH) (by
        have hdom2 := N9_8.image_half hp₂ ▸ mem_image_of_mem _ (mem_image_of_mem pt hΦzH)
        exact fun hp => N17_2Comp.pole_not_mem_half (hp ▸ (N6_6Region.dom_in hp₂ hdom2).1))
    have hd2_ne : deriv (localCoord p₂.chart) (localCoord Φ z) ≠ 0 :=
      (hp₂.2.2.2.2.2.2.2.2.2.1.2 (localCoord Φ z) hΦzH).1
    have hcomp_eq : ∀ w ∈ halfDisk S, localCoord p₂.chart (localCoord Φ w) = localCoord p₁.chart w := by
      intro w hw
      have hw_cl : pt w ∈ closure (onSphere N.outer.inside) :=
        subset_closure (by show pt w ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨w, hw, rfl⟩)
      have hm := hΦ_half (by show pt w ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨w, hw, rfl⟩)
      obtain ⟨ζ, hζ, hζe⟩ := hm
      have h1 := (hΦ_inv (pt w) hw_cl).1
      show value (p₂.chart (pt (value (Φ (pt w))))) = value (p₁.chart (pt w))
      rw [← hζe]; simp only [value_pt]; rw [hζe]
      exact congrArg value ((hΦ_inv (pt w) hw_cl).1)
    have hΦ_cont_at : ContinuousAt (localCoord Φ) z := by
      have hc := hΦ_cont (pt z) (subset_closure (by
        show pt z ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨z, hz, rfl⟩))
      have hopen : IsOpen (halfDisk S) := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
      have hc2 : ContinuousAt (Φ ∘ pt) z :=
        (hc.mono (by
          rintro _ ⟨w, hw, rfl⟩
          exact subset_closure (by show pt w ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨w, hw, rfl⟩))).continuousAt
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen |>.mem_nhds ⟨z, hz, rfl⟩)
          |>.comp OnePoint.continuous_coe.continuousAt
      have hval : ContinuousAt value (Φ (pt z)) := by
        obtain ⟨ζ, _, hζe⟩ := hΦ_half (by show pt z ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨z, hz, rfl⟩)
        rw [← hζe]; exact N4_5.continuousAt_value (OnePoint.coe_ne_infty ζ)
      exact hval.comp (f := Φ ∘ pt) hc2
    -- Apply inverse function theorem (`HasStrictDerivAt.localInverse`) to `localCoord p₂.chart`!
    have hsd2 : HasStrictDerivAt (localCoord p₂.chart) (deriv (localCoord p₂.chart) (localCoord Φ z)) (localCoord Φ z) := by
      have hd_on : DifferentiableOn ℂ (localCoord p₂.chart) QuantumZipper.H := fun w hw =>
        (hp₂.2.2.2.2.1.1.1.1.2.2.2.2 w (mem_image_of_mem pt hw) (by
          have hdom2 := N9_8.image_half hp₂ ▸ mem_image_of_mem _ (mem_image_of_mem pt hw)
          exact fun hp => N17_2Comp.pole_not_mem_half (hp ▸ (N6_6Region.dom_in hp₂ hdom2).1))).differentiableWithinAt
      exact (hd_on.analyticAt (QuantumZipper.isOpen_H.mem_nhds hΦzH)).hasStrictDerivAt
    let g2 := hsd2.localInverse (localCoord p₂.chart) _ _ hd2_ne
    have hloc_eq : localCoord Φ =ᶠ[𝓝 z] g2 ∘ localCoord p₁.chart := by
      have h1 := hΦ_cont_at.eventually (hsd2.eventually_left_inverse hd2_ne)
      filter_upwards [h1, (QuantumZipper.isOpen_H.inter Metric.isOpen_ball).mem_nhds hz] with w hw1 hw2
      show localCoord Φ w = g2 (localCoord p₁.chart w)
      rw [← hcomp_eq w hw2]
      exact hw1.symm
    have hdiff_at : DifferentiableAt ℂ (localCoord Φ) z := by
      have hg2_diff : DifferentiableAt ℂ g2 (localCoord p₁.chart z) := by
        rw [← hcomp_eq z hz]; exact (hsd2.to_localInverse hd2_ne).hasDerivAt.differentiableAt
      exact (hg2_diff.comp z hd1).congr_of_eventuallyEq hloc_eq
    exact hdiff_at.differentiableWithinAt
  have hΦ_lift : Lift (halfDisk S) (localCoord Φ) argΦ := by
    have hmaps_H : MapsTo (localCoord Φ) (halfDisk S) QuantumZipper.H := fun z hz => by
      obtain ⟨ζ, hζ, hζe⟩ := hΦ_half (by show pt z ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨z, hz, rfl⟩)
      show (value (Φ (pt z))).im > 0; rw [← hζe]; exact hζ
    refine ⟨(hp₁.2.2.2.2.2.2.2.2.2.1.1.mono fun _ h => h.1).sub
      (hp₂.2.2.2.2.2.2.2.2.2.1.1.comp hΦ_diff.continuousOn hmaps_H), fun z hz => ?_⟩
    have hcomp_eq : localCoord p₂.chart ∘ localCoord Φ =ᶠ[𝓝 z] localCoord p₁.chart := by
      filter_upwards [(QuantumZipper.isOpen_H.inter Metric.isOpen_ball).mem_nhds hz] with w hw
      have hw_cl : pt w ∈ closure (onSphere N.outer.inside) :=
        subset_closure (by show pt w ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨w, hw, rfl⟩)
      obtain ⟨ζ, _, hζe⟩ := hΦ_half (by show pt w ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨w, hw, rfl⟩)
      show value (p₂.chart (pt (value (Φ (pt w))))) = value (p₁.chart (pt w))
      rw [← hζe]; simp only [value_pt]; rw [hζe]
      exact congrArg value ((hΦ_inv (pt w) hw_cl).1)
    have hd1 : DifferentiableAt ℂ (localCoord p₁.chart) z :=
      hp₁.2.2.2.2.1.1.1.1.2.2.2.2 z (mem_image_of_mem pt hz.1) (by
        have hdom1 := N9_8.image_half hp₁ ▸ mem_image_of_mem _ (mem_image_of_mem pt hz.1)
        exact fun hp => N17_2Comp.pole_not_mem_half (hp ▸ (N6_6Region.dom_in hp₁ hdom1).1))
    have hd2 : DifferentiableAt ℂ (localCoord p₂.chart) (localCoord Φ z) :=
      hp₂.2.2.2.2.1.1.1.1.2.2.2.2 (localCoord Φ z) (mem_image_of_mem pt (hmaps_H hz)) (by
        have hdom2 := N9_8.image_half hp₂ ▸ mem_image_of_mem _ (mem_image_of_mem pt (hmaps_H hz))
        exact fun hp => N17_2Comp.pole_not_mem_half (hp ▸ (N6_6Region.dom_in hp₂ hdom2).1))
    have hdΦ : DifferentiableAt ℂ (localCoord Φ) z :=
      hΦ_diff.differentiableAt ((QuantumZipper.isOpen_H.inter Metric.isOpen_ball).mem_nhds hz)
    have hchain : deriv (localCoord p₂.chart) (localCoord Φ z) * deriv (localCoord Φ) z =
        deriv (localCoord p₁.chart) z := by
      rw [← hcomp_eq.deriv_eq]
      exact ((hd2.hasDerivAt.comp z hdΦ.hasDerivAt).deriv).symm
    have ha1 := hp₁.2.2.2.2.2.2.2.2.2.1.2 z hz.1
    have ha2 := hp₂.2.2.2.2.2.2.2.2.2.1.2 (localCoord Φ z) (hmaps_H hz)
    have hquot := N5_3LiftDivide.argOf_quotient ha1 ha2
    have hdiv : deriv (localCoord p₁.chart) z / deriv (localCoord p₂.chart) (localCoord Φ z) =
        deriv (localCoord Φ) z := by
      rw [← hchain, mul_div_cancel_left₀ _ ha2.1]
    rwa [hdiv] at hquot
  -- Schwarz reflection of `localCoord Φ` across `Ioo (-S) S` gives positive real derivative and `StrictMonoOn`!
  have hRefl : ∃ (U : Set ℂ), IsOpen U ∧ DifferentiableOn ℂ (QuantumZipper.CA.schwarzReflect (localCoord Φ)) U ∧
      (∀ z : ℂ, (z ∈ halfDisk S ∨ (z.im = 0 ∧ z.re ∈ Ioo (-S) S)) → z ∈ U) ∧
      EqOn (QuantumZipper.CA.schwarzReflect (localCoord Φ)) (localCoord Φ) (halfDisk S) ∧
      (∀ x ∈ Ioo (-S) S, ∃ d : ℝ, 0 < d ∧ deriv (QuantumZipper.CA.schwarzReflect (localCoord Φ)) (x : ℂ) = (d : ℂ)) := by
    let R (x : ℝ) := min (x - (-S)) (S - x) / 2
    let U := halfDisk S ∪ ⋃ x : Ioo (-S) S, Metric.ball (x.1 : ℂ) (R x.1)
    have hRpos : ∀ x ∈ Ioo (-S) S, 0 < R x := fun x hx =>
      div_pos (lt_min (by linarith [hx.1]) (by linarith [hx.2])) (by norm_num)
    have hball_sub : ∀ x ∈ Ioo (-S) S, Metric.ball (x : ℂ) (R x) ∩ QuantumZipper.H ⊆ halfDisk S := by
      intro x hx z ⟨hzb, hzH⟩
      refine ⟨hzH, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖z‖ ≤ |x| + ‖z - (x : ℂ)‖ := by
        calc ‖z‖ = ‖(x : ℂ) + (z - (x : ℂ))‖ := by ring_nf
          _ ≤ ‖(x : ℂ)‖ + ‖z - (x : ℂ)‖ := norm_add_le _ _
          _ = |x| + ‖z - (x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      have h2 := Metric.mem_ball.1 hzb
      rw [dist_eq_norm] at h2
      have h3 : |x| + R x ≤ S := by
        have hx_abs : |x| ≤ S := abs_le.2 ⟨hx.1.le, hx.2.le⟩
        have hR_le : R x ≤ (S - |x|) / 2 := by
          dsimp [R]
          rcases le_total 0 x with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [min_le_right (x - (-S)) (S - x)]
          · rw [abs_of_nonpos h0]; linarith [min_le_left (x - (-S)) (S - x)]
        linarith
      linarith
    have hball_cl : ∀ x ∈ Ioo (-S) S, Metric.ball (x : ℂ) (R x) ∩ QuantumZipper.Hbar ⊆ N6_3Nest.cdisk S := by
      intro x hx z ⟨hzb, hzHb⟩
      refine ⟨hzHb, ?_⟩
      have h1 : ‖z‖ ≤ |x| + ‖z - (x : ℂ)‖ := by
        calc ‖z‖ = ‖(x : ℂ) + (z - (x : ℂ))‖ := by ring_nf
          _ ≤ ‖(x : ℂ)‖ + ‖z - (x : ℂ)‖ := norm_add_le _ _
          _ = |x| + ‖z - (x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      have h2 := Metric.mem_ball.1 hzb; rw [dist_eq_norm] at h2
      have h3 : |x| + R x ≤ S := by
        have hxa : |x| < S := abs_lt.2 hx
        have hR_le : R x ≤ (S - |x|) / 2 := by
          dsimp [R]
          rcases le_total 0 x with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [min_le_right (x - (-S)) (S - x)]
          · rw [abs_of_nonpos h0]; linarith [min_le_left (x - (-S)) (S - x)]
        linarith
      linarith
    have hΦ_cont_K : ContinuousOn (localCoord Φ) (N6_3Nest.cdisk S) := by
      intro z hz
      have hptz : pt z ∈ closure (onSphere N.outer.inside) := hcl_outer ▸ ⟨z, hz, rfl⟩
      have hne_p : Φ (pt z) ≠ pole := fun h => hΦ_no_pole ⟨pt z, hptz, h⟩
      cases hval : Φ (pt z) using OnePoint.rec with
      | infty => exact (hne_p hval).elim
      | coe w =>
        have hc2 := hΦ_cont (pt z) hptz
        have hc3 : ContinuousWithinAt (Φ ∘ pt) (N6_3Nest.cdisk S) z :=
          hc2.comp OnePoint.continuous_coe.continuousWithinAt fun u hu => hcl_outer ▸ ⟨u, hu, rfl⟩
        have hcv : ContinuousAt value (Φ (pt z)) := by
          rw [hval]; exact N4_5.continuousAt_value (OnePoint.coe_ne_infty w)
        show Tendsto (value ∘ Φ ∘ pt) (𝓝[N6_3Nest.cdisk S] z) (𝓝 (value (Φ (pt z))))
        exact hcv.tendsto.comp hc3.tendsto
    have hRBC : ∀ x ∈ Ioo (-S) S, InteractingSLE.R16.IsRealBoundaryConformal (localCoord Φ) x (R x) := by
      intro x hx
      refine ⟨hΦ_diff.mono (fun z hz => hball_sub x hx ⟨hz.2, hz.1⟩),
        hΦ_cont_K.mono (fun z hz => hball_cl x hx ⟨hz.2, hz.1⟩), ?_, ?_, ?_⟩
      · intro z hzb him
        have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
        have hmemK : z ∈ N6_3Nest.cdisk S := hball_cl x hx ⟨hzb, by simp [QuantumZipper.Hbar, him]⟩
        have hIcc : z.re ∈ Icc (-S) S := abs_le.1 (by
          have := hmemK.2; rw [hzr, Complex.norm_real, Real.norm_eq_abs] at this; exact this)
        obtain ⟨y, hy, -⟩ := hΦ_real z.re hIcc
        have hre : Φ (pt (z.re : ℂ)) = realPt y := hy
        show (value (Φ (pt z))).im = 0; rw [hzr, hre]; simp [value, realPt]
      · intro z hz
        obtain ⟨ζ, hζ, hζe⟩ := hΦ_half (by
          show pt z ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]
          exact ⟨z, hball_sub x hx ⟨hz.2, hz.1⟩, rfl⟩)
        show 0 < (value (Φ (pt z))).im; rw [← hζe]; exact hζ
      · intro z hz w hw hzw
        have hptz : pt z ∈ closure (onSphere N.outer.inside) :=
          hcl_outer ▸ ⟨z, hball_cl x hx ⟨hz.2, by simpa [QuantumZipper.Hbar] using (show 0 ≤ z.im from le_of_lt hz.1)⟩, rfl⟩
        have hptw : pt w ∈ closure (onSphere N.outer.inside) :=
          hcl_outer ▸ ⟨w, hball_cl x hx ⟨hw.2, by simpa [QuantumZipper.Hbar] using (show 0 ≤ w.im from le_of_lt hw.1)⟩, rfl⟩
        obtain ⟨ζ1, _, hζ1⟩ := hΦ_half (by
          show pt z ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]
          exact ⟨z, hball_sub x hx ⟨hz.2, hz.1⟩, rfl⟩)
        obtain ⟨ζ2, _, hζ2⟩ := hΦ_half (by
          show pt w ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]
          exact ⟨w, hball_sub x hx ⟨hw.2, hw.1⟩, rfl⟩)
        have h1 : ζ1 = ζ2 := by
          change value (Φ (pt z)) = value (Φ (pt w)) at hzw
          rw [← hζ1, ← hζ2] at hzw; exact hzw
        exact OnePoint.coe_injective (hΦ_inj hptz hptw (hζ1.symm.trans ((congrArg pt h1).trans hζ2)))
    refine ⟨U, (QuantumZipper.isOpen_H.inter Metric.isOpen_ball).union (isOpen_iUnion fun _ => Metric.isOpen_ball), ?_, ?_,
      fun z hz => if_pos (show 0 ≤ z.im from hz.1.le), fun x hx => ?_⟩
    · intro z hz
      rcases hz with hz | hz
      · have he : QuantumZipper.CA.schwarzReflect (localCoord Φ) =ᶠ[𝓝 z] localCoord Φ := by
          filter_upwards [(QuantumZipper.isOpen_H.inter Metric.isOpen_ball).mem_nhds hz] with w hw
          exact if_pos (show 0 ≤ w.im from hw.1.le)
        exact ((hΦ_diff.differentiableAt ((QuantumZipper.isOpen_H.inter Metric.isOpen_ball).mem_nhds hz)).congr_of_eventuallyEq he).differentiableWithinAt
      · obtain ⟨x, hx⟩ := mem_iUnion.1 hz
        exact ((hRBC x.1 x.2).differentiableOn_schwarzReflect.differentiableAt
          (Metric.isOpen_ball.mem_nhds hx)).differentiableWithinAt
    · rintro z (hz | ⟨hzim, hzre⟩)
      · exact Or.inl hz
      · right; refine mem_iUnion.2 ⟨⟨z.re, hzre⟩, ?_⟩
        have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
        exact Metric.mem_ball.2 (by rw [dist_eq_norm, ← hzr, sub_self, norm_zero]; exact hRpos z.re hzre)
    · have h := (hRBC x hx).deriv_schwarzReflect_pos (Metric.mem_ball_self (hRpos x hx))
      exact ⟨(deriv (QuantumZipper.CA.schwarzReflect (localCoord Φ)) (x : ℂ)).re, h.2,
        Complex.ext rfl (by simpa using h.1)⟩
  obtain ⟨U_ref, hUo_ref, hgd_ref, hsub_ref, heq_ref, hder_ref⟩ := hRefl
  obtain ⟨n_turn, hn_turn⟩ := tendsto_lift_const_turn_on_Ioo hS hΦ_lift hUo_ref hgd_ref hsub_ref heq_ref hder_ref
  -- Assemble `L₂ : Launch := ⟨v₂, Φ, argΦ⟩` and prove `L₂.valid N` and `(turnLaunch v₁ n_turn).matchesOn N k L₂`!
  let L₂ : Launch := ⟨v₂, Φ, argΦ⟩
  have hL₂_wall_mono : StrictMonoOn L₂.wall N.outer.flat := by
    have hflat_eq : N.outer.flat = Icc (-S) S := by
      show Icc (-(3 * r)) (3 * r) = Icc (-S) S; rw [h3r]
    rw [hflat_eq]
    have hmono_open : StrictMonoOn L₂.wall (Ioo (-S) S) := by
      have hcont : ContinuousOn L₂.wall (Ioo (-S) S) := fun x hx => by
        obtain ⟨d, -, -⟩ := hder_ref x hx
        have hd := (hgd_ref.differentiableAt (hUo_ref.mem_nhds (hsub_ref (x : ℂ)
          (Or.inr ⟨by simp, by simpa using hx⟩)))).hasDerivAt.real_of_complex
        refine (hd.continuousAt.continuousWithinAt).congr (fun y _ => ?_) ?_
        · show L₂.wall y = (QuantumZipper.CA.schwarzReflect (localCoord Φ) (y : ℂ)).re
          rw [QuantumZipper.CA.schwarzReflect, if_pos (by simp : (0 : ℝ) ≤ (y : ℂ).im)]; rfl
        · show L₂.wall x = (QuantumZipper.CA.schwarzReflect (localCoord Φ) (x : ℂ)).re
          rw [QuantumZipper.CA.schwarzReflect, if_pos (by simp : (0 : ℝ) ≤ (x : ℂ).im)]; rfl
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-S) S) hcont fun x hx => ?_
      have hx' := interior_subset hx
      obtain ⟨d, hd, hdx⟩ := hder_ref x hx'
      have hderiv := (hgd_ref.differentiableAt (hUo_ref.mem_nhds (hsub_ref (x : ℂ)
        (Or.inr ⟨by simp, by simpa using hx'⟩)))).hasDerivAt.real_of_complex
      have heq_nb : (fun y : ℝ => (QuantumZipper.CA.schwarzReflect (localCoord Φ) (y : ℂ)).re) =ᶠ[𝓝 x] L₂.wall :=
        Filter.Eventually.of_forall fun y => by
          show (QuantumZipper.CA.schwarzReflect (localCoord Φ) (y : ℂ)).re = L₂.wall y
          rw [QuantumZipper.CA.schwarzReflect, if_pos (by simp : (0 : ℝ) ≤ (y : ℂ).im)]; rfl
      rw [(hderiv.congr_of_eventuallyEq heq_nb.symm).deriv, hdx, Complex.ofReal_re]
      exact hd
    -- Extend `StrictMonoOn` from `Ioo (-S) S` to `Icc (-S) S` using continuity and injectivity of `Φ`!
    have hcont_Icc : ContinuousOn L₂.wall (Icc (-S) S) := by
      intro x hx
      have hptx : realPt x ∈ closure (onSphere N.outer.inside) :=
        hcl_outer ▸ ⟨(x : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx⟩, rfl⟩
      obtain ⟨y, hy, -⟩ := hΦ_real x hx
      have hval : ContinuousAt (fun z : Sph => (value z).re) (Φ (realPt x)) := by
        rw [hy]; exact Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty (y : ℂ)))
      have hc := hΦ_cont (realPt x) hptx
      have hc3 : ContinuousWithinAt (fun t : ℝ => Φ (realPt t)) (Icc (-S) S) x :=
        hc.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
          (fun t ht => hcl_outer ▸ ⟨(t : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 ht⟩, rfl⟩)
      show Tendsto (fun t : ℝ => (value (Φ (realPt t))).re) (𝓝[Icc (-S) S] x) (𝓝 ((value (Φ (realPt x))).re))
      exact hval.tendsto.comp hc3.tendsto
    have hinj_Icc : InjOn L₂.wall (Icc (-S) S) := fun a ha b hb hab => by
      obtain ⟨ya, hya, -⟩ := hΦ_real a ha
      obtain ⟨yb, hyb, -⟩ := hΦ_real b hb
      have hya_eq : L₂.wall a = ya := by show (value (Φ (realPt a))).re = ya; rw [hya]; simp [value, realPt]
      have hyb_eq : L₂.wall b = yb := by show (value (Φ (realPt b))).re = yb; rw [hyb]; simp [value, realPt]
      have heq_y : ya = yb := hya_eq.symm.trans (hab.trans hyb_eq)
      have ha_cl : realPt a ∈ closure (onSphere N.outer.inside) :=
        hcl_outer ▸ ⟨(a : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 ha⟩, rfl⟩
      have hb_cl : realPt b ∈ closure (onSphere N.outer.inside) :=
        hcl_outer ▸ ⟨(b : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hb⟩, rfl⟩
      have := hΦ_inj ha_cl hb_cl (hya.trans ((congrArg realPt heq_y).trans hyb.symm))
      exact Complex.ofReal_injective (OnePoint.coe_injective this)
    intro a ha b hb hab
    have hle : L₂.wall a ≤ L₂.wall b := by
      have hu : Tendsto (fun n : ℕ => a + (b - a) / ((n : ℝ) + 3)) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds (x := a)).add
          ((tendsto_const_nhds (x := b - a)).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hv : Tendsto (fun n : ℕ => b - (b - a) / ((n : ℝ) + 3)) atTop (𝓝 b) := by
        simpa using (tendsto_const_nhds (x := b)).sub
          ((tendsto_const_nhds (x := b - a)).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hu_mem : ∀ n : ℕ, a + (b - a) / ((n : ℝ) + 3) ∈ Ioo (-S) S := fun n =>
        ⟨by have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.2 hab) (by positivity); linarith [ha.1],
         by have : (b - a) / ((n : ℝ) + 3) < b - a := div_lt_self (sub_pos.2 hab) (by linarith [Nat.cast_nonneg (α := ℝ) n]); linarith [hb.2]⟩
      have hv_mem : ∀ n : ℕ, b - (b - a) / ((n : ℝ) + 3) ∈ Ioo (-S) S := fun n =>
        ⟨by have : (b - a) / ((n : ℝ) + 3) < b - a := div_lt_self (sub_pos.2 hab) (by linarith [Nat.cast_nonneg (α := ℝ) n]); linarith [ha.1],
         by have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.2 hab) (by positivity); linarith [hb.2]⟩
      have huv : ∀ n : ℕ, a + (b - a) / ((n : ℝ) + 3) < b - (b - a) / ((n : ℝ) + 3) := fun n => by
        have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        have : 2 * ((b - a) / ((n : ℝ) + 3)) < b - a := by
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith [sub_pos.2 hab, Nat.cast_nonneg (α := ℝ) n]
        linarith
      have htu : Tendsto (fun n : ℕ => L₂.wall (a + (b - a) / ((n : ℝ) + 3))) atTop (𝓝 (L₂.wall a)) :=
        (hcont_Icc a ha).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hu_mem n)))
      have htv : Tendsto (fun n : ℕ => L₂.wall (b - (b - a) / ((n : ℝ) + 3))) atTop (𝓝 (L₂.wall b)) :=
        (hcont_Icc b hb).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hv_mem n)))
      exact le_of_tendsto_of_tendsto htu htv (Eventually.of_forall fun n =>
        (hmono_open (hu_mem n) (hv_mem n) (huv n)).le)
    exact lt_of_le_of_ne hle (fun h => hab.ne (hinj_Icc ha hb h))
  have hL₂_valid : L₂.valid N := by
    refine ⟨N5_2.ready_of_legal hv₂_leg, hΦ_zero, hΦ_cont, hΦ_inj, hΦ_half, hΦ_no_pole,
      hpts_eq ▸ hΦ_diff, hpts_eq ▸ hΦ_lift, hL₂_wall_mono, fun x hx => ?_⟩
    have hx' : x ∈ Icc (-S) S := by rwa [show N.outer.flat = Icc (-S) S by show Icc (-(3 * r)) (3 * r) = Icc (-S) S; rw [h3r]] at hx
    obtain ⟨y, hy, -⟩ := hΦ_real x hx'
    have hwy : L₂.wall x = y := by show (value (Φ (realPt x))).re = y; rw [hy]; simp [value, realPt]
    show Φ (realPt x) = realPt (L₂.wall x)
    rw [hwy, hy]
  -- Check `matchesOn` by directly replacing `v₁, v₂` with canonical unobstructed words having identical cumulatives!
  -- Wait: `v₁` and `v₂` could have passive marks inside `[-S, S]`, so replace `v₁, v₂` with `v₁' := N5_3.pocketWord p₁ w (a - 2)`?
  -- Even simpler: `chordal k v` depends ONLY on `v.cum` (`N14_1.chordal_eq_of_cum`)!
  -- Construct `v₁', v₂'` with NO marks in `[-S, S] \ {0}` (and `L₂.wall [-S, S] \ {0}`) and identical cumulatives to `v₁, v₂`!
  -- Wait: on `[-S, S] \ {0}`, `v₁.cum` is CONSTANT on `[-S, 0)` (value `a - 2`) and CONSTANT on `(0, S]` (value `w.cum .right 0`)!
  -- So `v₁'` = `⟨[(0, a - 2)], [(0, w.cum .right 0)] ++ (v₁.right.filter (fun m => m.1 > S))⟩` — NO, use `N5_3.pocketWord`!
  -- Wait: for `p₁.atReal x` with `x ∈ (0, S]`, `0 < p₁.atReal x < δ < δ3`, so `w` has NO nonzero right marks in `(0, p₁.atReal S]`!
  -- Therefore `N5_3.pocketWord p₁ w (a - 2)` has NO marks in `[-S, S] \ {0}`!
  -- AND for `y ∈ (0, L₂.wall S]`, `p₂.atReal y = p₁.atReal (Φ⁻¹ y) < δ < δ3`, so `N5_3.pocketWord p₂ w (a - 2)` has NO marks in `[L₂.wall (-S), L₂.wall S] \ {0}`!
  set v₁' := N5_3.pocketWord p₁ w (a - 2)
  set v₂' := N5_3.pocketWord p₂ w (a - 2)
  have hv₁'_lr := N5_3.pocketWord_legal_reads hp₁ (N5_3.pocket_atReal_strictMono hp₁) hw (by linarith : -2 < a - 2)
  have hv₂'_lr := N5_3.pocketWord_legal_reads hp₂ (N5_3.pocket_atReal_strictMono hp₂) hw (by linarith : -2 < a - 2)
  have hch_v1 : chordal k v₁' = chordal k v₁ :=
    N14_1.chordal_eq_of_cum hk.1 hv₁'_lr.1.1 hv₁_leg.1
      (N5_3.readsWord_cum_eq hv₁'_lr.2 hv₁_read)
  have hch_v2 : chordal k v₂' = chordal k v₂ :=
    N14_1.chordal_eq_of_cum hk.1 hv₂'_lr.1.1 hv₂_leg.1
      (N5_3.readsWord_cum_eq hv₂'_lr.2 hv₂_read)
  -- `v₁'` has no marks in `[-S, S] \ {0}`, `v₂'` has no marks in `[L₂.wall (-S), L₂.wall S] \ {0}`!
  have hunob1 : unobstructed N v₁' := by
    intro s x hx hxflat
    have hx' : x ∈ Icc (-S) S := by rwa [show N.outer.flat = Icc (-S) S by show Icc (-(3 * r)) (3 * r) = Icc (-S) S; rw [h3r]] at hxflat
    by_contra hx0
    -- Every nonzero mark of `N5_3.pocketWord p₁ w (a - 2)` lies on `p₁.side = .right` and maps under `p₁.atReal` to a nonzero mark of `w.right`!
    have hm := pocketWord_site_mem hp₁ hw hx hx0
    rw [hp₁s] at hm
    obtain ⟨rfl, m, hm_w, hm_eq⟩ := hm
    have hx_pos : 0 < x := lt_of_le_of_ne (N14_1.right_nonneg hv₁'_lr.1.1 hx.choose_spec) (Ne.symm hx0)
    have hballx := hp1_in_ball (realPt x) (hcl_outer ▸ ⟨(x : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx'⟩, rfl⟩)
    obtain ⟨w0, hw0, hwe⟩ := hballx
    have hm_ne0 : m.1 ≠ 0 := by
      intro h0
      have h1 : p₁.chart (realPt x) = pt 0 := by
        have hbase : p₁.chart (realPt x) ∈ p₁.base := ⟨realPt x, ⟨x, by rw [hp₁s]; show 0 < (1 : ℝ) * x; linarith, rfl⟩, rfl⟩
        obtain ⟨y, hy, hye⟩ := hp₁.2.2.2.2.2.1 hbase
        have hat : p₁.atReal x = y := by unfold Pocket.atReal; rw [← hye]; simp [realPt]
        rw [← hye, ← hat, hm_eq, h0]; rfl
      exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective
        (hp₁.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half x) N6_6.pt_zero_mem_closure_half (h1.trans hp₁_ent.symm))))
    have hlt_δ : |m.1| < δ := by
      have hbase : p₁.chart (realPt x) ∈ p₁.base := ⟨realPt x, ⟨x, by rw [hp₁s]; show 0 < (1 : ℝ) * x; linarith, rfl⟩, rfl⟩
      obtain ⟨y, -, hye⟩ := hp₁.2.2.2.2.2.1 hbase
      have hat : p₁.atReal x = y := by unfold Pocket.atReal; rw [← hye]; simp [realPt]
      have hw0_eq : w0 = (y : ℂ) := OnePoint.coe_injective (hwe.trans hye.symm)
      rw [hw0_eq, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hw0
      rwa [← hm_eq, hat]
    have hgt_δ3 := hδ3_mark m hm_w hm_ne0
    dsimp [δ] at hlt_δ
    linarith [min_le_right (min δ1 δ2) (min (min q₁ q₂) δ3), min_le_right (min q₁ q₂) δ3]
  have hunob2 : ∀ s, ∀ y ∈ v₂'.sites s, y ∈ Icc (L₂.wall N.outer.l) (L₂.wall N.outer.r) → y = 0 := by
    intro s y hy hyflat
    by_contra hy0
    have hm := pocketWord_site_mem hp₂ hw hy hy0
    rw [hp₂s] at hm
    obtain ⟨rfl, m, hm_w, hm_eq⟩ := hm
    -- Since `y ∈ Icc (L₂.wall (-S)) (L₂.wall S)` and `L₂.wall` is continuous and strictly increasing on `[-S, S]`,
    -- by IVT there is `x ∈ [-S, S]` with `L₂.wall x = y`, hence `p₂.chart (realPt y) = p₁.chart (realPt x) ∈ pt '' ball 0 δ`!
    have hflat_eq : N.outer.l = -S ∧ N.outer.r = S := by
      constructor <;> { show _ = _; dsimp [N, N6_3Nest.semiNest, N6_3Nest.semiCap]; linarith [h3r] }
    rw [hflat_eq.1, hflat_eq.2] at hyflat
    have hcont_Icc : ContinuousOn L₂.wall (Icc (-S) S) := by
      intro t ht
      have hpt : realPt t ∈ closure (onSphere N.outer.inside) :=
        hcl_outer ▸ ⟨(t : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 ht⟩, rfl⟩
      obtain ⟨y', hy', -⟩ := hΦ_real t ht
      have hval : ContinuousAt (fun z : Sph => (value z).re) (Φ (realPt t)) := by
        rw [hy']; exact Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty (y' : ℂ)))
      have hc3 : ContinuousWithinAt (fun u : ℝ => Φ (realPt u)) (Icc (-S) S) t :=
        (hΦ_cont (realPt t) hpt).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
          (fun u hu => hcl_outer ▸ ⟨(u : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hu⟩, rfl⟩)
      show Tendsto (fun u : ℝ => (value (Φ (realPt u))).re) (𝓝[Icc (-S) S] t) (𝓝 ((value (Φ (realPt t))).re))
      exact hval.tendsto.comp hc3.tendsto
    obtain ⟨x, hxI, hxw⟩ := intermediate_value_Icc (by linarith : -S ≤ S) hcont_Icc hyflat
    have hx_cl : realPt x ∈ closure (onSphere N.outer.inside) :=
      hcl_outer ▸ ⟨(x : ℂ), ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hxI⟩, rfl⟩
    obtain ⟨y', hy', -⟩ := hΦ_real x hxI
    have hy'_eq : y' = y := by
      have : L₂.wall x = y' := by show (value (Φ (realPt x))).re = y'; rw [hy']; simp [value, realPt]
      exact this.symm.trans hxw
    have hp2_eq : p₂.chart (realPt y) = p₁.chart (realPt x) := by
      rw [← hy'_eq, ← hy']; exact (hΦ_inv (realPt x) hx_cl).1
    have hball_y : p₂.chart (realPt y) ∈ pt '' Metric.ball (0 : ℂ) δ := hp2_eq ▸ hp1_in_ball _ hx_cl
    have hy_pos : 0 < y := lt_of_le_of_ne (N14_1.right_nonneg hv₂'_lr.1.1 hy.choose_spec) (Ne.symm hy0)
    have hbase2 : p₂.chart (realPt y) ∈ p₂.base := ⟨realPt y, ⟨y, by rw [hp₂s]; show 0 < (1 : ℝ) * y; linarith, rfl⟩, rfl⟩
    obtain ⟨y2, -, hy2e⟩ := hp₂.2.2.2.2.2.1 hbase2
    have hat2 : p₂.atReal y = y2 := by unfold Pocket.atReal; rw [← hy2e]; simp [realPt]
    have hm_ne0 : m.1 ≠ 0 := by
      intro h0
      have h1 : p₂.chart (realPt y) = pt 0 := by rw [← hy2e, ← hat2, hm_eq, h0]; rfl
      exact hy0 (Complex.ofReal_injective (OnePoint.coe_injective
        (hp₂.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half y) N6_6.pt_zero_mem_closure_half (h1.trans hp₂_ent.symm))))
    obtain ⟨w0, hw0, hwe⟩ := hball_y
    have hw0_eq : w0 = (y2 : ℂ) := OnePoint.coe_injective (hwe.trans hy2e.symm)
    rw [hw0_eq, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hw0
    have hlt_δ : |m.1| < δ := by rwa [← hm_eq, hat2]
    have hgt_δ3 := hδ3_mark m hm_w hm_ne0
    dsimp [δ] at hlt_δ
    linarith [min_le_right (min δ1 δ2) (min (min q₁ q₂) δ3), min_le_right (min q₁ q₂) δ3]
  have hcum_eq : ∀ s, v₁'.cum s 0 = v₂'.cum s 0 := fun s => by
    cases s with
    | left =>
      have h1 := hv₁'_lr.2.2.1 0 le_rfl; have h2 := hv₂'_lr.2.2.1 0 le_rfl
      rw [hp₁s] at h1; rw [hp₂s] at h2; exact h1.trans h2.symm
    | right =>
      -- Both `v₁'.cum .right 0` and `v₂'.cum .right 0` equal `w.cum .right 0`!
      have h1 : v₁'.cum .right 0 = w.cum .right 0 :=
        pocketWord_cum_zero_of_entry_zero hp₁ hp₁s hp₁_ent w (a - 2)
      have h2 : v₂'.cum .right 0 = w.cum .right 0 :=
        pocketWord_cum_zero_of_entry_zero hp₂ hp₂s hp₂_ent w (a - 2)
      exact h1.trans h2.symm
  let L₂' : Launch := ⟨v₂', Φ, argΦ⟩
  have hL₂'_valid : L₂'.valid N := ⟨N5_2.ready_of_legal hv₂'_lr.1, hL₂_valid.2⟩
  have hmatch : (N4_6TurnGraph.turnLaunch v₁' n_turn).matchesOn N k L₂' :=
    N4_6LaunchMatch.matches_turn_of_interval hN k hv₁'_lr.1.1 hunob1 hL₂'_valid hunob2 hcum_eq n_turn
      (fun x hx => by
        rw [hpts_eq]
        exact hn_turn x (by rwa [show N.outer.l = -S by show -(3 * r) = -S; linarith [h3r],
          show N.outer.r = S by show 3 * r = S; exact h3r] at hx))
  -- Apply `IGBlueprint.n4_1`!
  have h41_eq := (IGBlueprint.n4_1 k hk.1).1 N (N4_6TurnGraph.turnLaunch v₁' n_turn) L₂' hN
    (N4_6TurnGraph.turnLaunch_valid hN (N5_2.ready_of_legal hv₁'_lr.1) n_turn) hL₂'_valid hmatch
  have hEquiv_seg : Equivalent (((N4_6TurnGraph.turnLaunch v₁' n_turn).experiment N k).map Prod.fst)
      ((L₂'.experiment N k).map Prod.fst) :=
    ⟨h41_eq.1.1.map measurable_fst, h41_eq.1.2.map measurable_fst⟩
  -- Simplify both sides and push forward by `p₁.chart`!
  set K₁ := N.inner.edge.trace
  set K₂ := Φ '' K₁
  set K_cut := p₁.chart '' K₁
  have hK₁_comp : IsCompact K₁ := N4_1.isCompact_trace _
  have hK₁_sub : K₁ ⊆ closure (onSphere N.outer.inside) := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := N6_3Nest.mem_arc_trace hz
    rw [hcl_outer]
    exact ⟨N6_3Nest.arcF r s, ⟨N6_3Nest.arcF_im_nonneg hr.le hs,
      by rw [N6_3Nest.norm_arcF hr.le]; linarith [h3r]⟩, rfl⟩
  have hK₂_comp : IsCompact K₂ := hK₁_comp.image_of_continuousOn (hΦ_cont.mono hK₁_sub)
  have hK_cut_comp : IsCompact K_cut := hK₁_comp.image_of_continuousOn
    ((hp₁.2.2.2.2.1.1.1.2.mono (closure_mono (by
      show onSphere (hCap (3 * r)) ⊆ half
      rw [h3r, N6_3Nest.onSphere_hCap]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩))).mono hK₁_sub)
  have hK_cut_eq2 : K_cut = p₂.chart '' K₂ := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨Φ w, ⟨w, hw, rfl⟩, (hΦ_inv w (hK₁_sub hw)).1⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, (hΦ_inv w (hK₁_sub hw)).1.symm⟩
  have h0K₁ : pt 0 ∉ K₁ := by
    intro h; obtain ⟨s, -, hs⟩ := N6_3Nest.mem_arc_trace h
    have := congrArg norm (OnePoint.coe_injective hs)
    rw [N6_3Nest.norm_arcF hr.le, norm_zero] at this; exact hr.ne this
  have hpK₁ : pole ∉ K₁ := by
    intro h; obtain ⟨s, -, hs⟩ := N6_3Nest.mem_arc_trace h; exact OnePoint.coe_ne_infty _ hs.symm
  have h0K₂ : pt 0 ∉ K₂ := by
    rintro ⟨w, hw, hwe⟩
    have := hΦ_inj (hK₁_sub hw) (by rw [hcl_outer]; exact ⟨0, ⟨by simp, by simp [hS.le]⟩, rfl⟩)
      (hwe.trans hΦ_zero.symm)
    exact h0K₁ (this ▸ hw)
  have hpK₂ : pole ∉ K₂ := fun ⟨w, hw, hwe⟩ => hΦ_no_pole ⟨w, hK₁_sub hw, hwe⟩
  have hK₁_real : (K₁ ∩ realPt '' univ).Finite := by
    refine (Set.toFinite ({realPt (-r), realPt r} : Set Sph)).subset ?_
    rintro _ ⟨hK, ⟨x, -, rfl⟩⟩
    obtain ⟨s, hs, hse⟩ := N6_3Nest.mem_arc_trace hK
    have heq := OnePoint.coe_injective hse
    by_cases hs0 : s = 0
    · left; rw [hs0, N6_3Nest.arcF_zero] at heq; simp only [realPt, Complex.ofReal_neg]; exact congrArg pt heq
    · by_cases hs1 : s = 1
      · right; rw [hs1, N6_3Nest.arcF_one] at heq; exact congrArg pt heq
      · exfalso
        have hpos_im := N6_3Nest.arcF_im_pos hr ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
        rw [← heq, Complex.ofReal_im] at hpos_im; exact lt_irrefl 0 hpos_im
  have hK₂_real : (K₂ ∩ realPt '' univ).Finite := by
    refine (hK₁_real.image Φ).subset ?_
    rintro _ ⟨⟨w, hw, rfl⟩, ⟨x, -, hx⟩⟩
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    obtain ⟨s, hs, rfl⟩ := N6_3Nest.mem_arc_trace hw
    by_cases hs0 : s = 0
    · rw [hs0, N6_3Nest.arcF_zero]; exact ⟨-r, mem_univ _, by simp [realPt]⟩
    · by_cases hs1 : s = 1
      · rw [hs1, N6_3Nest.arcF_one]; exact ⟨r, mem_univ _, rfl⟩
      · exfalso
        have hmem_half : pt (N6_3Nest.arcF r s) ∈ onSphere N.outer.inside := by
          show pt (N6_3Nest.arcF r s) ∈ onSphere (hCap (3 * r))
          rw [h3r, N6_3Nest.onSphere_hCap]
          exact ⟨N6_3Nest.arcF r s,
            ⟨N6_3Nest.arcF_im_pos hr ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩,
             by rw [Metric.mem_ball, dist_zero_right, N6_3Nest.norm_arcF hr.le]; linarith [h3r]⟩, rfl⟩
        obtain ⟨ζ, hζ, hζe⟩ := hΦ_half hmem_half
        rw [← hx] at hζe
        have := congrArg Complex.im (OnePoint.coe_injective hζe)
        simp only [Complex.ofReal_im] at this; exact hζ.ne' this
  -- Every half-chord from `pt 0` to `pole` hits `K₁` and `K₂`!
  have hhit1 : ∀ᵐ c ∂chordal k v₁, ¬ Disjoint c.trace K₁ := by
    filter_upwards [N5_3.ae_legal_chord hk' hv₁_leg] with c ⟨_, hch⟩
    have hcont : Continuous c.run := N17_2Window.continuous_run c
    let f_norm : Sph → ℝ := fun z => OnePoint.elim z (r + 1) (fun w : ℂ => min ‖w‖ (r + 1))
    have hf_cont : Continuous f_norm := by
      rw [continuous_iff_continuousAt]
      intro z
      cases z using OnePoint.rec with
      | infty =>
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hnb : (pt '' Metric.closedBall (0 : ℂ) (r + 1))ᶜ ∈ 𝓝 (pole : Sph) :=
          ((isCompact_closedBall (0 : ℂ) (r + 1)).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
            (fun ⟨w, _, h⟩ => OnePoint.coe_ne_infty w h)
        filter_upwards [hnb] with y hy
        cases y using OnePoint.rec with
        | infty => simp [f_norm, hε]
        | coe w =>
          have hgt : r + 1 < ‖w‖ := by
            by_contra hle; push_neg at hle
            exact hy ⟨w, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩
          simp [f_norm, min_eq_right hgt.le, hε]
      | coe w =>
        have h1 : ContinuousAt (fun ζ : ℂ => min ‖ζ‖ (r + 1)) w :=
          (continuous_norm.min continuous_const).continuousAt
        exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).continuousAt_iff.1 h1
    have hf0 : f_norm (c.run 0) = 0 := by rw [show c.run 0 = c.start from rfl, hch.1]; simp [f_norm, show 0 ≤ r + 1 by linarith]
    have hf1 : f_norm (c.run 1) = r + 1 := by rw [show c.run 1 = c.finish from rfl, hch.2.1]; simp [f_norm, pole]
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one (hf_cont.comp hcont).continuousOn
      ⟨by change f_norm (c.run 0) ≤ r; rw [hf0]; exact hr.le,
       by change r ≤ f_norm (c.run 1); rw [hf1]; linarith⟩
    refine Set.not_disjoint_iff.2 ⟨c.run t, ⟨t, ht, rfl⟩, ?_⟩
    cases hc_t : c.run t using OnePoint.rec with
    | infty =>
      change OnePoint.elim (c.run t) (r + 1) (fun w => min ‖w‖ (r + 1)) = r at hft
      rw [hc_t] at hft; dsimp [OnePoint.elim] at hft; linarith
    | coe w =>
      change OnePoint.elim (c.run t) (r + 1) (fun w => min ‖w‖ (r + 1)) = r at hft
      rw [hc_t] at hft; dsimp [OnePoint.elim] at hft
      have hnw : ‖w‖ = r := by
        by_cases h : ‖w‖ ≤ r + 1
        · rwa [min_eq_left h] at hft
        · rw [min_eq_right (le_of_not_ge h)] at hft; linarith
      have him : 0 ≤ w.im := N1_1.mem_closure_half (by show (w : Sph) ∈ closure half; rw [← hc_t]; exact hch.2.2 ⟨t, ht, rfl⟩)
      obtain ⟨s, hs, hse⟩ := N6_3Nest.exists_arcF hnw him
      exact arcF_mem_trace hs hse.symm
  have hhit2 : ∀ᵐ c ∂chordal k v₂, ¬ Disjoint c.trace K₂ := by
    filter_upwards [N5_3.ae_legal_chord hk' hv₂_leg] with c ⟨_, hch⟩
    let U_in := Φ '' (pt '' {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im})
    have h0_in : pt 0 ∈ U_in := ⟨pt 0, ⟨0, ⟨by simpa using hr, le_rfl⟩, rfl⟩, hΦ_zero⟩
    have hp_not_cl : pole ∉ closure U_in := by
      have hsub : U_in ⊆ Φ '' closure (onSphere N.outer.inside) :=
        image_mono fun _ ⟨z, hz, hze⟩ => by rw [← hze, hcl_outer]; exact ⟨z, ⟨hz.2, by linarith [hz.1, h3r]⟩, rfl⟩
      have hcl_sub : closure U_in ⊆ Φ '' closure (onSphere N.outer.inside) :=
        closure_minimal hsub (isClosed_closure.isCompact.image_of_continuousOn hΦ_cont).isClosed
      exact fun h => hΦ_no_pole (hcl_sub h)
    by_contra hdisj
    have hU_open_in_cl : ∃ O : Set Sph, IsOpen O ∧ O ∩ closure half = U_in := by
      set g := QuantumZipper.CA.schwarzReflect (localCoord Φ)
      have hS2 : r < S / 2 := by linarith [h3r]
      have hball_open : IsOpen (g '' Metric.ball (0 : ℂ) r) := by
          have hRBC0 : InteractingSLE.R16.IsRealBoundaryConformal (localCoord Φ) 0 (S / 2) := by
            refine ⟨hΦ_diff.mono (fun z hz => ⟨hz.1, ?_⟩), ?_, ?_, ?_, ?_⟩
            · rw [Metric.mem_ball, dist_zero_right]
              have hzn : ‖z‖ < S / 2 := by simpa only [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right] using hz.2
              linarith
            · intro z hz
              have hz_n : ‖z‖ ≤ S := by
                have hzn : ‖z‖ < S / 2 := by simpa only [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right] using hz.2
                linarith
              have hptz : pt z ∈ closure (onSphere N.outer.inside) :=
                hcl_outer ▸ ⟨z, ⟨hz.1, hz_n⟩, rfl⟩
              cases hval : Φ (pt z) using OnePoint.rec with
              | infty => exact (hΦ_no_pole ⟨pt z, hptz, hval⟩).elim
              | coe w =>
                have hcv : ContinuousAt value (Φ (pt z)) := by
                  rw [hval]; exact N4_5.continuousAt_value (OnePoint.coe_ne_infty w)
                have hc3 : ContinuousWithinAt (Φ ∘ pt) (QuantumZipper.Hbar ∩ Metric.ball ((0 : ℝ) : ℂ) (S / 2)) z :=
                  (hΦ_cont (pt z) hptz).comp
                    (OnePoint.continuous_coe.continuousWithinAt (s := QuantumZipper.Hbar ∩ Metric.ball ((0 : ℝ) : ℂ) (S / 2)))
                    (fun u hu => by rw [hcl_outer]; exact ⟨u, ⟨hu.1, by
                      have hun : ‖u‖ < S / 2 := by simpa only [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right] using hu.2
                      linarith⟩, rfl⟩)
                show Tendsto (value ∘ Φ ∘ pt) (𝓝[QuantumZipper.Hbar ∩ Metric.ball ((0 : ℝ) : ℂ) (S / 2)] z) (𝓝 (value (Φ (pt z))))
                exact hcv.tendsto.comp hc3.tendsto
            · intro z hzb him
              have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
              have hIcc : z.re ∈ Icc (-S) S := abs_le.1 (by
                have hzn : ‖z‖ < S / 2 := by simpa only [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right] using hzb
                rw [hzr, Complex.norm_real, Real.norm_eq_abs] at hzn; linarith)
              obtain ⟨y, hy, -⟩ := hΦ_real z.re hIcc
              have hre : Φ (pt (z.re : ℂ)) = realPt y := hy
              show (value (Φ (pt z))).im = 0; rw [hzr, hre]; simp [value, realPt]
            · intro z hz
              have hz_n : ‖z‖ < S := by
                have hzn : ‖z‖ < S / 2 := by simpa only [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right] using hz.2
                linarith
              obtain ⟨ζ, hζ, hζe⟩ := hΦ_half (by
                show pt z ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]
                exact ⟨z, ⟨hz.1, by rwa [Metric.mem_ball, dist_zero_right]⟩, rfl⟩)
              show 0 < (value (Φ (pt z))).im; rw [← hζe]; exact hζ
            · intro z hz w hw hzw
              have hz_n : ‖z‖ < S := by
                have hzn : ‖z‖ < S / 2 := by simpa only [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right] using hz.2
                linarith
              have hw_n : ‖w‖ < S := by
                have hwn : ‖w‖ < S / 2 := by simpa only [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right] using hw.2
                linarith
              have hptz : pt z ∈ closure (onSphere N.outer.inside) :=
                hcl_outer ▸ ⟨z, ⟨le_of_lt hz.1, hz_n.le⟩, rfl⟩
              have hptw : pt w ∈ closure (onSphere N.outer.inside) :=
                hcl_outer ▸ ⟨w, ⟨le_of_lt hw.1, hw_n.le⟩, rfl⟩
              obtain ⟨ζ1, _, hζ1⟩ := hΦ_half (by
                show pt z ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]
                exact ⟨z, ⟨hz.1, by rwa [Metric.mem_ball, dist_zero_right]⟩, rfl⟩)
              obtain ⟨ζ2, _, hζ2⟩ := hΦ_half (by
                show pt w ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]
                exact ⟨w, ⟨hw.1, by rwa [Metric.mem_ball, dist_zero_right]⟩, rfl⟩)
              have h1 : ζ1 = ζ2 := by change value (Φ (pt z)) = value (Φ (pt w)) at hzw; rwa [← hζ1, ← hζ2] at hzw
              exact OnePoint.coe_injective (hΦ_inj hptz hptw (hζ1.symm.trans ((congrArg pt h1).trans hζ2)))
          have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (S / 2)) := by
            simpa only [Complex.ofReal_zero] using hRBC0.differentiableOn_schwarzReflect
          have hg_inj : InjOn g (Metric.ball (0 : ℂ) (S / 2)) := by
            intro z hz w hw hzw
            rcases lt_trichotomy z.im 0 with hzn | hzz | hzp
            · have hcw : w.im < 0 := by
                by_contra hge; push_neg at hge
                have hg_z : (g z).im < 0 := by
                  have hcz : starRingEnd ℂ z ∈ halfDisk S :=
                    ⟨show 0 < (starRingEnd ℂ z).im by simp only [Complex.conj_im]; linarith,
                     by rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj]; have := Metric.mem_ball.1 hz; rw [dist_zero_right] at this; linarith⟩
                  obtain ⟨ζ, hζ, hζe⟩ := hΦ_half (by show pt (starRingEnd ℂ z) ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨_, hcz, rfl⟩)
                  have : g z = starRingEnd ℂ ζ := by show (if 0 ≤ z.im then _ else _) = _; rw [if_neg (not_le.2 hzn)]; simp [localCoord, ← hζe, value]
                  rw [this, Complex.conj_im]; linarith [show 0 < ζ.im from hζ]
                have hg_w : 0 ≤ (g w).im := by
                  have : g w = localCoord Φ w := if_pos hge
                  rw [this]
                  rcases hge.eq_or_lt with h0 | hpos
                  · have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [h0])
                    obtain ⟨y, hy, -⟩ := hΦ_real w.re (abs_le.1 (by have := Metric.mem_ball.1 hw; rw [dist_zero_right, hwr, Complex.norm_real, Real.norm_eq_abs] at this; linarith))
                    have hre : Φ (pt (w.re : ℂ)) = realPt y := hy
                    rw [hwr]; show 0 ≤ (value (Φ (pt (w.re : ℂ)))).im; rw [hre]; simp [value, realPt]
                  · obtain ⟨ζ, hζ, hζe⟩ := hΦ_half (by show pt w ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨w, ⟨hpos, by rw [Metric.mem_ball, dist_zero_right]; have := Metric.mem_ball.1 hw; rw [dist_zero_right] at this; linarith⟩, rfl⟩)
                    show 0 ≤ (value (Φ (pt w))).im; rw [← hζe]; exact hζ.le
                rw [hzw] at hg_z; linarith
              have hcz : g z = starRingEnd ℂ (localCoord Φ (starRingEnd ℂ z)) := if_neg (not_le.2 hzn)
              have hcw' : g w = starRingEnd ℂ (localCoord Φ (starRingEnd ℂ w)) := if_neg (not_le.2 hcw)
              rw [hcz, hcw'] at hzw
              have hloc := (starRingEnd ℂ).injective hzw
              exact (starRingEnd ℂ).injective (hRBC0.2.2.2.2
                ⟨show 0 < (starRingEnd ℂ z).im by simp only [Complex.conj_im]; linarith,
                 by rw [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right, Complex.norm_conj]
                    simpa [Metric.mem_ball, dist_zero_right] using hz⟩
                ⟨show 0 < (starRingEnd ℂ w).im by simp only [Complex.conj_im]; linarith,
                 by rw [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right, Complex.norm_conj]
                    simpa [Metric.mem_ball, dist_zero_right] using hw⟩ hloc)
            · have hwr : w.im = 0 := by
                by_contra hne; rcases lt_or_gt_of_ne hne with hwn | hwp
                · have hg_z : (g z).im = 0 := by
                    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzz])
                    obtain ⟨y, hy, -⟩ := hΦ_real z.re (abs_le.1 (by have := Metric.mem_ball.1 hz; rw [dist_zero_right, hzr, Complex.norm_real, Real.norm_eq_abs] at this; linarith))
                    have hre : Φ (pt (z.re : ℂ)) = realPt y := hy
                    rw [show g z = localCoord Φ z from if_pos hzz.ge, hzr]; show (value (Φ (pt (z.re : ℂ)))).im = 0; rw [hre]; simp [value, realPt]
                  have hcw : starRingEnd ℂ w ∈ halfDisk S :=
                    ⟨show 0 < (starRingEnd ℂ w).im by simp only [Complex.conj_im]; linarith, by rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj]; have := Metric.mem_ball.1 hw; rw [dist_zero_right] at this; linarith⟩
                  obtain ⟨ζ, hζ, hζe⟩ := hΦ_half (by show pt (starRingEnd ℂ w) ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨_, hcw, rfl⟩)
                  have : g w = starRingEnd ℂ ζ := by show (if 0 ≤ w.im then _ else _) = _; rw [if_neg (not_le.2 hwn)]; simp [localCoord, ← hζe, value]
                  rw [hzw, this, Complex.conj_im] at hg_z; linarith [show 0 < ζ.im from hζ]
                · have hg_z : (g z).im = 0 := by
                    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzz])
                    obtain ⟨y, hy, -⟩ := hΦ_real z.re (abs_le.1 (by have := Metric.mem_ball.1 hz; rw [dist_zero_right, hzr, Complex.norm_real, Real.norm_eq_abs] at this; linarith))
                    have hre : Φ (pt (z.re : ℂ)) = realPt y := hy
                    rw [show g z = localCoord Φ z from if_pos hzz.ge, hzr]; show (value (Φ (pt (z.re : ℂ)))).im = 0; rw [hre]; simp [value, realPt]
                  obtain ⟨ζ, hζ, hζe⟩ := hΦ_half (by show pt w ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨w, ⟨hwp, by rw [Metric.mem_ball, dist_zero_right]; have := Metric.mem_ball.1 hw; rw [dist_zero_right] at this; linarith⟩, rfl⟩)
                  have : g w = ζ := by rw [show g w = localCoord Φ w from if_pos hwp.le]; show value (Φ (pt w)) = ζ; rw [← hζe]; rfl
                  rw [hzw, this] at hg_z; linarith [show 0 < ζ.im from hζ]
              have h1 : g z = localCoord Φ z := if_pos hzz.ge
              have h2 : g w = localCoord Φ w := if_pos hwr.ge
              rw [h1, h2] at hzw
              have hptz : pt z ∈ closure (onSphere N.outer.inside) := hcl_outer ▸ ⟨z, ⟨hzz.ge, by have := Metric.mem_ball.1 hz; rw [dist_zero_right] at this; linarith⟩, rfl⟩
              have hptw : pt w ∈ closure (onSphere N.outer.inside) := hcl_outer ▸ ⟨w, ⟨hwr.ge, by have := Metric.mem_ball.1 hw; rw [dist_zero_right] at this; linarith⟩, rfl⟩
              have hnp1 : Φ (pt z) ≠ pole := fun h => hΦ_no_pole ⟨pt z, hptz, h⟩
              have hnp2 : Φ (pt w) ≠ pole := fun h => hΦ_no_pole ⟨pt w, hptw, h⟩
              have hp1 := N74_1Full.pt_value hnp1
              have hp2 := N74_1Full.pt_value hnp2
              exact OnePoint.coe_injective (hΦ_inj hptz hptw (hp1.symm.trans ((congrArg pt hzw).trans hp2)))
            · have hwp : 0 < w.im := by
                by_contra hle; push_neg at hle
                obtain ⟨ζ, hζ, hζe⟩ := hΦ_half (by show pt z ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨z, ⟨hzp, by rw [Metric.mem_ball, dist_zero_right]; have := Metric.mem_ball.1 hz; rw [dist_zero_right] at this; linarith⟩, rfl⟩)
                have hgz : (g z).im = ζ.im := by rw [show g z = localCoord Φ z from if_pos hzp.le]; show (value (Φ (pt z))).im = ζ.im; rw [← hζe]; rfl
                have hgw : (g w).im ≤ 0 := by
                  rcases hle.eq_or_lt with h0 | hwn
                  · have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [h0])
                    obtain ⟨y, hy, -⟩ := hΦ_real w.re (abs_le.1 (by have := Metric.mem_ball.1 hw; rw [dist_zero_right, hwr, Complex.norm_real, Real.norm_eq_abs] at this; linarith))
                    have hre : Φ (pt (w.re : ℂ)) = realPt y := hy
                    rw [show g w = localCoord Φ w from if_pos h0.ge, hwr]; show (value (Φ (pt (w.re : ℂ)))).im ≤ 0; rw [hre]; simp [value, realPt]
                  · have hcw : starRingEnd ℂ w ∈ halfDisk S :=
                      ⟨show 0 < (starRingEnd ℂ w).im by simp only [Complex.conj_im]; linarith, by rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj]; have := Metric.mem_ball.1 hw; rw [dist_zero_right] at this; linarith⟩
                    obtain ⟨ζ', hζ', hζe'⟩ := hΦ_half (by show pt (starRingEnd ℂ w) ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]; exact ⟨_, hcw, rfl⟩)
                    have : g w = starRingEnd ℂ ζ' := by show (if 0 ≤ w.im then _ else _) = _; rw [if_neg (not_le.2 hwn)]; simp [localCoord, ← hζe', value]
                    rw [this, Complex.conj_im]; linarith [show 0 < ζ'.im from hζ']
                rw [hzw] at hgz; linarith [show 0 < ζ.im from hζ]
              rw [show g z = localCoord Φ z from if_pos hzp.le, show g w = localCoord Φ w from if_pos hwp.le] at hzw
              exact hRBC0.2.2.2.2 ⟨hzp, by simpa [Complex.ofReal_zero] using hz⟩ ⟨hwp, by simpa [Complex.ofReal_zero] using hw⟩ hzw
          exact N29_3L.isOpen_image_ball hg_diff
            ⟨0, Metric.mem_ball_self (by positivity),
             ((r / 2 : ℝ) : ℂ) * Complex.I,
             by rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
                   Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith [hS2],
             fun heq => by
               have := hg_inj (Metric.mem_ball_self (by positivity))
                 (by rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
                       Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith [hS2]) heq
               have := congrArg Complex.im this
               simp at this; linarith [hr]⟩ hS2.le
      refine ⟨pt '' (g '' Metric.ball (0 : ℂ) r), OnePoint.isOpenEmbedding_coe.isOpenMap _ hball_open, ?_⟩
      ext z; constructor
      · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hzcl⟩
        have hgw_im : 0 ≤ (g w).im := N1_1.mem_closure_half hzcl
        have hw_im : 0 ≤ w.im := by
          by_contra hneg; push_neg at hneg
          -- If `w.im < 0`, then `g w = conj (localCoord Φ (conj w))` has `(g w).im < 0`!
          have hcw_H : starRingEnd ℂ w ∈ halfDisk S :=
            ⟨show 0 < (starRingEnd ℂ w).im by simp only [Complex.conj_im]; linarith,
             by rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj]; have := Metric.mem_ball.1 hw; rw [dist_zero_right] at this; linarith [h3r]⟩
          obtain ⟨ζ, hζ, hζe⟩ := hΦ_half (by
            show pt (starRingEnd ℂ w) ∈ onSphere (hCap (3 * r)); rw [h3r, N6_3Nest.onSphere_hCap]
            exact ⟨starRingEnd ℂ w, hcw_H, rfl⟩)
          have hgw_eq : g w = starRingEnd ℂ ζ := by
            show (if 0 ≤ w.im then _ else starRingEnd ℂ (localCoord Φ (starRingEnd ℂ w))) = _
            rw [if_neg (not_le.2 hneg)]; simp [localCoord, ← hζe, value]
          rw [hgw_eq] at hgw_im
          simp only [Complex.conj_im] at hgw_im
          linarith [show 0 < ζ.im from hζ]
        refine ⟨pt w, ⟨w, ⟨by simpa [Metric.mem_ball, dist_zero_right] using hw, hw_im⟩, rfl⟩, ?_⟩
        have hgw_eq : g w = localCoord Φ w := if_pos hw_im
        have hne_p : Φ (pt w) ≠ pole := fun h => hΦ_no_pole ⟨pt w,
          hcl_outer ▸ ⟨w, ⟨hw_im, by have := Metric.mem_ball.1 hw; rw [dist_zero_right] at this; linarith [h3r]⟩, rfl⟩, h⟩
        cases hΦw : Φ (pt w) using OnePoint.rec with
        | infty => exact (hne_p hΦw).elim
        | coe ζ => rw [hgw_eq]; show pt ζ = pt (localCoord Φ w); dsimp [localCoord]; rw [hΦw]; rfl
      · rintro ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, rfl⟩
        have hgw_eq : g w = localCoord Φ w := if_pos hw2
        have hptw : pt w ∈ closure (onSphere N.outer.inside) :=
          hcl_outer ▸ ⟨w, ⟨hw2, by linarith [h3r]⟩, rfl⟩
        have hne_p : Φ (pt w) ≠ pole := fun h => hΦ_no_pole ⟨pt w, hptw, h⟩
        cases hΦw : Φ (pt w) using OnePoint.rec with
        | infty => exact (hne_p hΦw).elim
        | coe ζ =>
          refine ⟨⟨ζ, ⟨w, by rwa [Metric.mem_ball, dist_zero_right], ?_⟩, rfl⟩, ?_⟩
          · rw [hgw_eq]; show value (Φ (pt w)) = ζ; rw [hΦw]; rfl
          · rw [show (ζ : Sph) = Φ (pt w) from hΦw.symm]; exact (hΦ_inv (pt w) hptw).2
    obtain ⟨O, hOo, hO_eq⟩ := hU_open_in_cl
    have hcomp_UK : IsCompact (U_in ∪ K₂) := by
      have hcl_UK : U_in ∪ K₂ = Φ '' (pt '' N6_3Nest.cdisk r) := by
        ext y; constructor
        · rintro (⟨_, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩ | ⟨w, hw, rfl⟩)
          · exact ⟨pt z, ⟨z, ⟨hz2, hz1.le⟩, rfl⟩, rfl⟩
          · obtain ⟨s, hs, rfl⟩ := N6_3Nest.mem_arc_trace hw
            exact ⟨pt (N6_3Nest.arcF r s), ⟨N6_3Nest.arcF r s, ⟨N6_3Nest.arcF_im_nonneg hr.le hs,
              (N6_3Nest.norm_arcF hr.le s).le⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩
          rcases hz2.lt_or_eq with hlt | heq
          · exact Or.inl ⟨pt z, ⟨z, ⟨hlt, hz1⟩, rfl⟩, rfl⟩
          · obtain ⟨s, hs, hse⟩ := N6_3Nest.exists_arcF heq hz1
            exact Or.inr ⟨pt z, arcF_mem_trace hs (hse ▸ rfl), rfl⟩
      rw [hcl_UK]
      have hKr_comp : IsCompact (pt '' N6_3Nest.cdisk r) := by
        have h1 : N6_3Nest.cdisk r = Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} := by
          ext z; simp [N6_3Nest.cdisk, Metric.mem_closedBall, dist_zero_right, and_comm]
        rw [h1]
        exact ((isCompact_closedBall (0 : ℂ) r).inter_right
          (isClosed_le continuous_const Complex.continuous_im)).image OnePoint.continuous_coe
      exact hKr_comp.image_of_continuousOn (hΦ_cont.mono fun _ ⟨z, hz, hze⟩ => by
        rw [← hze, hcl_outer]; exact ⟨z, ⟨hz.1, by linarith [hz.2, h3r]⟩, rfl⟩)
    have hconn_c : IsPreconnected c.trace :=
      (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image (fun t => c.run t) (N17_2Window.continuous_run c).continuousOn
    have hcov : c.trace ⊆ O ∪ (U_in ∪ K₂)ᶜ := fun z hz => by
      by_cases h1 : z ∈ U_in
      · exact Or.inl (by have := hO_eq.symm ▸ h1; exact this.1)
      · exact Or.inr fun h2 => h2.elim h1 (fun hK => Set.disjoint_left.1 hdisj hz hK)
    have hne1 : (c.trace ∩ O).Nonempty := ⟨pt 0, hch.1 ▸ N9_8.run_mem_trace c 0, (hO_eq.symm ▸ h0_in).1⟩
    have hne2 : (c.trace ∩ (U_in ∪ K₂)ᶜ).Nonempty :=
      ⟨pole, hch.2.1 ▸ N9_8.run_mem_trace c 1, fun h => h.elim (fun h1 => hp_not_cl (subset_closure h1)) hpK₂⟩
    obtain ⟨z, hzc, hzO, hznot⟩ := hconn_c O (U_in ∪ K₂)ᶜ hOo hcomp_UK.isClosed.isOpen_compl hcov hne1 hne2
    have hz_in : z ∈ U_in := hO_eq ▸ ⟨hzO, hch.2.2 hzc⟩
    exact hznot (Or.inl hz_in)
  -- `through` and `after` commute with any continuous injective map `f` on `closure half`!
  have hcomm_map : ∀ {f : SphereMap} (hfc : ContinuousOn f (closure half)) (hfi : InjOn f (closure half))
      (E : Set Sph) (hEc : IsClosed E) (hEsub : E ⊆ closure half) (y : Curve)
      (hy : y.trace ⊆ closure half) (hy_ne : y.start ≠ y.finish),
      (y.map f).through (f '' E) = (y.through E).map f ∧
      (y.map f).after ((y.map f).through (f '' E)) = (y.after (y.through E)).map f := by
    intro f hfc hfi E hEc hEsub y hy hy_ne
    have h1 : (y.map f).through (f '' E) = (y.through E).map f :=
      N6_4.through_map_injOn isClosed_closure.isCompact hy hfc hfi hEc hEsub
    refine ⟨h1, ?_⟩
    -- Prove `after` commutes via `StrongMarkov.after_ofRaw`!
    let τ := N6_1C.tau y E
    have hpK : ∀ u, y.rep u ∈ closure half := fun u => hy (N17_2Chart.rep_mem_trace y u)
    let q := N17_2Chart.comp f y.rep hfc hpK
    have hq_ne : q 0 ≠ q 1 := fun h => by
      have := hfi (hpK 0) (hpK 1) h
      rw [N7_1C.rep_zero, N7_1C.rep_one] at this
      exact hy_ne this
    have hLq : 0 < Curve.clock q 1 := N6_3.clock_pos_of_ne (u := 1) hq_ne.symm
    have hLy : 0 < Curve.clock y.rep 1 := N6_3.clock_pos_of_ne (u := 1) (by
      rw [N7_1C.rep_zero, N7_1C.rep_one]; exact hy_ne.symm)
    have hmap_y : y.map f = Curve.ofRaw q := N17_2Chart.map_eq isClosed_closure.isCompact hy hfc
    have hofFun_raw : ∀ (g : ℝ → Sph) (hg : ContinuousOn g unitInterval),
        Curve.ofFun g = Curve.ofRaw ⟨fun u => g u, hg.comp_continuous continuous_subtype_val Subtype.prop⟩ := by
      intro g hg
      have hex : ∃ p : RawCurve, ∀ u : unitInterval, p u = g u :=
        ⟨⟨fun u => g u, hg.comp_continuous continuous_subtype_val Subtype.prop⟩, fun _ => rfl⟩
      have heps := Classical.epsilon_spec hex
      show Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = g u) = _
      congr 1; ext u; exact heps u
    have hcut_y : y.through E = Curve.ofFun (fun s => y.rep (projIcc 0 1 zero_le_one ((τ : ℝ) * s))) := by
      rw [N6_1C.through_eq]
      rw [hofFun_raw (fun s => y.rep (projIcc 0 1 zero_le_one ((τ : ℝ) * s)))
        (y.rep.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))).continuousOn]
      congr 1; ext u; dsimp [N6_1C.cut, N6_1C.tmul]
      rw [projIcc_of_mem zero_le_one ⟨mul_nonneg τ.2.1 u.2.1, mul_le_one₀ τ.2.2 u.2.1 u.2.2⟩]
    have hcut_q : (y.through E).map f = Curve.ofFun (fun s => q (projIcc 0 1 zero_le_one ((τ : ℝ) * s))) := by
      have hcutK : ∀ u, N6_1C.cut.curry (y.rep, τ) u ∈ closure half := fun u => hpK (N6_1C.tmul τ u)
      rw [N6_1C.through_eq, N17_2Chart.map_ofRaw isClosed_closure.isCompact hcutK hfc,
        hofFun_raw (fun s => q (projIcc 0 1 zero_le_one ((τ : ℝ) * s)))
          (q.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))).continuousOn]
      congr 1; ext u; dsimp [N17_2Chart.comp, N6_1C.cut, N6_1C.tmul, q]
      exact congrArg (fun t => f (y.rep t)) (projIcc_of_mem zero_le_one ⟨mul_nonneg τ.2.1 u.2.1, mul_le_one₀ τ.2.2 u.2.1 u.2.2⟩).symm
    have hafter_q : (Curve.ofRaw q).after (Curve.ofFun (fun s => q (projIcc 0 1 zero_le_one ((τ : ℝ) * s)))) =
        Curve.ofFun (fun s => q (projIcc 0 1 zero_le_one ((τ : ℝ) + (1 - (τ : ℝ)) * s))) :=
      StrongMarkov.after_ofRaw hLq τ.2
    have hafter_y : y.after (y.through E) =
        Curve.ofFun (fun s => y.rep (projIcc 0 1 zero_le_one ((τ : ℝ) + (1 - (τ : ℝ)) * s))) := by
      have h := StrongMarkov.after_ofRaw hLy τ.2
      rwa [N17_2Chart.ofRaw_rep, ← hcut_y] at h
    rw [h1, hmap_y, hcut_q, hafter_q, hafter_y]
    let tailRaw : RawCurve := ⟨fun u => y.rep (projIcc 0 1 zero_le_one ((τ : ℝ) + (1 - (τ : ℝ)) * (u : ℝ))),
      y.rep.continuous.comp (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩
    have htail_raw : Curve.ofFun (fun s => y.rep (projIcc 0 1 zero_le_one ((τ : ℝ) + (1 - (τ : ℝ)) * s))) =
        Curve.ofRaw tailRaw :=
      hofFun_raw (fun s => y.rep (projIcc 0 1 zero_le_one ((τ : ℝ) + (1 - (τ : ℝ)) * s)))
        (y.rep.continuous.comp (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
    rw [htail_raw, N17_2Chart.map_ofRaw (p := tailRaw) isClosed_closure.isCompact (fun u => hpK _) hfc,
      hofFun_raw (fun s => q (projIcc 0 1 zero_le_one ((τ : ℝ) + (1 - (τ : ℝ)) * s)))
        (q.continuous.comp (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn]
    congr 1
  -- Identify the two pushed-forward segment laws with `((turnLaunch v₁' n_turn).experiment N k).map Prod.fst`
  -- and `(L₂'.experiment N k).map Prod.fst` pushed forward by `p₁.chart`!
  have hK₁_cl : K₁ ⊆ closure half := hK₁_sub.trans (closure_mono (by
    show onSphere (hCap (3 * r)) ⊆ half
    rw [h3r, N6_3Nest.onSphere_hCap]; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩))
  have hK₂_cl : K₂ ⊆ closure half := by
    rintro _ ⟨w, hw, rfl⟩; exact (hΦ_inv w (hK₁_sub hw)).2
  have hEquiv_cut : Equivalent ((inChart p₁.chart (chordal k v₁)).map (fun y => y.through K_cut))
      ((inChart p₂.chart (chordal k v₂)).map (fun y => y.through K_cut)) := by
    have hm_thru : Measurable (fun y : Curve => y.through K_cut) :=
      N6_1C.measurable_through hK_cut_comp.isClosed
    have hae_p1 : AEMeasurable (fun y : Curve => y.map p₁.chart) (chordal k v₁) :=
      N14_1.aemeasurable_map_chordal hk.1 hv₁_leg.1 hp₁.2.2.2.2.1.1.1.2
    have hae_p2 : AEMeasurable (fun y : Curve => y.map p₂.chart) (chordal k v₂) :=
      N14_1.aemeasurable_map_chordal hk.1 hv₂_leg.1 hp₂.2.2.2.2.1.1.1.2
    -- LHS = `((turnLaunch v₁' n_turn).experiment N k).map (p₁.chart ∘ Prod.fst)`.
    have hlhs : (inChart p₁.chart (chordal k v₁)).map (fun y => y.through K_cut) =
        (((N4_6TurnGraph.turnLaunch v₁' n_turn).experiment N k).map Prod.fst).map (fun c => c.map p₁.chart) := by
      unfold inChart
      rw [← hch_v1]
      have hae_p1' : AEMeasurable (fun y : Curve => y.map p₁.chart) (chordal k v₁') := by rwa [hch_v1]
      rw [AEMeasurable.map_map_of_aemeasurable hm_thru.aemeasurable hae_p1']
      have hfst_exp : ((N4_6TurnGraph.turnLaunch v₁' n_turn).experiment N k).map Prod.fst =
          (chordal k v₁').map (fun c => c.through K₁) := by
        have h1 : ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
            (c.through (id '' N.inner.edge.trace)).map (InverseOn id (closure (onSphere N.outer.inside))) =
              c.through K₁ := by
          intro c hc0 hc
          have hL1_valid := N4_6TurnGraph.turnLaunch_valid hN (N5_2.ready_of_legal hv₁'_lr.1) n_turn
          have hsub : (c.through (id '' N.inner.edge.trace)).trace ⊆ closure (onSphere N.outer.inside) :=
            (N4_1.segment_trace_subset hN hL1_valid hc0 hc).trans (by
              change id '' closure (onSphere N.inner.inside) ⊆ closure (onSphere N.outer.inside)
              rw [image_id]; exact N4_1.closure_inner_subset hN)
          rw [image_id] at hsub ⊢
          rw [N17_2Chart.map_congr (f := InverseOn id (closure (onSphere N.outer.inside))) (g := id) hsub
            (fun z hz => inverseOn_eq (f := id) (injOn_id _) hz rfl), N1_1.map_id]
        have hm_seg : Measurable (fun c : Curve => c.through K₁) :=
          N6_1C.measurable_through hK₁_comp.isClosed
        have hae_exp := N4_1.experiment_aemeasurable hN
          (N4_6TurnGraph.turnLaunch_valid hN (N5_2.ready_of_legal hv₁'_lr.1) n_turn) hk.1
        unfold Launch.experiment
        rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hae_exp]
        have h2 : (Prod.fst ∘ fun x : Curve × HField =>
            (Launch.segment N (N4_6TurnGraph.turnLaunch v₁' n_turn) x.1,
              Launch.localField N k (N4_6TurnGraph.turnLaunch v₁' n_turn) x.2)) =ᵐ[paired k v₁']
            (fun x : Curve × HField => x.1.through K₁) := by
          filter_upwards [N4_1.ae_paired_geom hk.1 hv₁'_lr.1.1] with x hx
          exact h1 x.1 hx.1 hx.2
        have hw_eq : (N4_6TurnGraph.turnLaunch v₁' n_turn).word = v₁' := rfl
        rw [hw_eq, Measure.map_congr h2,
          show (fun x : Curve × HField => x.1.through K₁) = (fun c : Curve => c.through K₁) ∘ Prod.fst from rfl,
          ← Measure.map_map hm_seg measurable_fst, N15_6.paired_fst hk.1 hv₁'_lr.1.1]
      rw [hfst_exp]
      have hae_p1_k1 : AEMeasurable (fun c : Curve => c.map p₁.chart) ((chordal k v₁').map (fun c => c.through K₁)) := by
        exact N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp₁.2.2.2.2.1.1.1.2
          ((ae_map_iff (N6_1C.measurable_through hK₁_comp.isClosed).aemeasurable
            (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
            ((N3_2.ae_trace hk.1 hv₁'_lr.1.1).mono fun c hc =>
              (N4_1.trace_through_subset c K₁).trans (by
                rintro _ ⟨t, ht, rfl⟩; exact hc ⟨t, ⟨ht.1, ht.2.trans (N4_1.firstTime_mem c K₁).2⟩, rfl⟩)))
      rw [AEMeasurable.map_map_of_aemeasurable hae_p1_k1 (N6_1C.measurable_through hK₁_comp.isClosed).aemeasurable]
      refine Measure.map_congr ?_
      filter_upwards [N3_2.ae_trace hk.1 hv₁'_lr.1.1, N5_3.ae_legal_chord hk' hv₁'_lr.1] with c hc ⟨_, hch⟩
      have hne : c.start ≠ c.finish := by rw [hch.1, hch.2.1]; exact OnePoint.coe_ne_infty 0
      exact (hcomm_map hp₁.2.2.2.2.1.1.1.2 hp₁.2.2.2.2.1.2 K₁ hK₁_comp.isClosed hK₁_cl c hc hne).1
    -- RHS = `(L₂'.experiment N k).map (p₁.chart ∘ Prod.fst)`.
    have hrhs : (inChart p₂.chart (chordal k v₂)).map (fun y => y.through K_cut) =
        ((L₂'.experiment N k).map Prod.fst).map (fun c => c.map p₁.chart) := by
      unfold inChart
      rw [← hch_v2]
      have hae_p2' : AEMeasurable (fun y : Curve => y.map p₂.chart) (chordal k v₂') := by rwa [hch_v2]
      rw [AEMeasurable.map_map_of_aemeasurable hm_thru.aemeasurable hae_p2']
      have hae_exp2 := N4_1.experiment_aemeasurable hN hL₂'_valid hk.1
      unfold Launch.experiment
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hae_exp2]
      have hmap_p1_L2 : AEMeasurable (fun c : Curve => c.map p₁.chart)
          ((paired k v₂').map (fun x : Curve × HField => (x.1.through K₂).map (InverseOn Φ (closure (onSphere N.outer.inside))))) := by
        refine N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp₁.2.2.2.2.1.1.1.2 ?_
        have h1 : ∀ᵐ x ∂paired k v₂', ((x.1.through K₂).map (InverseOn Φ (closure (onSphere N.outer.inside)))).trace ⊆ closure half := by
          filter_upwards [N4_1.ae_paired_geom hk.1 hv₂'_lr.1.1] with x hx
          have hsub_Φ : (x.1.through K₂).trace ⊆ Φ '' closure (onSphere N.outer.inside) :=
            (N4_1.segment_trace_subset hN hL₂'_valid hx.1 hx.2).trans
              (image_mono (N4_1.closure_inner_subset hN))
          have hinv_c := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hΦ_cont hΦ_inj
          rw [trace_map_of_continuousOn (isClosed_closure.isCompact.image_of_continuousOn hΦ_cont) hsub_Φ hinv_c]
          rintro _ ⟨_, htr, rfl⟩
          obtain ⟨w, hw, rfl⟩ := hsub_Φ htr
          rw [inverseOn_eq hΦ_inj hw rfl]
          exact closure_mono (by show onSphere (hCap (3 * r)) ⊆ half; rw [h3r, N6_3Nest.onSphere_hCap]; rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩) hw
        have hae_seg := measurable_fst.aemeasurable.comp_aemeasurable hae_exp2
        exact (ae_map_iff hae_seg (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 h1
      have hmap_p1_L2' : AEMeasurable (fun c : Curve => c.map p₁.chart)
          ((paired k L₂'.word).map (Prod.fst ∘ fun x : Curve × HField =>
            (Launch.segment N L₂' x.1, Launch.localField N k L₂' x.2))) := hmap_p1_L2
      rw [AEMeasurable.map_map_of_aemeasurable hmap_p1_L2' (measurable_fst.aemeasurable.comp_aemeasurable hae_exp2)]
      have hcomp_p2 : (fun x : Curve × HField =>
          ((x.1.through K₂).map (InverseOn Φ (closure (onSphere N.outer.inside)))).map p₁.chart) =ᵐ[paired k v₂']
          (fun x : Curve × HField => (x.1.map p₂.chart).through K_cut) := by
        have hch := N5_3.ae_legal_chord hk' hv₂'_lr.1
        rw [← N15_6.paired_fst hk.1 hv₂'_lr.1.1] at hch
        filter_upwards [N4_1.ae_paired_geom hk.1 hv₂'_lr.1.1, ae_of_ae_map measurable_fst.aemeasurable hch] with x hx ⟨_, hxch⟩
        have hsub_Φ : (x.1.through K₂).trace ⊆ Φ '' closure (onSphere N.outer.inside) :=
          (N4_1.segment_trace_subset hN hL₂'_valid hx.1 hx.2).trans
            (image_mono (N4_1.closure_inner_subset hN))
        have hinv_c := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hΦ_cont hΦ_inj
        have hmaps : MapsTo (InverseOn Φ (closure (onSphere N.outer.inside)))
            (Φ '' closure (onSphere N.outer.inside)) (closure (onSphere N.outer.inside)) := by
          rintro _ ⟨w, hw, rfl⟩; rwa [inverseOn_eq hΦ_inj hw rfl]
        have hcomp_eq : ((x.1.through K₂).map (InverseOn Φ (closure (onSphere N.outer.inside)))).map p₁.chart =
            (x.1.through K₂).map (p₁.chart ∘ InverseOn Φ (closure (onSphere N.outer.inside))) :=
          N17_2Chart.map_map (isClosed_closure.isCompact.image_of_continuousOn hΦ_cont) isClosed_closure.isCompact
            hsub_Φ hinv_c hmaps (hp₁.2.2.2.2.1.1.1.2.mono (closure_mono (by
              show onSphere (hCap (3 * r)) ⊆ half; rw [h3r, N6_3Nest.onSphere_hCap]
              rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩)))
        have hcongr : (x.1.through K₂).map (p₁.chart ∘ InverseOn Φ (closure (onSphere N.outer.inside))) =
            (x.1.through K₂).map p₂.chart :=
          N17_2Chart.map_congr hsub_Φ (by
            rintro _ ⟨w, hw, rfl⟩
            simp only [Function.comp_apply, inverseOn_eq hΦ_inj hw rfl]
            exact (hΦ_inv w hw).1.symm)
        rw [hcomp_eq, hcongr, hK_cut_eq2]
        have hne : x.1.start ≠ x.1.finish := by rw [hxch.1, hxch.2.1]; exact OnePoint.coe_ne_infty 0
        exact (hcomm_map hp₂.2.2.2.2.1.1.1.2 hp₂.2.2.2.2.1.2 K₂ hK₂_comp.isClosed hK₂_cl x.1 hx.2 hne).1.symm
      rw [show L₂'.word = v₂' from rfl, show ((fun c : Curve => c.map p₁.chart) ∘ Prod.fst ∘
          fun x : Curve × HField => (Launch.segment N L₂' x.1, Launch.localField N k L₂' x.2)) =
          (fun x : Curve × HField => ((x.1.through K₂).map (InverseOn Φ (closure (onSphere N.outer.inside)))).map p₁.chart) from rfl,
        Measure.map_congr hcomp_p2]
      have hpf : (paired k v₂').map Prod.fst = chordal k v₂' := N15_6.paired_fst hk.1 hv₂'_lr.1.1
      have hm_comb : AEMeasurable (fun c : Curve => (c.map p₂.chart).through K_cut) ((paired k v₂').map Prod.fst) :=
        hpf.symm ▸ hm_thru.aemeasurable.comp_aemeasurable hae_p2'
      rw [show Measure.map ((fun y => y.through K_cut) ∘ fun y => y.map p₂.chart) (chordal k v₂') =
          Measure.map (fun c : Curve => (c.map p₂.chart).through K_cut) ((paired k v₂').map Prod.fst) by
        rw [hpf]; rfl]
      exact (AEMeasurable.map_map_of_aemeasurable hm_comb measurable_fst.aemeasurable)
    rw [hlhs, hrhs]
    -- Push `hEquiv_seg` forward by `·.map p₁.chart` (which is a.e. measurable on both equivalent measures!)
    have htr_ae1 : ∀ᵐ c ∂((N4_6TurnGraph.turnLaunch v₁' n_turn).experiment N k).map Prod.fst,
        c.trace ⊆ closure half := by
      have hL1_valid := N4_6TurnGraph.turnLaunch_valid hN (N5_2.ready_of_legal hv₁'_lr.1) n_turn
      have hae_exp := N4_1.experiment_aemeasurable hN hL1_valid hk.1
      unfold Launch.experiment
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hae_exp]
      refine (ae_map_iff (measurable_fst.aemeasurable.comp_aemeasurable hae_exp)
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
      filter_upwards [N4_1.ae_paired_geom hk.1 hv₁'_lr.1.1] with x hx
      have hsub : (x.1.through (id '' N.inner.edge.trace)).trace ⊆ closure (onSphere N.outer.inside) :=
        (N4_1.segment_trace_subset hN hL1_valid hx.1 hx.2).trans (by
          change id '' closure (onSphere N.inner.inside) ⊆ closure (onSphere N.outer.inside)
          rw [image_id]; exact N4_1.closure_inner_subset hN)
      dsimp only [Function.comp_apply]
      rw [show Launch.segment N (N4_6TurnGraph.turnLaunch v₁' n_turn) x.1 =
          (x.1.through (id '' N.inner.edge.trace)).map (InverseOn id (closure (onSphere N.outer.inside))) from rfl]
      rw [image_id] at hsub ⊢
      rw [N17_2Chart.map_congr (f := InverseOn id (closure (onSphere N.outer.inside))) (g := id) hsub
          (fun z hz => inverseOn_eq (f := id) (injOn_id _) hz rfl), N1_1.map_id]
      exact hsub.trans (closure_mono (by
        show onSphere (hCap (3 * r)) ⊆ half; rw [h3r, N6_3Nest.onSphere_hCap]
        rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩))
    have htr_ae2 : ∀ᵐ c ∂(L₂'.experiment N k).map Prod.fst, c.trace ⊆ closure half :=
      hEquiv_seg.2.ae_le htr_ae1
    have hae1 := N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp₁.2.2.2.2.1.1.1.2 htr_ae1
    have hae2 := N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp₁.2.2.2.2.1.1.1.2 htr_ae2
    exact ⟨ac_map_aemeasurable hEquiv_seg.1 hae2, ac_map_aemeasurable hEquiv_seg.2 hae1⟩
  refine ⟨r, Φ, hr, hK₁_comp, hK₂_comp, hK_cut_comp, hK₂_cl, hK_cut_eq2.symm, h0K₁, hpK₁, h0K₂, hpK₂, hK₁_real, hK₂_real,
    hhit1, hhit2,
    fun y hy => N6_4.through_map_injOn isClosed_closure.isCompact hy hp₁.2.2.2.2.1.1.1.2 hp₁.2.2.2.2.1.2 hK₁_comp.isClosed hK₁_cl,
    fun y hy => by
      change (y.map p₂.chart).through K_cut = _
      rw [hK_cut_eq2]
      exact N6_4.through_map_injOn isClosed_closure.isCompact hy hp₂.2.2.2.2.1.1.1.2 hp₂.2.2.2.2.1.2 hK₂_comp.isClosed hK₂_cl,
    fun y hy hne => (hcomm_map hp₁.2.2.2.2.1.1.1.2 hp₁.2.2.2.2.1.2 K₁ hK₁_comp.isClosed hK₁_cl y hy hne).2,
    fun y hy hne => by
      change (y.map p₂.chart).after ((y.map p₂.chart).through K_cut) = _
      rw [hK_cut_eq2]
      exact (hcomm_map hp₂.2.2.2.2.1.1.1.2 hp₂.2.2.2.2.1.2 K₂ hK₂_comp.isClosed hK₂_cl y hy hne).2,
    hEquiv_cut⟩

/-! ### Initial-pocket positive-probability coupling -/

/-- **Initial-pocket coupling**: given simple half-chords `x₁, x₂` agreeing on an initial arc and
initial right pockets `p₁, p₂` with `pᵢ.exit = realPt qᵢ` (`qᵢ > 0`), there is a probability
measure `J` on `Curve × Curve` whose marginals are absolutely continuous to
`inChart p₁.chart (chordal k v₁)` and `inChart p₂.chart (chordal k v₂)`, giving strictly positive
probability to pairs `(y₁, y₂)` agreeing on a nontrivial initial arc whose suffixes avoid
`closure (.left.physicalRay)`. -/
theorem initial_pocket_couple {k a : ℝ} (hk : flowing k) (ha0 : 0 < a) (ha2 : a < 2)
    {w : Word} (hw : w.legal)
    {x₁ x₂ : Curve} (hx₁ : x₁.Simple ∧ halfChord x₁) (hx₂ : x₂.Simple ∧ halfChord x₂)
    {u₀ v₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1)
    (hagree : x₁.part 0 u₀ = x₂.part 0 v₀)
    {p₁ p₂ : Pocket} (hp₁ : p₁.ofChord x₁) (hp₁s : p₁.side = .right) (hp₁f : p₁.first = 0)
    (hp₂ : p₂.ofChord x₂) (hp₂s : p₂.side = .right) (hp₂f : p₂.first = 0)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁e : p₁.exit = realPt q₁)
    (hq₂ : 0 < q₂) (hq₂e : p₂.exit = realPt q₂)
    {v₁ v₂ : Word} (hv₁_leg : v₁.legal) (hv₁_read : p₁.readsWord w v₁ (a - 2))
    (hv₂_leg : v₂.legal) (hv₂_read : p₂.readsWord w v₂ (a - 2)) :
    ∃ J : Measure (Curve × Curve), IsProbabilityMeasure J ∧
      J.map Prod.fst ≪ inChart p₁.chart (chordal k v₁) ∧
      J.map Prod.snd ≪ inChart p₂.chart (chordal k v₂) ∧
      0 < J {p : Curve × Curve | p.1.Simple ∧ p.2.Simple ∧
        ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < 1 ∧ 0 < a₂ ∧ a₂ < 1 ∧
          p.1.part 0 a₁ = p.2.part 0 a₂ ∧
          Disjoint ((p.1.part a₁ 1).trace ∪ (p.2.part a₂ 1).trace) (closure Side.left.physicalRay)} := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨r, Φ, hr, hK₁_c, hK₂_c, hK_c, hK₂_cl, hK_cut_eq2, h0K₁, hpK₁, h0K₂, hpK₂, hK₁_r, hK₂_r,
    hhit1, hhit2, hthru1, hthru2, hafter1, hafter2, hEquiv⟩ :=
    initial_pocket_transition_equiv hk ha0 ha2 hw hx₁ hx₂ hu₀ hv₀ hagree
      hp₁ hp₁s hp₁f hp₂ hp₂s hp₂f hq₁ hq₁e hq₂ hq₂e hv₁_leg hv₁_read hv₂_leg hv₂_read
  set K₁ := (N6_3Nest.semiCap r).edge.trace
  set K₂ := Φ '' K₁
  set K_cut := p₁.chart '' K₁
  set μ₁ := inChart p₁.chart (chordal k v₁)
  set μ₂ := inChart p₂.chart (chordal k v₂)
  haveI : IsProbabilityMeasure (chordal k v₁) := StageLaw.isProbabilityMeasure_chordal hk.1 hv₁_leg.1
  haveI : IsProbabilityMeasure (chordal k v₂) := StageLaw.isProbabilityMeasure_chordal hk.1 hv₂_leg.1
  have hae_p1 : AEMeasurable (fun y : Curve => y.map p₁.chart) (chordal k v₁) :=
    N14_1.aemeasurable_map_chordal hk.1 hv₁_leg.1 hp₁.2.2.2.2.1.1.1.2
  have hae_p2 : AEMeasurable (fun y : Curve => y.map p₂.chart) (chordal k v₂) :=
    N14_1.aemeasurable_map_chordal hk.1 hv₂_leg.1 hp₂.2.2.2.2.1.1.1.2
  haveI : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff hae_p1).2 inferInstance
  haveI : IsProbabilityMeasure μ₂ := (Measure.isProbabilityMeasure_map_iff hae_p2).2 inferInstance
  -- Preimage of `closure (.left.physicalRay)` in each pocket `pᵢ` lies in `realPt '' [-Mᵢ, 0]`!
  have hpre_bound : ∀ (p : Pocket) (x : Curve) (q : ℝ), p.ofChord x → p.side = .right →
      0 < q → p.exit = realPt q →
      ∃ M > 0, ∀ z ∈ closure half, p.chart z ∈ closure Side.left.physicalRay →
        z ∈ realPt '' Icc (-M) 0 := by
    intro p x q hp hps hq hqe
    have hcl_L : IsClosed (closure Side.left.physicalRay) := isClosed_closure
    have hq_not_L : realPt q ∉ closure Side.left.physicalRay := by
      intro hmem
      rw [closure_left_physicalRay] at hmem
      rcases hmem with ⟨t, ht, hte⟩ | hpole
      · have ht0 : t ≤ 0 := ht
        have : t = q := Complex.ofReal_injective (OnePoint.coe_injective hte); linarith
      · exact OnePoint.coe_ne_infty _ hpole
    have hlim_p : Tendsto (fun u : ℝ => realPt u) atBot (𝓝[closure half] pole) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall N9_8.realPt_mem_closure_half⟩
      have h1 : Tendsto (fun u : ℝ => ((u : ℂ))) atBot (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
        have hnorm : (norm ∘ fun u : ℝ => ((u : ℂ))) = fun u => |u| := by
          ext u; simp [Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm]; exact tendsto_abs_atBot_atTop
      have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h2
      exact h2.comp h1
    have hlim_f : Tendsto (fun u : ℝ => p.chart (realPt u)) atBot (𝓝 (realPt q)) := by
      have := (hp.2.2.2.2.1.1.1.2 pole N4_5.pole_mem_closure_half).tendsto.comp hlim_p
      rwa [show p.chart pole = realPt q from hqe] at this
    have hev : ∀ᶠ u in atBot, p.chart (realPt u) ∉ closure Side.left.physicalRay :=
      hlim_f (hcl_L.isOpen_compl.mem_nhds hq_not_L)
    rw [eventually_atBot] at hev
    obtain ⟨a1, ha1⟩ := hev
    refine ⟨max (-a1) 1, by positivity, fun z hz hmem => ?_⟩
    cases hz' : z using OnePoint.rec with
    | infty =>
      rw [hz'] at hmem
      exact (hq_not_L (hqe ▸ hmem)).elim
    | coe ζ =>
      rw [hz'] at hz hmem
      have hζ_im : 0 ≤ ζ.im := N1_1.mem_closure_half hz
      rcases hζ_im.lt_or_eq with hpos | hzero
      · exfalso
        have hdom : p.chart (ζ : Sph) ∈ onSphere p.dom := N9_8.image_half hp ▸ mem_image_of_mem _ ⟨ζ, hpos, rfl⟩
        obtain ⟨w0, hw0, hwe⟩ := hdom
        rw [← hwe, closure_left_physicalRay] at hmem
        rcases hmem with ⟨t, -, hte⟩ | hpole
        · have := congrArg Complex.im (OnePoint.coe_injective hte)
          simp only [Complex.ofReal_im] at this
          exact (N6_6Region.dom_in hp (mem_image_of_mem pt hw0)).1 |> fun hmemH => by
            obtain ⟨z', hz', hz'e⟩ := hmemH
            have hz'w : z' = w0 := OnePoint.coe_injective hz'e
            exact ((hz'w ▸ hz' : 0 < w0.im)).ne' this.symm
        · exact OnePoint.coe_ne_infty _ hpole
      · have hζ_eq : (ζ : Sph) = realPt ζ.re := congrArg pt (Complex.ext rfl (by simp [hzero]))
        have hle0 : ζ.re ≤ 0 := by
          by_contra hgt; push_neg at hgt
          have hbase : p.chart (realPt ζ.re) ∈ p.base :=
            ⟨realPt ζ.re, ⟨ζ.re, by rw [hps]; show 0 < (1 : ℝ) * ζ.re; linarith, rfl⟩, rfl⟩
          obtain ⟨y, hy, hye⟩ := hp.2.2.2.2.2.1 hbase
          rw [hps] at hy
          have hy_pos : 0 < y := by have : (0 : ℝ) < (1 : ℝ) * y := hy; linarith
          have hmem' : realPt y ∈ closure Side.left.physicalRay := hye ▸ hζ_eq ▸ hmem
          rw [closure_left_physicalRay] at hmem'
          rcases hmem' with ⟨t, ht, hte⟩ | hpole
          · have ht0 : t ≤ 0 := ht
            have : t = y := Complex.ofReal_injective (OnePoint.coe_injective hte); linarith
          · exact OnePoint.coe_ne_infty _ hpole
        have hge : -(max (-a1) 1) ≤ ζ.re := by
          by_contra hlt; push_neg at hlt
          exact ha1 ζ.re (by linarith [le_max_left (-a1) 1]) (hζ_eq ▸ hmem)
        exact ⟨ζ.re, ⟨hge, hle0⟩, hζ_eq.symm⟩
  obtain ⟨M₁, hM₁, hpre1⟩ := hpre_bound p₁ x₁ q₁ hp₁ hp₁s hq₁ hq₁e
  obtain ⟨M₂, hM₂, hpre2⟩ := hpre_bound p₂ x₂ q₂ hp₂ hp₂s hq₂ hq₂e
  -- Explicitly measurable `GoodSet` on `Curve`!
  set cutP : Curve → Curve := fun y => y.through K_cut
  have hcutPm : Measurable cutP := N6_1C.measurable_through hK_c.isClosed
  have hft_m : Measurable (fun y : Curve => y.firstTime K_cut) := N37_3.measurable_firstTime hK_c.isClosed
  have hpart_tail_m : Measurable (fun y : Curve => y.part (y.firstTime K_cut) 1) :=
    N17_2Step.measurable_part hft_m measurable_const
  have hclL_comp : IsCompact (closure Side.left.physicalRay) := isClosed_closure.isCompact
  set GoodSet : Set Curve := {y : Curve | 0 < y.firstTime K_cut ∧ y.firstTime K_cut < 1 ∧
    Disjoint (y.part (y.firstTime K_cut) 1).trace (closure Side.left.physicalRay)}
  have hGoodm : MeasurableSet GoodSet :=
    (measurableSet_lt measurable_const hft_m).inter
      ((measurableSet_lt hft_m measurable_const).inter
        (hpart_tail_m (N4_1.measurableSet_disjoint_trace hclL_comp)))
  -- Regular conditional kernels `κ₁, κ₂` of `μ₁, μ₂` given `π`!
  set μ_cut₁ := μ₁.map cutP
  set μ_cut₂ := μ₂.map cutP
  haveI : IsProbabilityMeasure μ_cut₁ := (Measure.isProbabilityMeasure_map_iff hcutPm.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure μ_cut₂ := (Measure.isProbabilityMeasure_map_iff hcutPm.aemeasurable).2 inferInstance
  set κ₁ := (μ₁.map (fun y => (cutP y, y))).condKernel
  set κ₂ := (μ₂.map (fun y => (cutP y, y))).condKernel
  have hpair_apply : ∀ (μ : Measure Curve) (f : Curve → Curve) (hf : Measurable f)
      {S : Set (Curve × Curve)} (hS : MeasurableSet S),
      (μ.map (fun y => (f y, y))) S = μ ((fun y => (f y, y)) ⁻¹' S) := fun μ f hf _ hS =>
    Measure.map_apply (hf.prodMk measurable_id) hS
  have hfst_pair : ∀ (μ : Measure Curve) (f : Curve → Curve) (hf : Measurable f),
      (μ.map (fun y => (f y, y))).fst = μ.map f := fun μ f hf => by
    ext A hA
    rw [Measure.fst_apply hA,
      show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Curve) from by ext ⟨x, y⟩; simp,
      hpair_apply μ f hf (hA.prod MeasurableSet.univ), Measure.map_apply hf hA]
    congr 1; ext y; simp
  have hdis_pair : ∀ (μ : Measure Curve) [IsProbabilityMeasure μ] (f : Curve → Curve) (hf : Measurable f),
      μ.map (fun y => (f y, y)) = (μ.map f) ⊗ₘ (μ.map (fun y => (f y, y))).condKernel := by
    intro μ _ f hf
    haveI : IsProbabilityMeasure (μ.map (fun y => (f y, y))) :=
      (Measure.isProbabilityMeasure_map_iff (hf.prodMk measurable_id).aemeasurable).2 inferInstance
    have h := ((μ.map (fun y => (f y, y))).disintegrate (μ.map (fun y => (f y, y))).condKernel).symm
    rwa [hfst_pair μ f hf] at h
  -- Define `J := μ_cut₁.bind (fun γ => (κ₁ γ).prod (κ₂ γ))`!
  set J : Measure (Curve × Curve) := μ_cut₁.bind (fun γ => (κ₁ γ).prod (κ₂ γ))
  have hm_prod : Measurable (fun γ : Curve => (κ₁ γ).prod (κ₂ γ)) := by
    have : (fun γ : Curve => (κ₁ γ).prod (κ₂ γ)) = fun γ => (κ₁.prod κ₂) γ := by
      funext γ; exact (Kernel.prod_apply κ₁ κ₂ γ).symm
    rw [this]; exact (κ₁.prod κ₂).measurable
  haveI : IsProbabilityMeasure J := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hm_prod.aemeasurable]
    have h1 : ∀ γ, ((κ₁ γ).prod (κ₂ γ)) univ = 1 := fun γ => measure_univ
    simp [h1]
  have hJ_fst : J.map Prod.fst ≪ μ₁ := by
    have heq : J.map Prod.fst = μ₁ := by
      ext A hA
      rw [Measure.map_apply measurable_fst hA, Measure.bind_apply (measurable_fst hA) hm_prod.aemeasurable]
      have h1 : ∀ γ, ((κ₁ γ).prod (κ₂ γ)) (Prod.fst ⁻¹' A) = κ₁ γ A := fun γ => by
        rw [show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Curve) from by ext ⟨x, y⟩; simp,
          Measure.prod_prod, measure_univ, mul_one]
      simp_rw [h1]
      have hcomp := hdis_pair μ₁ cutP hcutPm
      have h2 := congrArg (fun m : Measure (Curve × Curve) => m (univ ×ˢ A)) hcomp
      rw [hpair_apply μ₁ cutP hcutPm (MeasurableSet.univ.prod hA),
        Measure.compProd_apply_prod MeasurableSet.univ hA, Measure.restrict_univ] at h2
      simpa [preimage] using h2.symm
    rw [heq]
  have hJ_snd : J.map Prod.snd ≪ μ₂ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply measurable_snd hA, Measure.bind_apply (measurable_snd hA) hm_prod.aemeasurable]
    have h1 : ∀ γ, ((κ₁ γ).prod (κ₂ γ)) (Prod.snd ⁻¹' A) = κ₂ γ A := fun γ => by
      rw [show Prod.snd ⁻¹' A = (univ : Set Curve) ×ˢ A from by ext ⟨x, y⟩; simp,
        Measure.prod_prod, measure_univ, one_mul]
    simp_rw [h1]
    have hcomp := hdis_pair μ₂ cutP hcutPm
    have h2 := congrArg (fun m : Measure (Curve × Curve) => m (univ ×ˢ A)) hcomp
    rw [hpair_apply μ₂ cutP hcutPm (MeasurableSet.univ.prod hA),
      Measure.compProd_apply_prod MeasurableSet.univ hA, Measure.restrict_univ] at h2
    have hzero2 : ∫⁻ γ, κ₂ γ A ∂μ_cut₂ = 0 := by rw [← h2]; simpa [preimage] using h0
    rw [lintegral_eq_zero_iff (κ₂.measurable_coe hA)] at hzero2
    exact (lintegral_eq_zero_iff (κ₂.measurable_coe hA)).2 (hEquiv.1.ae_le hzero2)
  -- Helper proving `∀ᵐ γ ∂(μi.map cutP), 0 < κi γ (GoodSet ∩ {y | cutP y = γ})` for either pocket!
  have hpos_fib_one : ∀ (p : Pocket) (x : Curve) (hx : x.Simple ∧ halfChord x)
      (hp : p.ofChord x) (hps : p.side = .right) (hpf : p.first = 0)
      (q : ℝ) (hq : 0 < q) (hqe : p.exit = realPt q)
      (v : Word) (hv_leg : v.legal)
      (K_e : Set Sph) (hKe_c : IsCompact K_e) (h0Ke : pt 0 ∉ K_e) (hpKe : pole ∉ K_e)
      (hKe_r : (K_e ∩ realPt '' univ).Finite) (hKe_cl : K_e ⊆ closure half)
      (hhit : ∀ᵐ c ∂chordal k v, ¬ Disjoint c.trace K_e)
      (hKe_img : p.chart '' K_e = K_cut)
      (hthru : ∀ y : Curve, y.trace ⊆ closure half → (y.map p.chart).through K_cut = (y.through K_e).map p.chart)
      (hafter : ∀ y : Curve, y.trace ⊆ closure half → y.start ≠ y.finish →
        (y.map p.chart).after ((y.map p.chart).through K_cut) = (y.after (y.through K_e)).map p.chart)
      (M : ℝ) (hM : 0 < M)
      (hpre : ∀ z ∈ closure half, p.chart z ∈ closure Side.left.physicalRay → z ∈ realPt '' Icc (-M) 0)
      (κi : Kernel Curve Curve) [IsMarkovKernel κi]
      (hpairi : (inChart p.chart (chordal k v)).map (fun y => (cutP y, y)) =
        ((inChart p.chart (chordal k v)).map cutP) ⊗ₘ κi),
      ∀ᵐ γ ∂(inChart p.chart (chordal k v)).map cutP, 0 < κi γ (GoodSet ∩ {y : Curve | cutP y = γ}) := by
    intro p x hx hp hps hpf q hq hqe v hv_leg K_e hKe_c h0Ke hpKe hKe_r hKe_cl hhit hKe_img
      hthru hafter M hM hpre κi _ hpairi
    let μi := inChart p.chart (chordal k v)
    haveI : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hv_leg.1
    have hae_p : AEMeasurable (fun y : Curve => y.map p.chart) (chordal k v) :=
      N14_1.aemeasurable_map_chordal hk.1 hv_leg.1 hp.2.2.2.2.1.1.1.2
    haveI : IsProbabilityMeasure μi := (Measure.isProbabilityMeasure_map_iff hae_p).2 inferInstance
    haveI : IsProbabilityMeasure (μi.map cutP) := (Measure.isProbabilityMeasure_map_iff hcutPm.aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure (μi.map (fun y => (cutP y, y))) :=
      (Measure.isProbabilityMeasure_map_iff (hcutPm.prodMk measurable_id).aemeasurable).2 inferInstance
    set S₀ := N4_6ClosedHit.closedHit K_e
    have hS₀ : S₀.Valid := N4_6ClosedHit.closedHit_valid hKe_c.isClosed
    haveI : IsProbabilityMeasure ((chordal k v).map (fun c => (S₀.cut c, c))) :=
      (Measure.isProbabilityMeasure_map_iff (hS₀.2.1.prodMk measurable_id).aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure ((chordal k v).map S₀.cut) :=
      (Measure.isProbabilityMeasure_map_iff hS₀.2.1.aemeasurable).2 inferInstance
    set κ₀ := ((chordal k v).map (fun c => (S₀.cut c, c))).condKernel
    have hpair₀ : (chordal k v).map (fun c => (S₀.cut c, c)) = ((chordal k v).map S₀.cut) ⊗ₘ κ₀ :=
      hdis_pair (chordal k v) S₀.cut hS₀.2.1
    have hpos0 := pos_avoid_after_cut hk hv_leg hKe_c h0Ke hpKe hKe_r hhit M hM κ₀ hpair₀
    set fp := hae_p.mk (fun c : Curve => c.map p.chart)
    have hfpm : Measurable fp := hae_p.measurable_mk
    have hfp_ae : ∀ᵐ c ∂chordal k v, c.map p.chart = fp c := hae_p.ae_eq_mk
    have hcut_ae : ∀ᵐ c ∂chordal k v, cutP (fp c) = (S₀.cut c).map p.chart := by
      filter_upwards [hfp_ae, N3_2.ae_trace hk.1 hv_leg.1] with c hfc htr
      rw [← hfc]; exact hthru c htr
    have hae_s : AEMeasurable (fun γ₀ : Curve => γ₀.map p.chart) ((chordal k v).map S₀.cut) :=
      N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp.2.2.2.2.1.1.1.2
        ((ae_map_iff (N6_1C.measurable_through hKe_c.isClosed).aemeasurable
          ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)).2
          ((N3_2.ae_trace hk.1 hv_leg.1).mono fun c hc =>
            (N4_1.trace_through_subset c K_e).trans (by
              rintro _ ⟨t, ht, rfl⟩; exact hc ⟨t, ⟨ht.1, ht.2.trans (N4_1.firstTime_mem c K_e).2⟩, rfl⟩)))
    set gp := hae_s.mk (fun γ₀ : Curve => γ₀.map p.chart)
    have hgpm : Measurable gp := hae_s.measurable_mk
    have hgp_ae : ∀ᵐ γ₀ ∂(chordal k v).map S₀.cut, γ₀.map p.chart = gp γ₀ := hae_s.ae_eq_mk
    have hμ_cut_eq : μi.map cutP = ((chordal k v).map S₀.cut).map gp := by
      unfold μi inChart
      rw [Measure.map_congr hfp_ae, Measure.map_map hcutPm hfpm,
        show cutP ∘ fp = fun x => cutP (fp x) from rfl, Measure.map_congr hcut_ae,
        ← Measure.map_congr hgp_ae]
      exact (AEMeasurable.map_map_of_aemeasurable hae_s (N6_1C.measurable_through hKe_c.isClosed).aemeasurable).symm
    have hG_sub : ∀ c : Curve, c.Simple → halfChord c → (S₀.cut c).finish ∈ half →
        Disjoint (S₀.tail c).trace (realPt '' Icc (-M) 0) → c.map p.chart ∈ GoodSet := by
      intro c hsimp hch hfh hdisj
      have htr : c.trace ⊆ closure half := hch.2.2
      have hp_ent : p.chart (pt 0) = pt 0 := hp.2.2.2.2.1.1.2.1.trans (hpf.symm ▸ hx.2.1)
      have hfin_Ke : (S₀.cut c).finish ∈ K_e := by
        by_cases hh : ¬ Disjoint c.trace K_e
        · change (c.through K_e).finish ∈ K_e; rw [Curve.through, N1_1J.part_finish]
          exact N4_6ClosedHit.first_hits hKe_c.isClosed hh
        · exfalso; rw [not_not] at hh
          have : S₀.cut c = c := through_of_disjoint hh
          rw [this, hch.2.1] at hfh; obtain ⟨z, -, hz⟩ := hfh; exact OnePoint.coe_ne_infty z hz
      have hhit_m : ¬ Disjoint (c.map p.chart).trace K_cut := by
        rw [trace_map_of_continuousOn isClosed_closure.isCompact htr hp.2.2.2.2.1.1.1.2, ← hKe_img]
        exact Set.not_disjoint_iff.2 ⟨p.chart (S₀.cut c).finish,
          mem_image_of_mem _ (by change (c.through K_e).finish ∈ c.trace; rw [Curve.through, N1_1J.part_finish]; exact N9_8.run_mem_trace c _),
          mem_image_of_mem _ hfin_Ke⟩
      have hft_mem := N4_1.firstTime_mem (c.map p.chart) K_cut
      refine ⟨lt_of_le_of_ne hft_mem.1 (fun h0 => ?_), lt_of_le_of_ne hft_mem.2 (fun h1 => ?_), ?_⟩
      · have hrun0 : (c.map p.chart).run 0 = pt 0 :=
          (start_map isClosed_closure.isCompact htr hp.2.2.2.2.1.1.1.2).trans (hch.1.symm ▸ hp_ent)
        have h0K : pt 0 ∈ K_cut := by rw [← hrun0, h0]; exact N4_6ClosedHit.first_hits hK_c.isClosed hhit_m
        rw [← hKe_img] at h0K; obtain ⟨w0, hw0, hwe⟩ := h0K
        exact h0Ke ((hp.2.2.2.2.1.2 (hKe_cl hw0) N6_6.pt_zero_mem_closure_half (hwe.trans hp_ent.symm)) ▸ hw0)
      · have hrun1 : (c.map p.chart).run 1 = realPt q :=
          (finish_map isClosed_closure.isCompact htr hp.2.2.2.2.1.1.1.2).trans (hch.2.1.symm ▸ hqe)
        have h1K : realPt q ∈ K_cut := by rw [← hrun1, ← h1]; exact N4_6ClosedHit.first_hits hK_c.isClosed hhit_m
        rw [← hKe_img] at h1K; obtain ⟨w0, hw0, hwe⟩ := h1K
        exact hpKe ((hp.2.2.2.2.1.2 (hKe_cl hw0) N4_5.pole_mem_closure_half (hwe.trans (show p.chart pole = realPt q from hqe).symm)) ▸ hw0)
      · have hne_c : c.start ≠ c.finish := by rw [hch.1, hch.2.1]; exact OnePoint.coe_ne_infty 0
        have hne_m : (c.map p.chart).start ≠ (c.map p.chart).finish := by
          rw [start_map isClosed_closure.isCompact htr hp.2.2.2.2.1.1.1.2,
            finish_map isClosed_closure.isCompact htr hp.2.2.2.2.1.1.1.2, hch.1, hch.2.1, hp_ent,
            show p.chart pole = realPt q from hqe]
          intro h; exact hq.ne' (Complex.ofReal_injective (OnePoint.coe_injective h.symm))
        have hpart_eq : (c.map p.chart).part ((c.map p.chart).firstTime K_cut) 1 =
            (c.map p.chart).after ((c.map p.chart).through K_cut) :=
          (N1_1.after_part _ hft_mem (N1_1.Lc_pos_of_ne hne_m)).symm
        rw [hpart_eq, hafter c htr hne_c]
        have htr_tail : (S₀.tail c).trace ⊆ closure half := by
          have h1 : S₀.tail c = c.part (c.firstTime K_e) 1 :=
            N1_1.after_part c (N4_1.firstTime_mem c K_e) (N1_1.Lc_pos_of_ne hne_c)
          rw [h1, N15_1.trace_part c (N4_1.firstTime_mem c K_e).1 (N4_1.firstTime_mem c K_e).2 le_rfl]
          rintro _ ⟨t, ht, rfl⟩; exact htr ⟨t, ⟨(N4_1.firstTime_mem c K_e).1.trans ht.1, ht.2⟩, rfl⟩
        change Disjoint ((S₀.tail c).map p.chart).trace (closure Side.left.physicalRay)
        rw [trace_map_of_continuousOn isClosed_closure.isCompact htr_tail hp.2.2.2.2.1.1.1.2, Set.disjoint_left]
        rintro _ ⟨w0, hw0, rfl⟩ hmemL
        exact Set.disjoint_left.1 hdisj hw0 (hpre w0 (htr_tail hw0) hmemL)
    have hκ_diag : ∀ᵐ γ ∂μi.map cutP, ∀ᵐ y ∂κi γ, cutP y = γ := by
      haveI : IsProbabilityMeasure (μi.map (fun y => (cutP y, y))) :=
        (Measure.isProbabilityMeasure_map_iff (hcutPm.prodMk measurable_id).aemeasurable).2 inferInstance
      have hBad : (μi.map (fun y => (cutP y, y))) {p : Curve × Curve | cutP p.2 ≠ p.1} = 0 := by
        have hm_eq : MeasurableSet {p : Curve × Curve | cutP p.2 ≠ p.1} :=
          (measurableSet_eq_fun (hcutPm.comp measurable_snd) measurable_fst).compl
        rw [hpair_apply μi cutP hcutPm hm_eq]
        have : (fun y => (cutP y, y)) ⁻¹' {p : Curve × Curve | cutP p.2 ≠ p.1} = ∅ := by ext y; simp
        rw [this, measure_empty]
      have hae : ∀ᵐ p ∂(μi.map cutP) ⊗ₘ κi, cutP p.2 = p.1 := by
        rw [← hpairi]
        exact (measure_eq_zero_iff_ae_notMem.1 hBad).mono fun _ hp => not_not.1 hp
      exact (Measure.ae_compProd_iff (p := fun p : Curve × Curve => cutP p.2 = p.1)
        (measurableSet_eq_fun (hcutPm.comp measurable_snd) measurable_fst)).1 hae
    set Z : Set Curve := {γ : Curve | κi γ GoodSet = 0}
    have hZm : MeasurableSet Z := measurableSet_eq_fun (κi.measurable_coe hGoodm) measurable_const
    have hZ_zero : (μi.map cutP) Z = 0 := by
      by_contra hposZ
      have hZ_pos : 0 < (μi.map cutP) Z := pos_iff_ne_zero.2 hposZ
      have hzero_μi : μi {y : Curve | cutP y ∈ Z ∧ y ∈ GoodSet} = 0 := by
        have h2 := congrArg (fun m : Measure (Curve × Curve) => m (Z ×ˢ GoodSet)) hpairi
        rw [hpair_apply μi cutP hcutPm (hZm.prod hGoodm),
          Measure.compProd_apply_prod hZm hGoodm] at h2
        have hset : (fun y => (cutP y, y)) ⁻¹' (Z ×ˢ GoodSet) = {y | cutP y ∈ Z ∧ y ∈ GoodSet} := rfl
        rw [hset] at h2
        rw [h2, setLIntegral_eq_zero_iff hZm (κi.measurable_coe hGoodm)]
        exact Eventually.of_forall fun γ hγ => hγ
      have hZ0_pos : 0 < ((chordal k v).map S₀.cut) (gp ⁻¹' Z) := by
        rw [← Measure.map_apply hgpm hZm, ← hμ_cut_eq]; exact hZ_pos
      have hle_zero : (chordal k v) {c : Curve | S₀.cut c ∈ gp ⁻¹' Z ∧ c.Simple ∧ halfChord c ∧
          (S₀.cut c).finish ∈ half ∧ Disjoint (S₀.tail c).trace (realPt '' Icc (-M) 0)} = 0 := by
        have hsub_ae : ∀ᵐ c ∂chordal k v,
            (S₀.cut c ∈ gp ⁻¹' Z ∧ c.Simple ∧ halfChord c ∧ (S₀.cut c).finish ∈ half ∧
              Disjoint (S₀.tail c).trace (realPt '' Icc (-M) 0)) →
            fp c ∈ {y : Curve | cutP y ∈ Z ∧ y ∈ GoodSet} := by
          filter_upwards [hfp_ae, hcut_ae,
            ae_of_ae_map (N6_1C.measurable_through hKe_c.isClosed).aemeasurable hgp_ae]
            with c hfc hce hge ⟨hZ1, h1, h2, h3, h4⟩
          refine ⟨?_, ?_⟩
          · rw [hce, show (S₀.cut c).map p.chart = gp (S₀.cut c) from hge]; exact hZ1
          · rw [← hfc]; exact hG_sub c h1 h2 h3 h4
        have hpre0 : (chordal k v) (fp ⁻¹' {y : Curve | cutP y ∈ Z ∧ y ∈ GoodSet}) = 0 := by
          have hm_set : MeasurableSet {y : Curve | cutP y ∈ Z ∧ y ∈ GoodSet} := (hcutPm hZm).inter hGoodm
          rw [← Measure.map_apply hfpm hm_set, ← Measure.map_congr hfp_ae]
          exact hzero_μi
        exact measure_mono_null_ae hsub_ae hpre0
      -- On the other hand, `hpos0` + `compProd_fst_condKernel` makes the same event have positive measure!
      set A₀ : Set Curve := {c : Curve | 0 < c.firstTime K_e ∧ c.firstTime K_e < 1 ∧
        Disjoint (c.part (c.firstTime K_e) 1).trace (realPt '' Icc (-M) 0)}
      have hA₀m : MeasurableSet A₀ :=
        (measurableSet_lt measurable_const (N37_3.measurable_firstTime hKe_c.isClosed)).inter
          ((measurableSet_lt (N37_3.measurable_firstTime hKe_c.isClosed) measurable_const).inter
            ((N17_2Step.measurable_part (N37_3.measurable_firstTime hKe_c.isClosed) measurable_const)
              (N4_1.measurableSet_disjoint_trace (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)))))
      have hA₀_pos : ∀ᵐ γ₀ ∂(chordal k v).map S₀.cut, 0 < κ₀ γ₀ A₀ := by
        filter_upwards [hpos0] with γ₀ hγ₀
        refine hγ₀.trans_le (measure_mono fun c hc => ?_)
        obtain ⟨hsimp, hch, -, hfh, hdisj⟩ := hc
        have hne_c : c.start ≠ c.finish := by rw [hch.1, hch.2.1]; exact OnePoint.coe_ne_infty 0
        have hft_mem := N4_1.firstTime_mem c K_e
        have hhit_c : ¬ Disjoint c.trace K_e := by
          intro hnot; have : S₀.cut c = c := through_of_disjoint hnot
          rw [this, hch.2.1] at hfh; obtain ⟨z, -, hz⟩ := hfh; exact OnePoint.coe_ne_infty z hz
        have h0_lt : 0 < c.firstTime K_e := lt_of_le_of_ne hft_mem.1 (fun h0 => by
          have : pt 0 ∈ K_e := by rw [← hch.1]; show c.run 0 ∈ K_e; rw [h0]; exact N4_6ClosedHit.first_hits hKe_c.isClosed hhit_c
          exact h0Ke this)
        have h_lt1 : c.firstTime K_e < 1 := lt_of_le_of_ne hft_mem.2 (fun h1 => by
          have : pole ∈ K_e := by rw [← hch.2.1]; show c.run 1 ∈ K_e; rw [← h1]; exact N4_6ClosedHit.first_hits hKe_c.isClosed hhit_c
          exact hpKe this)
        have htail_eq : S₀.tail c = c.part (c.firstTime K_e) 1 :=
          N1_1.after_part c hft_mem (N1_1.Lc_pos_of_ne hne_c)
        exact ⟨h0_lt, h_lt1, htail_eq ▸ hdisj⟩
      have hpos_int : 0 < ∫⁻ γ₀ in gp ⁻¹' Z, κ₀ γ₀ A₀ ∂((chordal k v).map S₀.cut) := by
        rw [pos_iff_ne_zero]; intro hzero_i
        have hmeas_int : AEMeasurable (fun γ₀ => κ₀ γ₀ A₀) (((chordal k v).map S₀.cut).restrict (gp ⁻¹' Z)) :=
          (κ₀.measurable_coe hA₀m).aemeasurable
        rw [lintegral_eq_zero_iff' hmeas_int] at hzero_i
        have hfalse : ∀ᵐ γ₀ ∂((chordal k v).map S₀.cut).restrict (gp ⁻¹' Z), False := by
          filter_upwards [hzero_i, ae_restrict_of_ae hA₀_pos] with γ₀ h0 hpos
          exact hpos.ne' h0
        rw [ae_iff] at hfalse
        have : ((chordal k v).map S₀.cut) (gp ⁻¹' Z) = 0 := by simpa [Measure.restrict_apply_univ] using hfalse
        exact hZ0_pos.ne' this
      have hcomp0 : (chordal k v).map (fun c => (S₀.cut c, c)) = ((chordal k v).map S₀.cut) ⊗ₘ κ₀ :=
        hdis_pair (chordal k v) S₀.cut hS₀.2.1
      have h2 := congrArg (fun m : Measure (Curve × Curve) => m ((gp ⁻¹' Z) ×ˢ A₀)) hcomp0
      rw [hpair_apply (chordal k v) S₀.cut hS₀.2.1 ((hgpm hZm).prod hA₀m),
        Measure.compProd_apply_prod (hgpm hZm) hA₀m] at h2
      have hpos_ev : 0 < (chordal k v) {c | S₀.cut c ∈ gp ⁻¹' Z ∧ c ∈ A₀} := by
        have hset : (fun c => (S₀.cut c, c)) ⁻¹' ((gp ⁻¹' Z) ×ˢ A₀) = {c | S₀.cut c ∈ gp ⁻¹' Z ∧ c ∈ A₀} := rfl
        rw [← hset, h2]; exact hpos_int
      -- Almost every `c ∈ A₀` is simple, `halfChord`, `(S₀.cut c).finish ∈ half`, with `S₀.tail c = c.part (firstTime K_e) 1`!
      have hae_fin_half : ∀ᵐ c ∂chordal k v, (S₀.cut c).finish ∈ half := by
        have hae_mr : ∀ᵐ c ∂chordal k v, ∀ z ∈ K_e ∩ realPt '' univ, z ∉ c.trace := by
          rw [ae_ball_iff hKe_r.countable]
          rintro z ⟨hzK, ⟨x0, -, rfl⟩⟩
          have hx0 : x0 ≠ 0 := by rintro rfl; exact h0Ke hzK
          rcases lt_or_gt_of_ne hx0 with hlt | hgt
          · exact N5_3.ae_ordinary_word_polar hk' hv_leg (side := .left) (x := x0)
              (by show 0 < (-1 : ℝ) * x0; linarith)
          · exact N5_3.ae_ordinary_word_polar hk' hv_leg (side := .right) (x := x0)
              (by show 0 < (1 : ℝ) * x0; linarith)
        filter_upwards [hhit, N5_3.ae_legal_chord hk' hv_leg, hae_mr] with c hhc ⟨_, hch⟩ hmr
        have hfinE : (S₀.cut c).finish ∈ K_e := by
          change (c.through K_e).finish ∈ K_e; rw [Curve.through, N1_1J.part_finish]
          exact N4_6ClosedHit.first_hits hKe_c.isClosed hhc
        have hfin_tr : (S₀.cut c).finish ∈ c.trace := by
          change (c.through K_e).finish ∈ c.trace; rw [Curve.through, N1_1J.part_finish]
          exact N9_8.run_mem_trace c _
        cases hf : (S₀.cut c).finish using OnePoint.rec with
        | infty =>
          rw [hf] at hfinE
          exact (hpKe hfinE).elim
        | coe ζ =>
          rw [hf] at hfinE hfin_tr
          have hζ : 0 ≤ ζ.im := N1_1.mem_closure_half (hch.2.2 hfin_tr)
          rcases hζ.lt_or_eq with hpos | hzero
          · exact ⟨ζ, hpos, rfl⟩
          · exfalso
            have hzr : (ζ : Sph) = realPt ζ.re := congrArg pt (Complex.ext rfl (by simp [hzero]))
            rw [hzr] at hfinE hfin_tr
            exact hmr (realPt ζ.re) ⟨hfinE, ⟨ζ.re, mem_univ _, rfl⟩⟩ hfin_tr
      have hsub_ae2 : ∀ᵐ c ∂chordal k v, (S₀.cut c ∈ gp ⁻¹' Z ∧ c ∈ A₀) →
          (S₀.cut c ∈ gp ⁻¹' Z ∧ c.Simple ∧ halfChord c ∧ (S₀.cut c).finish ∈ half ∧
            Disjoint (S₀.tail c).trace (realPt '' Icc (-M) 0)) := by
        filter_upwards [N5_3.ae_legal_chord hk' hv_leg, hae_fin_half] with c ⟨hsimp, hch⟩ hfh ⟨hZ1, _, _, hdisj⟩
        have hne_c : c.start ≠ c.finish := by rw [hch.1, hch.2.1]; exact OnePoint.coe_ne_infty 0
        have htail_eq : S₀.tail c = c.part (c.firstTime K_e) 1 :=
          N1_1.after_part c (N4_1.firstTime_mem c K_e) (N1_1.Lc_pos_of_ne hne_c)
        exact ⟨hZ1, hsimp, hch, hfh, htail_eq.symm ▸ hdisj⟩
      exact hpos_ev.ne' (measure_mono_null_ae hsub_ae2 hle_zero)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ_zero, hκ_diag] with γ hγ hdiag
    have hpos_γ : 0 < κi γ GoodSet := pos_iff_ne_zero.2 hγ
    refine hpos_γ.trans_le (measure_mono_ae ?_)
    filter_upwards [hdiag] with y hy hG
    exact ⟨hG, hy⟩
  have hfib1 := hpos_fib_one p₁ x₁ hx₁ hp₁ hp₁s hp₁f q₁ hq₁ hq₁e v₁ hv₁_leg K₁ hK₁_c h0K₁ hpK₁ hK₁_r
    (by rintro _ ⟨t, ht, rfl⟩; obtain ⟨s, hs, hse⟩ := N6_3Nest.mem_arc_trace ⟨t, ht, rfl⟩; exact hse ▸ StrongMarkov.pt_mem_closure_half' (N6_3Nest.arcF_im_nonneg hr.le hs))
    hhit1 rfl hthru1 hafter1 M₁ hM₁ hpre1 κ₁ (hdis_pair μ₁ cutP hcutPm)
  have hfib2 := hEquiv.1.ae_le (hpos_fib_one p₂ x₂ hx₂ hp₂ hp₂s hp₂f q₂ hq₂ hq₂e v₂ hv₂_leg K₂ hK₂_c h0K₂ hpK₂ hK₂_r
    hK₂_cl hhit2 hK_cut_eq2 hthru2 hafter2 M₂ hM₂ hpre2 κ₂ (hdis_pair μ₂ cutP hcutPm))
  -- `J` puts strictly positive mass on `{(y₁, y₂) ∈ GoodSet ×ˢ GoodSet | π y₁ = π y₂}`, AND `p.1.Simple ∧ p.2.Simple` holds `J`-a.e.!
  set TargetM : Set (Curve × Curve) := (GoodSet ×ˢ GoodSet) ∩ {p : Curve × Curve | cutP p.1 = cutP p.2}
  have hTargetM : MeasurableSet TargetM :=
    (hGoodm.prod hGoodm).inter (measurableSet_eq_fun (hcutPm.comp measurable_fst) (hcutPm.comp measurable_snd))
  have hJ_TargetM_pos : 0 < J TargetM := by
    rw [Measure.bind_apply hTargetM hm_prod.aemeasurable]
    have hpos_ae : ∀ᵐ γ ∂μ_cut₁, 0 < ((κ₁ γ).prod (κ₂ γ)) TargetM := by
      filter_upwards [hfib1, hfib2] with γ h1 h2
      have hsub : (GoodSet ∩ {y : Curve | cutP y = γ}) ×ˢ (GoodSet ∩ {y : Curve | cutP y = γ}) ⊆ TargetM := by
        rintro ⟨y₁, y₂⟩ ⟨⟨hy1, he1⟩, ⟨hy2, he2⟩⟩
        exact ⟨⟨hy1, hy2⟩, he1.trans he2.symm⟩
      have hprod_pos : 0 < ((κ₁ γ).prod (κ₂ γ)) ((GoodSet ∩ {y : Curve | cutP y = γ}) ×ˢ (GoodSet ∩ {y : Curve | cutP y = γ})) := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_pos h1.ne' h2.ne'
      exact hprod_pos.trans_le (measure_mono hsub)
    rw [pos_iff_ne_zero]; intro hzero_i
    simp_rw [← Kernel.prod_apply] at hzero_i
    rw [lintegral_eq_zero_iff (Kernel.measurable_coe (κ₁.prod κ₂) hTargetM)] at hzero_i
    have hfalse : ∀ᵐ γ ∂μ_cut₁, False := by
      filter_upwards [hzero_i, hpos_ae] with γ h0 hp
      exact hp.ne' (by simpa only [Kernel.prod_apply, Pi.zero_apply] using h0)
    rw [ae_iff] at hfalse
    have : μ_cut₁ univ = 0 := by simpa using hfalse
    rw [measure_univ] at this; exact one_ne_zero this
  -- Since `J.map Prod.fst ≪ μ₁` and `J.map Prod.snd ≪ μ₂`, `p.1.Simple ∧ p.2.Simple` holds `J`-a.e.!
  have hJ_simp : ∀ᵐ p ∂J, p.1.Simple ∧ p.2.Simple := by
    have hsimp1 : ∀ᵐ y ∂μ₁, y.Simple := by
      unfold μ₁ inChart
      exact (ae_map_iff hae_p1 N4_5I.measurableSet_simple).2
        (by filter_upwards [N5_3.ae_legal_chord hk' hv₁_leg, N3_2.ae_trace hk.1 hv₁_leg.1] with c ⟨hs, _⟩ htr
            exact simple_map isClosed_closure.isCompact htr hp₁.2.2.2.2.1.1.1.2 hp₁.2.2.2.2.1.2 hs)
    have hsimp2 : ∀ᵐ y ∂μ₂, y.Simple := by
      unfold μ₂ inChart
      exact (ae_map_iff hae_p2 N4_5I.measurableSet_simple).2
        (by filter_upwards [N5_3.ae_legal_chord hk' hv₂_leg, N3_2.ae_trace hk.1 hv₂_leg.1] with c ⟨hs, _⟩ htr
            exact simple_map isClosed_closure.isCompact htr hp₂.2.2.2.2.1.1.1.2 hp₂.2.2.2.2.1.2 hs)
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hJ_fst.ae_le hsimp1),
      ae_of_ae_map measurable_snd.aemeasurable (hJ_snd.ae_le hsimp2)] with p h1 h2
    exact ⟨h1, h2⟩
  have hJ_pos : 0 < J {p : Curve × Curve | p.1.Simple ∧ p.2.Simple ∧
      ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < 1 ∧ 0 < a₂ ∧ a₂ < 1 ∧
        p.1.part 0 a₁ = p.2.part 0 a₂ ∧
        Disjoint ((p.1.part a₁ 1).trace ∪ (p.2.part a₂ 1).trace) (closure Side.left.physicalRay)} := by
    refine hJ_TargetM_pos.trans_le (measure_mono_ae ?_)
    filter_upwards [hJ_simp] with p ⟨hs1, hs2⟩ ⟨⟨⟨h01, h11, hd1⟩, ⟨h02, h12, hd2⟩⟩, hcutPeq⟩
    exact ⟨hs1, hs2, p.1.firstTime K_cut, p.2.firstTime K_cut, h01, h11, h02, h12, hcutPeq,
      Set.disjoint_union_left.2 ⟨hd1, hd2⟩⟩
  exact ⟨J, inferInstance, hJ_fst, hJ_snd, hJ_pos⟩

/-! ### Terminal-pocket positive-probability coupling (via circle inversion `mirror ∘ exchange`) -/

/-- The circle-inversion involution `c ↦ (changeEnds c).map mirror`, which reverses time,
swaps `pt 0 ↔ pole`, and preserves `closure (.left.physicalRay)` and `.right.physicalRay`. -/
def invertEnds (c : Curve) : Curve := (changeEnds c).map mirror

theorem measurable_invertEnds : Measurable invertEnds :=
  (N17_2Chart.continuous_mapCurve N1_1.iso_mirror.continuous).measurable.comp N17_2Rev.measurable_changeEnds

theorem invertEnds_invertEnds (c : Curve) : invertEnds (invertEnds c) = c := by
  unfold invertEnds
  rw [changeEnds_mirror, map_mirror_mirror, changeEnds_changeEnds]

/-- **Terminal-pocket coupling**: given simple half-chords `x₁, x₂` agreeing on a terminal arc and
terminal right pockets `q₁, q₂` with `qᵢ.last = 1`, `qᵢ.entry = realPt rᵢ` (`rᵢ > 0`), and `w`
having at most one nonzero right mark, there is a probability measure `J` on `Curve × Curve` whose
marginals are `≪ inChart q₁.chart (chordal k v₁)` and `≪ inChart q₂.chart (chordal k v₂)`, giving
strictly positive probability to pairs `(y₁, y₂)` agreeing on a nontrivial terminal arc whose
prefixes avoid `closure (.left.physicalRay)`. -/
theorem terminal_pocket_couple {k a : ℝ} (hk : flowing k) (ha0 : 0 < a) (ha2 : a < 2)
    {w : Word} (hw : w.legal) (hat : w.atMostOne)
    {x₁ x₂ : Curve} (hx₁ : x₁.Simple ∧ halfChord x₁) (hx₂ : x₂.Simple ∧ halfChord x₂)
    {u₁ v₁_t : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hv₁_t : v₁_t ∈ Ioo (0 : ℝ) 1)
    (hagree : x₁.part u₁ 1 = x₂.part v₁_t 1)
    {p₁ p₂ : Pocket} (hp₁ : p₁.ofChord x₁) (hp₁s : p₁.side = .right) (hp₁l : p₁.last = 1)
    (hp₂ : p₂.ofChord x₂) (hp₂s : p₂.side = .right) (hp₂l : p₂.last = 1)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁e : p₁.entry = realPt r₁)
    (hr₂ : 0 < r₂) (hr₂e : p₂.entry = realPt r₂)
    {v₁ v₂ : Word} (hv₁_leg : v₁.legal) (hv₁_read : p₁.readsWord w v₁ (a - 2))
    (hv₂_leg : v₂.legal) (hv₂_read : p₂.readsWord w v₂ (a - 2))
    (h32 : Input3_2) (hrect : InputRect k) (hOne : InputOneSided k) :
    ∃ J : Measure (Curve × Curve), IsProbabilityMeasure J ∧
      J.map Prod.fst ≪ inChart p₁.chart (chordal k v₁) ∧
      J.map Prod.snd ≪ inChart p₂.chart (chordal k v₂) ∧
      0 < J {p : Curve × Curve | p.1.Simple ∧ p.2.Simple ∧
        ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ b₁ < 1 ∧ 0 < b₂ ∧ b₂ < 1 ∧
          p.1.part b₁ 1 = p.2.part b₂ 1 ∧
          Disjoint ((p.1.part 0 b₁).trace ∪ (p.2.part 0 b₂).trace) (closure Side.left.physicalRay)} := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  -- Apply `invertEnds` to `x₁, x₂` and `p₁, p₂`!
  -- Under `invertEnds`:
  -- 1. `xᵢ' := invertEnds xᵢ` is a simple half-chord; `x₁'` and `x₂'` agree on a nontrivial initial arc!
  -- 2. `pᵢ' := mirror (exchange pᵢ)` is an initial right pocket of `xᵢ'` with `pᵢ'.first = 0` and `pᵢ'.exit = realPt (rᵢ⁻¹)` (`rᵢ⁻¹ > 0`)!
  -- 3. `w' := w.check.swap` is legal, and `vᵢ' := vᵢ.check.swap` is legal and reads `w'` on `pᵢ'` with holder weight `a - 2`!
  -- 4. By `firstCase_direct` (since `vᵢ` has `atMostOne` on `.right` and constant `a - 2` on `.left`!) + `N15_3.chordal_swap`,
  --    `(inChart pᵢ.chart (chordal k vᵢ)).map invertEnds` is EQUIVALENT to `inChart pᵢ'.chart (chordal k vᵢ')`!
  -- 5. Apply `initial_pocket_couple` to `(x₁', x₂', p₁', p₂', v₁', v₂')` to get `J'`, and pull back via `J := J'.map (fun p => (invertEnds p.1, invertEnds p.2))`!
  have hinv_simple : ∀ {c : Curve}, c.Simple → (invertEnds c).Simple := fun hs =>
    simple_map_mirror (N6_6Pocket.simple_changeEnds hs)
  have hinv_hc : ∀ {c : Curve}, halfChord c → halfChord (invertEnds c) := fun hc =>
    halfChord_map_mirror (halfChord_changeEnds hc)
  have hinv_trace : ∀ c : Curve, (invertEnds c).trace = (mirror ∘ exchange) '' c.trace := fun c => by
    unfold invertEnds
    rw [trace_map_mirror, N6_6Pocket.trace_changeEnds, image_comp]
  have hinv_left_ray : (mirror ∘ exchange) '' closure Side.left.physicalRay = closure Side.left.physicalRay := by
    ext z; simp only [mem_image, Function.comp_apply, closure_left_physicalRay]
    constructor
    · rintro ⟨w0, ⟨t, ht, rfl⟩ | rfl, rfl⟩
      · by_cases ht0 : t = 0
        · rw [ht0]; right; show mirror (exchange (pt 0)) = pole; rw [N7_1C.exchange_zero, N1_1.mirror_pole]
        · left; refine ⟨t⁻¹, show t⁻¹ ≤ 0 from inv_nonpos.2 ht, ?_⟩
          rw [exchange_realPt ht0, mirror_realPt, neg_neg]
      · left; refine ⟨0, show (0 : ℝ) ≤ 0 from le_rfl, ?_⟩
        show realPt 0 = mirror (exchange pole)
        rw [N7_1C.exchange_pole, N1_1.mirror_pt]; simp [realPt]
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · by_cases ht0 : t = 0
        · refine ⟨pole, Or.inr rfl, ?_⟩; rw [ht0]; show mirror (exchange pole) = realPt 0
          rw [N7_1C.exchange_pole, N1_1.mirror_pt]; simp [realPt]
        · refine ⟨realPt t⁻¹, Or.inl ⟨t⁻¹, show t⁻¹ ≤ 0 from inv_nonpos.2 ht, rfl⟩, ?_⟩
          rw [exchange_realPt (inv_ne_zero ht0), mirror_realPt, neg_neg, inv_inv]
      · refine ⟨pt 0, Or.inl ⟨0, show (0 : ℝ) ≤ 0 from le_rfl, rfl⟩, ?_⟩
        show mirror (exchange (pt 0)) = pole; rw [N7_1C.exchange_zero, N1_1.mirror_pole]
  -- Initial agreement of `invertEnds x₁` and `invertEnds x₂` from terminal agreement `x₁.part u₁ 1 = x₂.part v₁_t 1`:
  have hinit_agree : ∃ u₀' v₀' : ℝ, u₀' ∈ Ioo (0 : ℝ) 1 ∧ v₀' ∈ Ioo (0 : ℝ) 1 ∧
      (invertEnds x₁).part 0 u₀' = (invertEnds x₂).part 0 v₀' := by
    -- `x₁.run u₁ = x₂.run v₁_t` lies in `x₁.trace ∩ x₂.trace` strictly between `pt 0` and `pole`;
    -- its image `z₀ := mirror (exchange (x₁.run u₁))` lies in `(invertEnds x₁).trace ∩ (invertEnds x₂).trace`
    -- at unique times `u₀', v₀' ∈ (0, 1)`, and the prefixes up to `z₀` have the exact same trace `(mirror ∘ exchange) '' (x₁.part u₁ 1).trace`!
    have hpt_eq : x₁.run u₁ = x₂.run v₁_t := by
      have h1 := N1_1J.part_start x₁ u₁ 1
      have h2 := N1_1J.part_start x₂ v₁_t 1
      rw [← h1, hagree, h2]
    set z₀ := mirror (exchange (x₁.run u₁))
    have hz0_1 : z₀ ∈ (invertEnds x₁).trace := hinv_trace x₁ ▸ ⟨x₁.run u₁, ⟨u₁, Ioo_subset_Icc_self hu₁, rfl⟩, rfl⟩
    have hz0_2 : z₀ ∈ (invertEnds x₂).trace := hinv_trace x₂ ▸ ⟨x₂.run v₁_t, ⟨v₁_t, Ioo_subset_Icc_self hv₁_t, rfl⟩, hpt_eq ▸ rfl⟩
    obtain ⟨u₀', hu₀'_I, hu₀'_eq⟩ := hz0_1
    obtain ⟨v₀', hv₀'_I, hv₀'_eq⟩ := hz0_2
    have hme_inj : Function.Injective (mirror ∘ exchange) :=
      mirror_injective.comp N7_1C.exchange_injective
    have hu₀'_open : u₀' ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hu₀'_I.1 (fun h0 => ?_), lt_of_le_of_ne hu₀'_I.2 (fun h1 => ?_)⟩
      · have heq0 : z₀ = pt 0 := hu₀'_eq.symm.trans (h0 ▸ (hinv_hc hx₁.2).1)
        have : x₁.run u₁ = pole := hme_inj (heq0.trans (by show pt 0 = mirror (exchange pole); rw [N7_1C.exchange_pole, N1_1.mirror_pt]; simp))
        exact hu₁.2.ne (hx₁.1 (Ioo_subset_Icc_self hu₁) unitInterval.one_mem (this.trans hx₁.2.2.1.symm))
      · have heq1 : z₀ = pole := hu₀'_eq.symm.trans (h1 ▸ (hinv_hc hx₁.2).2.1)
        have : x₁.run u₁ = pt 0 := hme_inj (heq1.trans (by show pole = mirror (exchange (pt 0)); rw [N7_1C.exchange_zero, N1_1.mirror_pole]))
        exact hu₁.1.ne' (hx₁.1 (Ioo_subset_Icc_self hu₁) unitInterval.zero_mem (this.trans hx₁.2.1.symm))
    have hv₀'_open : v₀' ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hv₀'_I.1 (fun h0 => ?_), lt_of_le_of_ne hv₀'_I.2 (fun h1 => ?_)⟩
      · have heq0 : z₀ = pt 0 := hv₀'_eq.symm.trans (h0 ▸ (hinv_hc hx₂.2).1)
        have hz0' : z₀ = mirror (exchange (x₂.run v₁_t)) := by dsimp [z₀]; rw [hpt_eq]
        have : x₂.run v₁_t = pole := hme_inj (hz0'.symm.trans (heq0.trans (by show pt 0 = mirror (exchange pole); rw [N7_1C.exchange_pole, N1_1.mirror_pt]; simp)))
        exact hv₁_t.2.ne (hx₂.1 (Ioo_subset_Icc_self hv₁_t) unitInterval.one_mem (this.trans hx₂.2.2.1.symm))
      · have heq1 : z₀ = pole := hv₀'_eq.symm.trans (h1 ▸ (hinv_hc hx₂.2).2.1)
        have hz0' : z₀ = mirror (exchange (x₂.run v₁_t)) := by dsimp [z₀]; rw [hpt_eq]
        have : x₂.run v₁_t = pt 0 := hme_inj (hz0'.symm.trans (heq1.trans (by show pole = mirror (exchange (pt 0)); rw [N7_1C.exchange_zero, N1_1.mirror_pole])))
        exact hv₁_t.1.ne' (hx₂.1 (Ioo_subset_Icc_self hv₁_t) unitInterval.zero_mem (this.trans hx₂.2.1.symm))
    -- Trace of `(invertEnds xᵢ).part 0 u₀'` equals `(mirror ∘ exchange) '' (xᵢ.part u₁ 1).trace`!
    have htr_inv_part : ∀ (c : Curve) (hc : c.Simple ∧ halfChord c) (u u' : ℝ)
        (hu : u ∈ Ioo (0 : ℝ) 1) (hu' : u' ∈ Ioo (0 : ℝ) 1)
        (heq : (invertEnds c).run u' = mirror (exchange (c.run u))),
        ((invertEnds c).part 0 u').trace = (mirror ∘ exchange) '' (c.part u 1).trace := by
      intro c hc u u' hu hu' heq
      -- Both are connected components of `(invertEnds c).trace \ {z}` containing `pt 0`!
      have hsim := hinv_simple hc.1
      have hhc := hinv_hc hc.2
      let me : Sph → Sph := mirror ∘ exchange
      have hme_cont : Continuous me := N1_1.iso_mirror.continuous.comp N17_2Rev.continuous_exchange
      set p : RawCurve := (ContinuousMap.mk me hme_cont).comp (N17_2Rev.revRaw c.rep)
      have hinv_raw : invertEnds c = Curve.ofRaw p := by
        unfold invertEnds changeEnds
        rw [N17_2Rev.rev_eq c,
          N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N17_2Rev.continuous_exchange.continuousOn,
          N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N1_1.iso_mirror.continuous.continuousOn]
        rfl
      have hp_ne : p 0 ≠ p 1 := fun h => by
        have := hme_inj h
        have h0 : c.rep 1 = pole := by rw [N7_1C.rep_one]; exact hc.2.2.1
        have h1 : c.rep 0 = pt 0 := by rw [N7_1C.rep_zero]; exact hc.2.1
        have hrev : c.rep (unitInterval.symm 0) = c.rep (unitInterval.symm 1) := this
        simp only [unitInterval.symm_zero, unitInterval.symm_one] at hrev
        rw [h0, h1] at hrev; exact OnePoint.coe_ne_infty 0 hrev.symm
      have hLp : 0 < Curve.clock p 1 := N6_3.clock_pos_of_ne (u := 1) hp_ne.symm
      have hσ_mem : (1 - u) ∈ unitInterval := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hPhi_eq : N4_3Rep.Phi p ⟨1 - u, hσ_mem⟩ = ⟨u', Ioo_subset_Icc_self hu'⟩ := by
        have hrun_Phi : (Curve.ofRaw p).run (N4_3Rep.Phi p ⟨1 - u, hσ_mem⟩) = p ⟨1 - u, hσ_mem⟩ := by
          rw [N1_2.run_eq_rep, N1_1.rep_ofRaw_Phi hLp]
        rw [← hinv_raw] at hrun_Phi
        have hp_eq : p ⟨1 - u, hσ_mem⟩ = me (c.run u) := by
          show me (c.rep (unitInterval.symm ⟨1 - u, hσ_mem⟩)) = me (c.run u)
          have hsym : unitInterval.symm ⟨1 - u, hσ_mem⟩ = ⟨u, Ioo_subset_Icc_self hu⟩ := Subtype.ext (by simp)
          rw [hsym, ← N1_2.run_eq_rep]
        exact Subtype.ext (hsim (N4_3Rep.Phi p ⟨1 - u, hσ_mem⟩).2 (Ioo_subset_Icc_self hu') (hrun_Phi.trans (hp_eq.trans heq.symm)))
      have hpart_raw := StrongMarkov.part_ofRaw hLp (α := 0) (β := 1 - u) ⟨le_rfl, zero_le_one⟩ hσ_mem hσ_mem.1
      rw [StrongMarkov.phr_zero hLp, ← hinv_raw] at hpart_raw
      have hphr_eq : StrongMarkov.phr p (1 - u) = u' := by
        unfold StrongMarkov.phr
        rw [projIcc_of_mem zero_le_one hσ_mem]
        exact congrArg Subtype.val hPhi_eq
      rw [hphr_eq] at hpart_raw
      rw [hpart_raw, N15_1.trace_part c hu.1.le hu.2.le le_rfl]
      have htr_f : (Curve.ofFun fun s => p (projIcc 0 1 zero_le_one (0 + (1 - u - 0) * s))).trace =
          (fun s => p (projIcc 0 1 zero_le_one (0 + (1 - u - 0) * s))) '' unitInterval :=
        trace_ofFun_eq (p.continuous.comp (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
      rw [htr_f]
      ext z; constructor
      · rintro ⟨s, hs, rfl⟩
        have hval : 0 + (1 - u - 0) * s ∈ unitInterval := ⟨by nlinarith [hs.1, hu.2], by nlinarith [hs.2, hu.1, hu.2]⟩
        have h1s : 1 - (1 - u) * s ∈ unitInterval := ⟨by nlinarith [hs.2, hu.1, hu.2], by nlinarith [hs.1, hu.2]⟩
        refine ⟨c.run (1 - (1 - u) * s), ⟨1 - (1 - u) * s, ⟨by nlinarith [hs.2, hu.2], by nlinarith [hs.1, hu.2]⟩, rfl⟩, ?_⟩
        show me (c.run (1 - (1 - u) * s)) = me (c.rep (unitInterval.symm _))
        rw [projIcc_of_mem zero_le_one hval, show c.run (1 - (1 - u) * s) = c.run (⟨1 - (1 - u) * s, h1s⟩ : unitInterval) from rfl,
          N1_2.run_eq_rep]
        congr 2; ext; simp [unitInterval.symm]
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        have h1u_pos : 0 < 1 - u := by linarith [hu.2]
        refine ⟨(1 - t) / (1 - u), ⟨div_nonneg (by linarith [ht.2]) h1u_pos.le, (div_le_one h1u_pos).2 (by linarith [ht.1])⟩, ?_⟩
        show me (c.rep (unitInterval.symm _)) = me (c.run t)
        have hval : 0 + (1 - u - 0) * ((1 - t) / (1 - u)) = 1 - t := by field_simp [h1u_pos.ne']; ring
        have h1t : 1 - t ∈ unitInterval := ⟨by linarith [ht.2], by linarith [ht.1, hu.1]⟩
        have htI : t ∈ unitInterval := ⟨by linarith [hu.1, ht.1], ht.2⟩
        rw [hval, projIcc_of_mem zero_le_one h1t, show c.run t = c.run (⟨t, htI⟩ : unitInterval) from rfl,
          N1_2.run_eq_rep]
        congr 2; ext; simp [unitInterval.symm]
    refine ⟨u₀', v₀', hu₀'_open, hv₀'_open, N6_4.eq_of_trace
      (N4_5B.simple_part (hinv_simple hx₁.1) le_rfl hu₀'_open.1 hu₀'_open.2.le)
      (N4_5B.simple_part (hinv_simple hx₂.1) le_rfl hv₀'_open.1 hv₀'_open.2.le) ?_ ?_ ?_⟩
    · rw [htr_inv_part x₁ hx₁ u₁ u₀' hu₁ hu₀'_open hu₀'_eq,
        htr_inv_part x₂ hx₂ v₁_t v₀' hv₁_t hv₀'_open (hpt_eq ▸ hv₀'_eq), hagree]
    · rw [N1_1J.part_start, N1_1J.part_start]
      exact (hinv_hc hx₁.2).1.trans (hinv_hc hx₂.2).1.symm
    · rw [N1_1J.part_finish, N1_1J.part_finish, hu₀'_eq, hv₀'_eq]
  obtain ⟨u₀', v₀', hu₀', hv₀', hagree'⟩ := hinit_agree
  -- Construct the inverted initial right pockets `p₁', p₂'` of `invertEnds x₁, invertEnds x₂`!
  have hw'_leg : w.check.swap.legal := by
    have hchk := N7_1K.legal_check hw
    refine ⟨N15_3.ordered_swap hchk.1, fun s r hr => ?_⟩
    cases s with
    | right => rw [N15_3.cum_swap_right]; exact hchk.2 .left r hr
    | left =>
      have h1 : w.check.swap.cum .left r = w.check.cum .right r := by
        rw [N14_1.cum_list', N14_1.cum_list']
        show ((w.check.right.map fun m => (-m.1, m.2)).map _).sum = _; rw [List.map_map]
        congr 1; refine List.map_congr_left fun m _ => by simp
      rw [h1]; exact hchk.2 .right r hr
  have hmk_inv_pocket : ∀ (x : Curve) (hx : x.Simple ∧ halfChord x) (p : Pocket)
      (hp : p.ofChord x) (hps : p.side = .right) (hpl : p.last = 1)
      (r0 : ℝ) (hr0 : 0 < r0) (hre : p.entry = realPt r0)
      (v : Word) (hv_leg : v.legal) (hv_read : p.readsWord w v (a - 2)),
      ∃ (p' : Pocket) (v' : Word), p'.ofChord (invertEnds x) ∧ p'.side = .right ∧ p'.first = 0 ∧
        p'.exit = realPt r0⁻¹ ∧ v'.legal ∧ p'.readsWord w.check.swap v' (a - 2) ∧
        Equivalent ((inChart p.chart (chordal k v)).map invertEnds)
          (inChart p'.chart (chordal k v')) := by
    intro x hx p hp hps hpl r0 hr0 hre v hv_leg hv_read
    obtain ⟨p_ex, hp_ex, hp_ex_s, hp_ex_ch⟩ := exists_exchange_pocket hx.1 hx.2 hp
    have hp_ex_side : p_ex.side = .left := by rw [hp_ex_s, hps]; rfl
    have hp_ex_ent : p_ex.entry = pt 0 := by
      unfold Pocket.entry; rw [hp_ex_ch.2 N6_6.pt_zero_mem_closure_half, Function.comp_apply,
        Function.comp_apply, N7_1C.exchange_zero]
      change exchange (p.chart pole) = pt 0
      rw [hp.2.2.2.2.1.1.2.2, hpl, show x.run 1 = x.finish from rfl, hx.2.2.1, N7_1C.exchange_pole]
    have hp_ex_ext : p_ex.exit = realPt (-r0⁻¹) := by
      unfold Pocket.exit; rw [hp_ex_ch.2 N4_5.pole_mem_closure_half, Function.comp_apply,
        Function.comp_apply, N7_1C.exchange_pole]
      change exchange (p.chart (pt 0)) = realPt (-r0⁻¹)
      rw [show p.chart (pt 0) = p.entry from rfl, hre, exchange_realPt hr0.ne']
    have hmir_x : realPt (r0⁻¹ / 2) ∉ (invertEnds x).trace := by
      intro hm
      rw [hinv_trace] at hm; obtain ⟨z, hz, hze⟩ := hm
      have hz_eq : z = realPt (2 * r0) := by
        have hinv_me : ∀ w : Sph, mirror (exchange (mirror (exchange w))) = w := fun w => by
          cases w using OnePoint.rec with
          | infty =>
            change mirror (exchange (mirror (exchange pole))) = pole
            rw [N7_1C.exchange_pole, N1_1.mirror_pt, show -(star (0 : ℂ)) = 0 by simp,
              N17_2Ends.exchange_pt_zero, N1_1.mirror_pole]
          | coe ζ =>
            by_cases h0 : ζ = 0
            · subst h0
              change mirror (exchange (mirror (exchange (pt 0)))) = pt 0
              rw [N17_2Ends.exchange_pt_zero, N1_1.mirror_pole, N7_1C.exchange_pole, N1_1.mirror_pt]
              exact congrArg pt (by simp)
            · change mirror (exchange (mirror (exchange (pt ζ)))) = pt ζ
              have he1 : exchange (pt ζ) = pt (-ζ⁻¹) := N6_3.exchange_pt h0
              rw [he1, N1_1.mirror_pt]
              have hne : -star (-ζ⁻¹) ≠ 0 := by rw [star_neg, neg_neg, star_inv₀]; exact inv_ne_zero (star_ne_zero.2 h0)
              rw [N6_3.exchange_pt hne, N1_1.mirror_pt]
              congr 1; simp [map_neg, map_inv₀]
        have h1 : mirror (exchange (realPt (r0⁻¹ / 2))) = realPt (2 * r0) := by
          rw [exchange_realPt (by positivity), mirror_realPt, neg_neg]
          congr 1; field_simp [hr0.ne']
        have h2 := congrArg (mirror ∘ exchange) hze
        simp only [Function.comp_apply, hinv_me] at h2
        exact h2.trans h1
      have h2r_base : realPt (2 * r0) ∈ p.base := by
        have hhb := N5_3.height_base hx hp hps
        have h1 : N3_2.heightOf (realPt (2 * r0)) ∈ Ioo (N3_2.heightOf (x.run p.first))
            (N3_2.heightOf (x.run p.last)) := by
          rw [hp.2.2.2.2.1.1.2.1.symm.trans hre, hpl, show x.run 1 = x.finish from rfl, hx.2.2.1]
          exact ⟨heightOf_realPt_lt hr0.le (by linarith), heightOf_realPt_lt_pole _⟩
        rw [← hhb] at h1; obtain ⟨z', hz', hze'⟩ := h1
        obtain ⟨y', hy', rfl⟩ := hps ▸ hp.2.2.2.2.2.1 hz'
        have hy'_pos : 0 < y' := by have : (0 : ℝ) < (1 : ℝ) * y' := hy'; linarith
        rwa [heightOf_realPt_inj hy'_pos.le (by positivity) hze'] at hz'
      exact Set.disjoint_left.1 hp.2.2.2.2.2.2.1 h2r_base (hz_eq ▸ hz)
    obtain ⟨p', hp'⟩ := N6_6Pocket.exists_ispec (hinv_simple hx.1) (hinv_hc hx.2).1
      (hinv_hc hx.2).2.1 (hinv_hc hx.2).2.2 hmir_x
    have hp'_s : p'.side = .right := N6_6.side_eq_of_sign (N6_6.ispec_sign hp') (by show 0 < (1 : ℝ) * (r0⁻¹ / 2); positivity)
    have hmir_ex_chart : ∃ c > 0, EqOn p'.chart (fun z => mirror (p_ex.chart (mirror (dilation c z)))) (closure half) := by
      have hneg_miss : realPt (-(r0⁻¹ / 2)) ∉ (changeEnds x).trace := fun hm =>
        hmir_x (trace_map_mirror _ ▸ ⟨realPt (-(r0⁻¹ / 2)), hm, by rw [mirror_realPt, neg_neg]⟩)
      obtain ⟨p_ex0, hp_ex0⟩ := N6_6Pocket.exists_ispec (N6_6Pocket.simple_changeEnds hx.1)
        (halfChord_changeEnds hx.2).1 (halfChord_changeEnds hx.2).2.1 (halfChord_changeEnds hx.2).2.2 hneg_miss
      have hch_m : EqOn p'.chart (mirror ∘ p_ex0.chart ∘ mirror) (closure half) :=
        mirror_ispec_chart hp_ex0 (by simpa [invertEnds] using hp')
      have hdom_eq : p_ex0.dom = p_ex.dom := by
        have hneg_in : realPt (-(r0⁻¹ / 2)) ∈ p_ex.base := by
          have h2r_base : realPt (2 * r0) ∈ p.base := by
            have hhb := N5_3.height_base hx hp hps
            have h1 : N3_2.heightOf (realPt (2 * r0)) ∈ Ioo (N3_2.heightOf (x.run p.first))
                (N3_2.heightOf (x.run p.last)) := by
              rw [hp.2.2.2.2.1.1.2.1.symm.trans hre, hpl, show x.run 1 = x.finish from rfl, hx.2.2.1]
              exact ⟨heightOf_realPt_lt hr0.le (by linarith), heightOf_realPt_lt_pole _⟩
            rw [← hhb] at h1; obtain ⟨z', hz', hze'⟩ := h1
            obtain ⟨y', hy', rfl⟩ := hps ▸ hp.2.2.2.2.2.1 hz'
            have hy'_pos : 0 < y' := by have : (0 : ℝ) < (1 : ℝ) * y' := hy'; linarith
            rwa [heightOf_realPt_inj hy'_pos.le (by positivity) hze'] at hz'
          obtain ⟨_, ⟨u, hu, rfl⟩, hue⟩ := h2r_base
          rw [hps] at hu
          have hu_pos : 0 < u := by have : (0 : ℝ) < (1 : ℝ) * u := hu; linarith
          refine ⟨realPt (-u⁻¹), ⟨-u⁻¹, by rw [hp_ex_side]; show 0 < (-1 : ℝ) * (-u⁻¹); nlinarith [inv_pos.2 hu_pos], rfl⟩, ?_⟩
          rw [hp_ex_ch.2 (N9_8.realPt_mem_closure_half (-u⁻¹)), Function.comp_apply, Function.comp_apply,
            exchange_realPt (neg_ne_zero.2 (inv_ne_zero hu_pos.ne'))]
          simp only [inv_neg, inv_inv, neg_neg]
          rw [hue, exchange_realPt (by positivity)]
          congr 1; field_simp [hr0.ne']
        exact dom_of_base_mem (N6_6Pocket.simple_changeEnds hx.1) (halfChord_changeEnds hx.2)
          hp_ex0.1 hp_ex hp_ex0.2.1 hneg_in
      obtain ⟨hf_eq, hl_eq⟩ := N5_3.times_of_dom ⟨N6_6Pocket.simple_changeEnds hx.1, halfChord_changeEnds hx.2⟩
        hp_ex0.1 hp_ex hdom_eq
      have hent_eq : p_ex0.entry = p_ex.entry :=
        hp_ex0.1.2.2.2.2.1.1.2.1.trans (hf_eq ▸ hp_ex.2.2.2.2.1.1.2.1.symm)
      have hext_eq : p_ex0.exit = p_ex.exit :=
        hp_ex0.1.2.2.2.2.1.1.2.2.trans (hl_eq ▸ hp_ex.2.2.2.2.1.1.2.2.symm)
      obtain ⟨c, hc, hch_dil⟩ := pocket_chart_dilation hp_ex hp_ex0.1 hdom_eq.symm hent_eq.symm hext_eq.symm
      refine ⟨c, hc, fun z hz => ?_⟩
      show p'.chart z = mirror (p_ex.chart (mirror (dilation c z)))
      have h1 := hch_m hz
      have h2 := hch_dil (mirror_mapsTo_closure_half hz)
      have hmir_dil : dilation c (mirror z) = mirror (dilation c z) := by
        cases z using OnePoint.rec with
        | infty =>
          change dilation c (mirror pole) = mirror (dilation c pole)
          rw [N1_1.mirror_pole, show dilation c pole = pole from rfl, N1_1.mirror_pole]
        | coe w0 =>
          change dilation c (mirror (pt w0)) = mirror (dilation c (pt w0))
          rw [N1_1.mirror_pt, show dilation c (pt (-star w0)) = pt ((c : ℂ) * (-star w0)) from rfl,
            show dilation c (pt w0) = pt ((c : ℂ) * w0) from rfl, N1_1.mirror_pt]
          exact congrArg pt (by simp [Complex.conj_ofReal])
      simp only [Function.comp_apply] at h1 h2 ⊢
      rw [h1, h2, hmir_dil]
    obtain ⟨c, hc, hp'_ch⟩ := hmir_ex_chart
    have hp'_ent : p'.entry = pt 0 := by
      unfold Pocket.entry; rw [hp'_ch N6_6.pt_zero_mem_closure_half]
      dsimp only
      have hd0 : dilation c (pt 0) = pt 0 := by simpa [realPt] using dilation_realPt c 0
      rw [hd0, N1_1.mirror_pt]
      have h0m : pt (-star (0 : ℂ)) = pt 0 := congrArg pt (by simp)
      rw [h0m, show p_ex.chart (pt 0) = p_ex.entry from rfl, hp_ex_ent, N1_1.mirror_pt]
      exact congrArg pt (by simp)
    have hp'_ext : p'.exit = realPt r0⁻¹ := by
      unfold Pocket.exit; rw [hp'_ch N4_5.pole_mem_closure_half]
      dsimp only
      rw [show dilation c pole = pole from rfl, N1_1.mirror_pole,
        show p_ex.chart pole = p_ex.exit from rfl, hp_ex_ext, mirror_realPt, neg_neg]
    have hp'_first : p'.first = 0 := by
      have h1 : (invertEnds x).run p'.first = pt 0 := hp'.1.2.2.2.2.1.1.2.1.symm.trans hp'_ent
      exact (hinv_simple hx.1) ⟨hp'.1.1, hp'.1.2.1.le.trans hp'.1.2.2.1⟩ unitInterval.zero_mem
        (h1.trans (hinv_hc hx.2).1.symm)
    -- Choose `v' := N5_3.pocketWord p' w.check.swap (a - 2)`!
    -- Show `v'` has the same cumulatives as `N61_1.wdil c⁻¹ (v.check.swap)`!
    set v' := N5_3.pocketWord p' w.check.swap (a - 2)
    have hv'_lr := N5_3.pocketWord_legal_reads hp'.1 (N5_3.pocket_atReal_strictMono hp'.1) hw'_leg (by linarith : -2 < a - 2)
    -- Note `v` has the same cumulatives as a `firstWord` (or adjacent word): on `.left` constant `a - 2`,
    -- on `.right` at most one jump! Thus `firstCase_direct` applies to `v` (up to `canonWord`)!
    have hv_cum_eq : ∀ s r, 0 ≤ r → v'.cum s r = (N61_1.wdil c⁻¹ (v.check.swap)).cum s r := by
      intro s r hr
      -- Check `.left` (both constant `a - 2`) and `.right` (`p'.atReal r = (p.atReal ((c * r)⁻¹))⁻¹`)!
      have hcs_leg : v.check.swap.legal := by
        have hchk := N7_1K.legal_check hv_leg
        refine ⟨N15_3.ordered_swap hchk.1, fun e t ht => ?_⟩
        cases e with
        | right => rw [N15_3.cum_swap_right]; exact hchk.2 .left t ht
        | left =>
          have h1 : v.check.swap.cum .left t = v.check.cum .right t := by
            rw [N14_1.cum_list', N14_1.cum_list']
            show ((v.check.right.map fun m => (-m.1, m.2)).map _).sum = _; rw [List.map_map]
            congr 1; refine List.map_congr_left fun m _ => by simp
          rw [h1]; exact hchk.2 .right t ht
      rw [N14_1.cum_wdil_div (inv_pos.2 hc), div_inv_eq_mul, mul_comm r c]
      cases s with
      | left =>
        have h1 := hv'_lr.2.2.1 r hr; rw [hp'_s] at h1; change v'.cum .left r = a - 2 at h1; rw [h1]
        have h2 : v.check.swap.cum .left (c * r) = v.check.cum .right (c * r) := by
          rw [N14_1.cum_list', N14_1.cum_list']
          show ((v.check.right.map fun m => (-m.1, m.2)).map _).sum = _; rw [List.map_map]
          congr 1; refine List.map_congr_left fun m _ => by simp
        rw [h2]
        obtain ⟨t, ht0, ht⟩ := N7_1K.cum_check v .left (mul_nonneg hc.le hr)
        change v.check.cum .right (c * r) = v.cum .left t at ht
        rw [ht]
        have := hv_read.2.1 t ht0; rw [hps] at this; exact this.symm
      | right =>
        -- Both sides are right-continuous in `r ≥ 0`; check for `r > 0` first, then take `r → 0+`!
        have hpos_eq : ∀ u > 0, v'.cum .right u = v.check.swap.cum .right (c * u) := by
          intro u hu
          have h1 := hv'_lr.2.2.2 u (by rw [hp'_s]; show 0 < (1 : ℝ) * u; linarith)
          rw [hp'_s, abs_of_pos hu] at h1
          rw [h1, Pocket.read, hp'_s, N15_3.cum_swap_right, N15_3.cum_swap_right]
          -- Show `p'.atReal u = (p.atReal ((c * u)⁻¹))⁻¹`!
          have hcu_pos : 0 < c * u := mul_pos hc hu
          have hbase_p : p.chart (realPt (c * u)⁻¹) ∈ p.base :=
            ⟨realPt (c * u)⁻¹, ⟨(c * u)⁻¹, by rw [hps]; show 0 < (1 : ℝ) * (c * u)⁻¹; positivity, rfl⟩, rfl⟩
          obtain ⟨y, hy_ray, hye⟩ := hp.2.2.2.2.2.1 hbase_p
          rw [hps] at hy_ray
          have hy_pos : 0 < y := by have : (0 : ℝ) < (1 : ℝ) * y := hy_ray; linarith
          have hpat : p.atReal (c * u)⁻¹ = y := by unfold Pocket.atReal; rw [← hye]; simp [realPt]
          have hp'at : p'.atReal u = y⁻¹ := by
            unfold Pocket.atReal
            rw [hp'_ch (N9_8.realPt_mem_closure_half u)]
            dsimp only
            rw [dilation_realPt, mirror_realPt,
              hp_ex_ch.2 (N9_8.realPt_mem_closure_half (-(c * u))), Function.comp_apply, Function.comp_apply,
              exchange_realPt (neg_ne_zero.2 hcu_pos.ne')]
            simp only [inv_neg, inv_inv, neg_neg]
            rw [← hye, exchange_realPt hy_pos.ne', mirror_realPt]
            simp [realPt]
          rw [hp'at, abs_of_pos (inv_pos.2 hy_pos)]
          -- Compare `w.check.cum .left y⁻¹` with `v.check.cum .left (c * u)` using `hv_read.2.2`!
          -- Since `p.atReal` is strictly increasing on `(0, ∞)` and maps `(c * u)⁻¹ ↦ y`,
          -- `|m'| ≤ c * u ↔ (c * u)⁻¹ ≤ |m'|⁻¹` and `p.atReal |m'|⁻¹ ≥ y ↔ (p.atReal |m'|⁻¹)⁻¹ ≤ y⁻¹`!
          -- Specifically, for any `t > 0`, `v.cum .right t = w.cum .right (p.atReal t)` (from `hv_read.2.2`),
          -- and `v.total .right = w.total .right` (since `p.exit = pole` so `p.atReal t → +∞` as `t → +∞`!).
          have hcum_v_w : ∀ t > 0, v.cum .right t = w.cum .right (p.atReal t) := fun t ht => by
            have := hv_read.2.2 t (by rw [hps]; show 0 < (1 : ℝ) * t; linarith)
            rw [hps, abs_of_pos ht, Pocket.read, hps] at this
            have hb : p.chart (realPt t) ∈ p.base := ⟨realPt t, ⟨t, by rw [hps]; show 0 < (1 : ℝ) * t; linarith, rfl⟩, rfl⟩
            obtain ⟨y', hy', hy'e⟩ := hp.2.2.2.2.2.1 hb; rw [hps] at hy'
            have hy'_pos : 0 < y' := by have : (0 : ℝ) < (1 : ℝ) * y' := hy'; linarith
            have hat' : p.atReal t = y' := by unfold Pocket.atReal; rw [← hy'e]; simp [realPt]
            rw [hat', abs_of_pos hy'_pos] at this; rwa [hat']
          -- Both `w.check.cum .left y⁻¹` and `v.check.cum .left (c * u)` are the left-limit at `y` (resp. `(c * u)⁻¹`)
          -- subtracted from `w.total .right` (resp. `v.total .right`)!
          have hlim_p : Tendsto (fun t : ℝ => p.atReal t) atTop atTop := by
            -- `p.chart pole = pole` (since `p.last = 1` and `x.finish = pole`), so `p.atReal t → +∞` as `t → +∞`!
            have hp_pole : p.chart pole = pole := hp.2.2.2.2.1.1.2.2.trans (hpl.symm ▸ hx.2.2.1)
            have h1 : Tendsto (fun t : ℝ => realPt t) atTop (𝓝[closure half] pole) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, Eventually.of_forall N9_8.realPt_mem_closure_half⟩
              have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
              rw [coclosedCompact_eq_cocompact] at h2
              exact h2.comp (by
                rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
                have hnorm : (norm ∘ fun t : ℝ => (t : ℂ)) = fun t => |t| := by
                  ext t; simp [Complex.norm_real, Real.norm_eq_abs]
                rw [hnorm]; exact tendsto_abs_atTop_atTop)
            have h2 := (hp.2.2.2.2.1.1.1.2 pole N4_5.pole_mem_closure_half).tendsto.comp h1
            rw [hp_pole] at h2
            rw [Filter.tendsto_atTop]
            intro B
            have hnb : (pt '' Metric.closedBall (0 : ℂ) (max B 1))ᶜ ∈ 𝓝 (pole : Sph) :=
              ((isCompact_closedBall (0 : ℂ) (max B 1)).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
                (fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h)
            filter_upwards [h2 hnb, eventually_gt_atTop (0 : ℝ)] with t ht ht0
            have hb : p.chart (realPt t) ∈ p.base := ⟨realPt t, ⟨t, by rw [hps]; show 0 < (1 : ℝ) * t; linarith, rfl⟩, rfl⟩
            obtain ⟨y', hy', hy'e⟩ := hp.2.2.2.2.2.1 hb; rw [hps] at hy'
            have hy'_pos : 0 < y' := by have : (0 : ℝ) < (1 : ℝ) * y' := hy'; linarith
            have hat' : p.atReal t = y' := by unfold Pocket.atReal; rw [← hy'e]; simp [realPt]
            rw [hat']
            by_contra hlt; push_neg at hlt
            apply ht
            refine ⟨(y' : ℂ), ?_, hy'e⟩
            rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy'_pos]
            exact hlt.le.trans (le_max_left B 1)
          have htot_eq : v.total .right = w.total .right := by
            obtain ⟨M0, hM0_pos, hM0_v, hM0_w⟩ : ∃ M0 > 0, (∀ t ≥ M0, v.cum .right t = v.total .right) ∧
                (∀ t ≥ M0, w.cum .right t = w.total .right) := by
              set M0 := max ((v.right.map fun m => |m.1|).sum) ((w.right.map fun m => |m.1|).sum) + 1
              have hM0_pos : 0 < M0 := by
                have h1 : 0 ≤ (v.right.map fun m => |m.1|).sum :=
                  List.sum_nonneg fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
                linarith [le_max_left ((v.right.map fun m => |m.1|).sum) ((w.right.map fun m => |m.1|).sum)]
              refine ⟨M0, hM0_pos, fun t ht => ?_, fun t ht => ?_⟩
              · rw [N14_1.cum_list', N7_1H.total_eq]; congr 1
                refine List.map_congr_left fun m hm => if_pos (by
                  have := List.single_le_sum (l := v.right.map fun m => |m.1|) (fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _) |m.1| (List.mem_map.2 ⟨m, hm, rfl⟩)
                  linarith [le_max_left ((v.right.map fun m => |m.1|).sum) ((w.right.map fun m => |m.1|).sum)])
              · rw [N14_1.cum_list', N7_1H.total_eq]; congr 1
                refine List.map_congr_left fun m hm => if_pos (by
                  have := List.single_le_sum (l := w.right.map fun m => |m.1|) (fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _) |m.1| (List.mem_map.2 ⟨m, hm, rfl⟩)
                  linarith [le_max_right ((v.right.map fun m => |m.1|).sum) ((w.right.map fun m => |m.1|).sum)])
            obtain ⟨t, ht1, ht2⟩ := ((Filter.tendsto_atTop.1 hlim_p M0).and (eventually_ge_atTop M0)).exists
            rw [← hM0_v t ht2, hcum_v_w t (by linarith), hM0_w _ ht1]
          -- Express `u.check.cum .left s` (`s > 0`) as `lim_{t → s⁻¹ -} u.cum .right t`!
          have hchk_lim : ∀ (u0 : Word) (hu0 : u0.ordered) (s : ℝ) (hs : 0 < s),
              Tendsto (fun t : ℝ => u0.cum .right t) (𝓝[<] s⁻¹) (𝓝 (u0.check.cum .left s)) := by
            intro u0 hu0 s hs
            refine tendsto_const_nhds.congr' ?_
            -- Wait: for `t < s⁻¹` close enough to `s⁻¹`, `{m ∈ u0.right | m.1 ≤ t} = {m ∈ u0.right | m.1 < s⁻¹}`!
            have hfin : ∃ ε > 0, ∀ m ∈ u0.right, m.1 < s⁻¹ → m.1 < s⁻¹ - ε := by
              let L := (u0.right.filter fun m => m.1 < s⁻¹).map fun m => s⁻¹ - m.1
              by_cases hL : L = []
              · refine ⟨1, one_pos, fun m hm hlt => ?_⟩
                have : s⁻¹ - m.1 ∈ L := List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, decide_eq_true hlt⟩, rfl⟩
                rw [hL] at this; exact absurd this (by simp)
              · have hne : L.toFinset.Nonempty := by
                  cases h : L with | nil => exact (hL h).elim | cons a l => exact ⟨a, List.mem_toFinset.2 (by simp)⟩
                set e0 := L.toFinset.min' hne
                have he0 : 0 < e0 := by
                  obtain ⟨m, hm, hmeq⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.min'_mem _ hne))
                  have hlt_m : m.1 < s⁻¹ := of_decide_eq_true (List.mem_filter.1 hm).2
                  linarith
                refine ⟨e0 / 2, by positivity, fun m hm hlt => ?_⟩
                have hmemL : s⁻¹ - m.1 ∈ L := List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, decide_eq_true hlt⟩, rfl⟩
                have := Finset.min'_le _ _ (List.mem_toFinset.2 hmemL)
                linarith
            obtain ⟨ε, hε, hε_lt⟩ := hfin
            filter_upwards [Ioo_mem_nhdsLT (show s⁻¹ - ε < s⁻¹ by linarith)] with t ht
            rw [N14_1.cum_list', N14_1.cum_list']
            unfold Word.check Word.checkSide Word.atSide
            dsimp only [Side.select]
            simp only [N7_1H.total_eq, Word.atSide, Side.select, reduceCtorEq, ↓reduceIte,
              List.map_cons, List.sum_cons, abs_zero, if_pos hs.le, List.map_map, List.map_reverse, List.sum_reverse]
            have hsum_eq : (u0.right.map fun m => if |m.1| ≤ t then m.2 else 0).sum =
                (u0.right.map fun m => m.2).sum +
                  ((u0.right.filter fun m => m.1 ≠ 0).map fun m => if |-m.1⁻¹| ≤ s then -m.2 else 0).sum := by
              -- Rewrite as sum over `u0.right`!
              have hfilt : ((u0.right.filter fun m => m.1 ≠ 0).map fun m => if |-m.1⁻¹| ≤ s then -m.2 else 0).sum =
                  (u0.right.map fun m => if m.1 ≠ 0 ∧ |-m.1⁻¹| ≤ s then -m.2 else 0).sum := by
                induction u0.right with
                | nil => simp
                | cons m ms ih =>
                  simp only [List.filter_cons, List.map_cons, List.sum_cons, abs_neg, abs_inv]
                  by_cases hm0 : m.1 = 0
                  · simp only [hm0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                      false_and, zero_add]
                    simpa only [abs_neg, abs_inv] using ih
                  · simp only [hm0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
                      List.map_cons, List.sum_cons, true_and]
                    exact congrArg _ (by simpa only [abs_neg, abs_inv] using ih)
              rw [hfilt]
              have hcomb : ∀ (l : List (ℝ × ℝ)), (∀ m ∈ l, 0 ≤ m.1) →
                  (∀ m ∈ l, m.1 < s⁻¹ → m.1 < t) →
                  (l.map fun m => if |m.1| ≤ t then m.2 else 0).sum =
                    (l.map fun m => m.2).sum + (l.map fun m => if m.1 ≠ 0 ∧ |-m.1⁻¹| ≤ s then -m.2 else 0).sum := by
                intro l hl1 hl2
                induction l with
                | nil => simp
                | cons m ms ih =>
                  have hm0 := hl1 m List.mem_cons_self
                  have hms := ih (fun x hx => hl1 x (List.mem_cons_of_mem _ hx)) (fun x hx => hl2 x (List.mem_cons_of_mem _ hx))
                  simp only [List.map_cons, List.sum_cons, abs_of_nonneg hm0, abs_neg, abs_inv] at hms ⊢
                  by_cases hlt : m.1 < s⁻¹
                  · have hmt : m.1 ≤ t := (hl2 m List.mem_cons_self hlt).le
                    have hnot : ¬ (m.1 ≠ 0 ∧ m.1⁻¹ ≤ s) := by
                      rintro ⟨hne, hle⟩
                      have hm_pos : 0 < m.1 := lt_of_le_of_ne hm0 (Ne.symm hne)
                      have h1 : 1 ≤ s * m.1 := (inv_le_iff_one_le_mul₀ hm_pos).1 hle
                      have h2 : m.1 * s < 1 := (lt_div_iff₀ hs).1 (by simpa [one_div] using hlt)
                      rw [mul_comm] at h2; linarith
                    rw [if_pos hmt, if_neg hnot]; linarith [hms]
                  · have hge : s⁻¹ ≤ m.1 := le_of_not_gt hlt
                    have hmt : ¬ m.1 ≤ t := not_le.2 (ht.2.trans_le hge)
                    have hm_pos : 0 < m.1 := (inv_pos.2 hs).trans_le hge
                    have hinv : m.1⁻¹ ≤ s := by
                      rw [inv_le_iff_one_le_mul₀ hm_pos]
                      have h1 : 1 ≤ m.1 * s := (div_le_iff₀ hs).1 (by simpa [one_div] using hge)
                      rw [mul_comm] at h1; exact h1
                    rw [if_neg hmt, if_pos ⟨hm_pos.ne', hinv⟩]; linarith [hms]
              exact hcomb u0.right (fun m hm => N14_1.right_nonneg hu0 hm) (fun m hm hlt => (hε_lt m hm hlt).trans ht.1)
            exact hsum_eq.symm
          have hlim1 := hchk_lim w hw.1 y⁻¹ (inv_pos.2 hy_pos)
          rw [inv_inv] at hlim1
          have hlim2 := hchk_lim v hv_leg.1 (c * u) hcu_pos
          -- `p.atReal` is continuous and strictly increasing on `(0, ∞)` with `p.atReal (c * u)⁻¹ = y`,
          -- so `p.atReal` maps `𝓝[<] (c * u)⁻¹` into `𝓝[<] y`!
          have hp_tendsto : Tendsto p.atReal (𝓝[<] (c * u)⁻¹) (𝓝[<] y) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have hcont : ContinuousAt p.atReal (c * u)⁻¹ := by
                have hc1 : ContinuousAt (fun t : ℝ => p.chart (realPt t)) (c * u)⁻¹ :=
                  (hp.2.2.2.2.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
                    N9_8.realPt_mem_closure_half).continuousAt
                have hcv : ContinuousAt (fun z : Sph => (value z).re) (p.chart (realPt (c * u)⁻¹)) := by
                  rw [hye.symm]; exact Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty (y : ℂ)))
                exact hcv.comp (f := fun t : ℝ => p.chart (realPt t)) hc1
              rw [← hpat]
              simpa [mul_inv] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (c * u)⁻¹))
            · filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hcu_pos)] with t ht
              have hmono := N5_3.pocket_atReal_strictMono hp
              rw [← hpat]
              exact hmono (by rw [hps]; show 0 < (1 : ℝ) * t; linarith [ht.1])
                (by rw [hps]; show 0 < (1 : ℝ) * (c * u)⁻¹; positivity) ht.2
          have hlim1' := hlim1.comp hp_tendsto
          have hcongr : (fun t : ℝ => w.cum .right (p.atReal t)) =ᶠ[𝓝[<] (c * u)⁻¹]
              (fun t : ℝ => v.cum .right t) := by
            filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hcu_pos)] with t ht
            exact (hcum_v_w t ht.1).symm
          exact tendsto_nhds_unique (hlim1'.congr' hcongr) hlim2
        rcases hr.eq_or_lt with rfl | hr_pos
        · -- `r = 0`: both `v'.cum .right` and `v.check.swap.cum .right` are right-continuous at `0`!
          have hrc1 := tendsto_cum_right_zero v' .right
          have hrc2 := (tendsto_cum_right_zero v.check.swap .right).comp
            (tendsto_nhdsWithin_iff.2 ⟨by
              have hc_m : ContinuousAt (fun u : ℝ => c * u) 0 := (continuous_const.mul continuous_id).continuousAt
              simpa using hc_m.tendsto.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun u hu => mul_pos hc hu⟩)
          have hcongr : (fun u : ℝ => v'.cum .right u) =ᶠ[𝓝[>] 0] (fun u : ℝ => v.check.swap.cum .right (c * u)) :=
            eventually_nhdsWithin_of_forall fun u hu => hpos_eq u hu
          simpa using tendsto_nhds_unique (hrc1.congr' hcongr) hrc2
        · exact hpos_eq r hr_pos
    have hch_v' : chordal k v' = chordal k (N61_1.wdil c⁻¹ (v.check.swap)) :=
      N14_1.chordal_eq_of_cum hk.1 hv'_lr.1.1 (N61_1.ordered_wdil (inv_pos.2 hc) (N15_3.ordered_swap (N7_1K.legal_check hv_leg).1)) hv_cum_eq
    -- Prove `Equivalent ((inChart p.chart (chordal k v)).map invertEnds) (inChart p'.chart (chordal k v'))`!
    -- Pass through `vc := N5_3.pocketWord p w (a - 2)` (which has `atMostOne` AND same `chordal` & `chordal ·.check`)!
    have hEquiv_base : Equivalent (reverseLaw (chordal k v)) (chordal k v.check) := by
      set vc := N5_3.pocketWord p w (a - 2)
      have hvc_lr := N5_3.pocketWord_legal_reads hp (N5_3.pocket_atReal_strictMono hp) hw (by linarith : -2 < a - 2)
      have hvc_eq : chordal k vc = chordal k v :=
        N14_1.chordal_eq_of_cum hk.1 hvc_lr.1.1 hv_leg.1 (N5_3.readsWord_cum_eq hvc_lr.2 hv_read)
      have hvc_chk_eq : chordal k vc.check = chordal k v.check :=
        N14_1.chordal_eq_of_cum hk.1 (N7_1K.ordered_check hvc_lr.1.1) (N7_1K.ordered_check hv_leg.1)
          (fun s r hr => cum_check_congr hvc_lr.1.1 hv_leg.1 (N5_3.readsWord_cum_eq hvc_lr.2 hv_read) s hr)
      rw [← hvc_eq, ← hvc_chk_eq]
      -- `vc` is a `firstWord` (or adjacent word) with left cum `a - 2` and at most one nonzero right mark!
      -- Specifically `vc.cum .left r = a - 2` for all `r ≥ 0`, and `vc.atMostOne` holds because `w.atMostOne` and `p.atReal` is injective!
      have hvc_at : vc.atMostOne := by
        intro s x1 hx1 x2 hx2
        obtain ⟨hs1, m1, hm1, he1⟩ := pocketWord_site_mem hp hw hx1.1 hx1.2
        obtain ⟨hs2, m2, hm2, he2⟩ := pocketWord_site_mem hp hw hx2.1 hx2.2
        subst hs1
        have hx1_ne : x1 ≠ 0 := by simpa using hx1.2
        have hx2_ne : x2 ≠ 0 := by simpa using hx2.2
        have hm1_ne : m1.1 ≠ 0 := fun h0 => hx1_ne (by
          have h1 : p.atReal x1 = 0 := he1.trans h0
          have hx1_r := hx1.1; rw [hps] at hx1_r
          obtain ⟨mx1, hmx1⟩ := hx1_r
          have hx1_pos : 0 < x1 := lt_of_le_of_ne (N14_1.right_nonneg hvc_lr.1.1 (m := (x1, mx1)) hmx1) hx1_ne.symm
          have hb : p.chart (realPt x1) ∈ p.base := ⟨realPt x1, ⟨x1, by rw [hps]; show 0 < (1 : ℝ) * x1; linarith, rfl⟩, rfl⟩
          obtain ⟨y, hy, hye⟩ := hp.2.2.2.2.2.1 hb; rw [hps] at hy
          have : p.atReal x1 = y := by unfold Pocket.atReal; rw [← hye]; simp [realPt]
          linarith [show (0 : ℝ) < (1 : ℝ) * y from hy])
        have hm2_ne : m2.1 ≠ 0 := fun h0 => hx2_ne (by
          have hx2_r := hx2.1; rw [hps] at hx2_r
          obtain ⟨mx2, hmx2⟩ := hx2_r
          have hx2_pos : 0 < x2 := lt_of_le_of_ne (N14_1.right_nonneg hvc_lr.1.1 (m := (x2, mx2)) hmx2) hx2_ne.symm
          have hb : p.chart (realPt x2) ∈ p.base := ⟨realPt x2, ⟨x2, by rw [hps]; show 0 < (1 : ℝ) * x2; linarith, rfl⟩, rfl⟩
          obtain ⟨y, hy, hye⟩ := hp.2.2.2.2.2.1 hb; rw [hps] at hy
          have : p.atReal x2 = y := by unfold Pocket.atReal; rw [← hye]; simp [realPt]
          linarith [show (0 : ℝ) < (1 : ℝ) * y from hy, he2.trans h0])
        have hm_eq : m1.1 = m2.1 := hat p.side ⟨⟨m1.2, hm1⟩, hm1_ne⟩ ⟨⟨m2.2, hm2⟩, hm2_ne⟩
        have hat_eq : p.atReal x1 = p.atReal x2 := he1.trans (hm_eq.trans he2.symm)
        have hmono := N5_3.pocket_atReal_strictMono hp
        have hx1_ray : x1 ∈ p.side.ray := by
          have hx1_r := hx1.1; rw [hps] at hx1_r
          obtain ⟨mx1, hmx1⟩ := hx1_r
          rw [hps]; show 0 < (1 : ℝ) * x1
          have := lt_of_le_of_ne (N14_1.right_nonneg hvc_lr.1.1 (m := (x1, mx1)) hmx1) hx1_ne.symm; linarith
        have hx2_ray : x2 ∈ p.side.ray := by
          have hx2_r := hx2.1; rw [hps] at hx2_r
          obtain ⟨mx2, hmx2⟩ := hx2_r
          rw [hps]; show 0 < (1 : ℝ) * x2
          have := lt_of_le_of_ne (N14_1.right_nonneg hvc_lr.1.1 (m := (x2, mx2)) hmx2) hx2_ne.symm; linarith
        exact hmono.injOn hx1_ray hx2_ray hat_eq
      -- Apply `firstCase_direct` (or `reverseLaw_adjLaw` if no nonzero right mark) to `canonWord vc`!
      have hrev_vc : ReversalByPowers k vc := by
        refine reversalByPowers_of_canonWord hk hvc_lr.1 hvc_at ?_
        have hcan_l : ∀ r ≥ 0, (canonWord vc).cum .left r = a - 2 := fun r hr => by
          rw [cum_canonWord hvc_at .left hr]; have := hvc_lr.2.2.1 r hr; rwa [hps] at this
        cases hsep : sepMark vc .right with
        | none =>
          have hadj : ∀ s r, 0 ≤ r → (canonWord vc).cum s r = (Word.adjacent (a - 2) (vc.cum .right 0)).cum s r := by
            intro s r hr
            cases s with
            | left => rw [hcan_l r hr, N3_2.cum_adjacent_side _ _ .left hr]; rfl
            | right =>
              rw [cum_canonWord hvc_at .right hr, N3_2.cum_adjacent_side _ _ .right hr]
              rw [N14_1.cum_list', N14_1.cum_list']
              congr 1; refine List.map_congr_left fun m hm => ?_
              have hm0 : m.1 = 0 := by
                by_contra hne
                have := sepMark_eq_none_iff.1 hsep
                exact Set.eq_empty_iff_forall_notMem.1 this m.1 ⟨⟨m.2, hm⟩, hne⟩
              simp [hm0, hr]
          have hadj_chk : ∀ s r, 0 ≤ r → (canonWord vc).check.cum s r = (Word.adjacent (vc.cum .right 0) (a - 2)).cum s r := by
            intro s r hr
            have h1 := cum_check_congr (legal_canonWord hvc_lr.1 hvc_at).1
              (N6_3.ordered_adjacent (a - 2) (vc.cum .right 0)) hadj s hr
            rw [h1, cum_check_adjacent _ _ s hr]
          have hch1 : chordal k (canonWord vc) = adjLaw k (a - 2) (vc.cum .right 0) :=
            N14_1.chordal_eq_of_cum hk.1 (legal_canonWord hvc_lr.1 hvc_at).1
              (N6_3.ordered_adjacent (a - 2) (vc.cum .right 0)) hadj
          have hch2 : chordal k (canonWord vc).check = adjLaw k (vc.cum .right 0) (a - 2) :=
            N14_1.chordal_eq_of_cum hk.1 (N7_1K.ordered_check (legal_canonWord hvc_lr.1 hvc_at).1)
              (N6_3.ordered_adjacent (vc.cum .right 0) (a - 2)) hadj_chk
          have hpowers1 : powers k (canonWord vc) =ᵐ[chordal k (canonWord vc).check] fun _ => 1 := by
            refine Eventually.of_forall fun c => ?_
            unfold powers sideTilt
            have hL : (canonWord vc).left = [(0, a - 2)] := by
              -- `vc` has no nonzero left marks (from `pocketWord`)!
              have hnoL : sepMark vc .left = none := by
                rw [sepMark_eq_none_iff]; ext z; simp only [mem_diff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
                intro hz hne
                obtain ⟨hs, -⟩ := pocketWord_site_mem hp hw hz hne
                rw [hps] at hs; exact Side.noConfusion hs
              show canonSide vc .left = [(0, a - 2)]
              unfold canonSide; rw [hnoL]; dsimp only
              have hcl : vc.cum .left 0 = a - 2 := by have := hvc_lr.2.2.1 0 le_rfl; rwa [hps] at this
              rw [hcl]
            have hR : (canonWord vc).right = [(0, vc.cum .right 0)] := by
              show canonSide vc .right = [(0, vc.cum .right 0)]
              unfold canonSide; rw [hsep]
            rw [hL, hR]; simp
          unfold ReversalByPowers
          rw [hch1, hch2, reverseLaw_adjLaw (h32 k (a - 2) (vc.cum .right 0) hk (by linarith) (hvc_lr.1.2 .right 0 le_rfl))]
          haveI : IsProbabilityMeasure (adjLaw k (vc.cum .right 0) (a - 2)) := by
            unfold adjLaw; exact StageLaw.isProbabilityMeasure_chordal hk.1 (N6_3.ordered_adjacent _ _)
          exact isTilt_congr_ae (isTilt_one_of_eq rfl) (hch2 ▸ hpowers1.symm)
        | some x0 =>
          have hx0_mem := sepMark_mem hsep
          have hx0_pos : 0 < x0 := lt_of_le_of_ne (N14_1.right_nonneg hvc_lr.1.1 hx0_mem.1.choose_spec) (Ne.symm hx0_mem.2)
          by_cases hjump0 : vc.total .right - vc.cum .right 0 = 0
          · -- Same as `none` case!
            have hcan_eq : canonWord vc = Word.adjacent (a - 2) (vc.cum .right 0) := by
              have hnoL : sepMark vc .left = none := by
                rw [sepMark_eq_none_iff]; ext z; simp only [mem_diff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
                intro hz hne; obtain ⟨hs, -⟩ := pocketWord_site_mem hp hw hz hne
                rw [hps] at hs; exact Side.noConfusion hs
              have hcl : vc.cum .left 0 = a - 2 := by have := hvc_lr.2.2.1 0 le_rfl; rwa [hps] at this
              cases hcw : canonWord vc with
              | mk l r =>
                have hl : l = [(0, a - 2)] := by
                  have h1 := congrArg Word.left hcw; dsimp only at h1; rw [← h1]
                  show canonSide vc .left = _; unfold canonSide; rw [hnoL]; dsimp only; rw [hcl]
                have hr : r = [(0, vc.cum .right 0)] := by
                  have h1 := congrArg Word.right hcw; dsimp only at h1; rw [← h1]
                  show canonSide vc .right = _; unfold canonSide; rw [hsep]; simp [hjump0]
                simp [hl, hr, Word.adjacent]
            rw [hcan_eq]
            have hrev := reverseLaw_adjLaw (h32 k (a - 2) (vc.cum .right 0) hk (by linarith) (hvc_lr.1.2 .right 0 le_rfl))
            have hchk_adj : chordal k (Word.adjacent (a - 2) (vc.cum .right 0)).check = adjLaw k (vc.cum .right 0) (a - 2) :=
              N14_1.chordal_eq_of_cum hk.1 (N7_1K.ordered_check (N6_3.ordered_adjacent _ _))
                (N6_3.ordered_adjacent _ _) (fun s _ hr => cum_check_adjacent _ _ s hr)
            unfold ReversalByPowers
            rw [hchk_adj]
            show IsTilt (reverseLaw (adjLaw k (a - 2) (vc.cum .right 0))) (adjLaw k (vc.cum .right 0) (a - 2)) _
            rw [hrev]
            haveI : IsProbabilityMeasure (adjLaw k (vc.cum .right 0) (a - 2)) :=
              StageLaw.isProbabilityMeasure_chordal hk.1 (N6_3.ordered_adjacent _ _)
            refine isTilt_congr_ae (isTilt_one_of_eq rfl) ?_
            exact Eventually.of_forall fun _ => by simp [powers, sideTilt, Word.adjacent]
          · -- Genuine `firstWord a (vc.cum .right 0) x0 (vc.total .right - vc.cum .right 0)`!
            have hcan_eq : canonWord vc = firstWord a (vc.cum .right 0) x0 (vc.total .right - vc.cum .right 0) := by
              have hnoL : sepMark vc .left = none := by
                rw [sepMark_eq_none_iff]; ext z; simp only [mem_diff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
                intro hz hne; obtain ⟨hs, -⟩ := pocketWord_site_mem hp hw hz hne
                rw [hps] at hs; exact Side.noConfusion hs
              have hcl : vc.cum .left 0 = a - 2 := by have := hvc_lr.2.2.1 0 le_rfl; rwa [hps] at this
              cases hcw : canonWord vc with
              | mk l r =>
                have hl : l = [(0, a - 2)] := by
                  have h1 := congrArg Word.left hcw; dsimp only at h1; rw [← h1]
                  show canonSide vc .left = _; unfold canonSide; rw [hnoL]; dsimp only; rw [hcl]
                have hr : r = [(0, vc.cum .right 0), (x0, vc.total .right - vc.cum .right 0)] := by
                  have h1 := congrArg Word.right hcw; dsimp only at h1; rw [← h1]
                  show canonSide vc .right = _; unfold canonSide; rw [hsep]; simp [hjump0]
                simp [hl, hr, firstWord]
            rw [hcan_eq]
            have htot_gt : -2 < vc.cum .right 0 + (vc.total .right - vc.cum .right 0) := by
              rw [add_sub_cancel]
              have htot := hvc_lr.1.2 .right ((vc.right.map fun m => |m.1|).sum)
                (List.sum_nonneg fun x hx => by obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
              have heq : vc.cum .right ((vc.right.map fun m => |m.1|).sum) = vc.total .right := by
                rw [N14_1.cum_list', N7_1H.total_eq]; congr 1
                refine List.map_congr_left fun m hm => if_pos (List.single_le_sum (l := vc.right.map fun m => |m.1|) (fun x hx => by
                  obtain ⟨m', -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _) |m.1| (List.mem_map.2 ⟨m, hm, rfl⟩))
              rwa [heq] at htot
            exact (firstCase_direct hk ha0 ha2 (hvc_lr.1.2 .right 0 le_rfl) htot_gt hx0_pos h32 hrect hOne).1
      -- `IsTilt ν μ f` with `f > 0` `μ`-a.e. implies `Equivalent ν μ`!
      have hpos_ae : ∀ᵐ y ∂chordal k vc.check, 0 < powers k vc y := by
        filter_upwards [ae_sideD_pos_check hk' hvc_lr.1 .left, ae_sideD_pos_check hk' hvc_lr.1 .right] with y hL hR
        unfold powers sideTilt
        refine mul_pos (Finset.prod_pos fun i _ => ?_) (Finset.prod_pos fun i _ => ?_)
        · dsimp only; split_ifs with h0
          · exact one_pos
          · exact Real.rpow_pos_of_pos (hR _ (List.get_mem _ _) h0) _
        · dsimp only; split_ifs with h0
          · exact one_pos
          · exact Real.rpow_pos_of_pos (hL _ (List.get_mem _ _) h0) _
      obtain ⟨hI, hnn, hpos_int, hrev_eq⟩ := hrev_vc
      -- `reverseLaw (chordal k vc) = normalize (weight (chordal k vc.check) (powers k vc))` with `0 < powers k vc` a.e. -> `Equivalent`!
      set Z := weight (chordal k vc.check) (powers k vc) univ
      have hZ_pos : 0 < Z := by
        unfold Z weight; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hI hnn]
        exact ENNReal.ofReal_pos.2 hpos_int
      have hZ_ne_top : Z ≠ ⊤ := by
        unfold Z weight; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hI hnn]
        exact ENNReal.ofReal_ne_top
      refine ⟨?_, ?_⟩
      · rw [hrev_eq]; unfold normalize weight
        refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
        rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA,
          setLIntegral_measure_zero A _ h0, mul_zero]
      · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
        rw [hrev_eq] at h0; unfold normalize weight at h0
        rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA] at h0
        have hzero_int : ∫⁻ y in A, ENNReal.ofReal (powers k vc y) ∂chordal k vc.check = 0 := by
          have := mul_eq_zero.1 h0
          exact this.resolve_left (ENNReal.inv_ne_zero.2 hZ_ne_top)
        have hpm_ae : AEMeasurable (fun y => ENNReal.ofReal (powers k vc y)) ((chordal k vc.check).restrict A) :=
          (ENNReal.measurable_ofReal.comp_aemeasurable hI.aestronglyMeasurable.aemeasurable).restrict
        rw [lintegral_eq_zero_iff' hpm_ae] at hzero_int
        have hzero_ae : ∀ᵐ y ∂(chordal k vc.check).restrict A, False := by
          filter_upwards [hzero_int, ae_restrict_of_ae hpos_ae] with y hy1 hy2
          exact (ENNReal.ofReal_pos.2 hy2).ne' hy1
        rw [ae_restrict_iff' hA] at hzero_ae
        simpa using ae_iff.1 hzero_ae
    -- Push `hEquiv_base` forward through `mirror`, `dilation c⁻¹`, and `p'.chart`!
    have hmir_m : Measurable (fun y : Curve => y.map mirror) :=
      (N17_2Chart.continuous_mapCurve N1_1.iso_mirror.continuous).measurable
    have hEquiv_sw : Equivalent ((reverseLaw (chordal k v)).map (fun y => y.map mirror))
        (chordal k v.check.swap) := by
      have hsw := N15_3.chordal_swap hk.1 (N7_1K.ordered_check hv_leg.1)
      rw [← N1_1.map_eq_cmap' N1_1.iso_mirror] at hsw
      rw [hsw]
      exact ⟨hEquiv_base.1.map hmir_m, hEquiv_base.2.map hmir_m⟩
    have hdil_m : Measurable (fun y : Curve => y.map (dilation c⁻¹)) :=
      (N17_2Chart.continuous_mapCurve (N17_2Rev.continuous_dilation (inv_pos.2 hc))).measurable
    have hEquiv_dil : Equivalent (((reverseLaw (chordal k v)).map (fun y => y.map mirror)).map (fun y => y.map (dilation c⁻¹)))
        (chordal k v') := by
      rw [hch_v', N61_1.chordal_wdil' hk.1 (N15_3.ordered_swap (N7_1K.legal_check hv_leg).1) (inv_pos.2 hc)]
      exact ⟨hEquiv_sw.1.map hdil_m, hEquiv_sw.2.map hdil_m⟩
    have hae_p'1 : AEMeasurable (fun y : Curve => y.map p'.chart)
        (((reverseLaw (chordal k v)).map (fun y => y.map mirror)).map (fun y => y.map (dilation c⁻¹))) :=
      N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp'.1.2.2.2.2.1.1.1.2
        (hEquiv_dil.1.ae_le (N3_2.ae_trace hk.1 hv'_lr.1.1))
    have hae_p'2 : AEMeasurable (fun y : Curve => y.map p'.chart) (chordal k v') :=
      N14_1.aemeasurable_map_chordal hk.1 hv'_lr.1.1 hp'.1.2.2.2.2.1.1.1.2
    have hEquiv_final : Equivalent
        ((((reverseLaw (chordal k v)).map (fun y => y.map mirror)).map (fun y => y.map (dilation c⁻¹))).map (fun y => y.map p'.chart))
        (inChart p'.chart (chordal k v')) :=
      ⟨ac_map_aemeasurable hEquiv_dil.1 hae_p'2, ac_map_aemeasurable hEquiv_dil.2 hae_p'1⟩
    -- Identify the LHS with `(inChart p.chart (chordal k v)).map invertEnds`!
    have hlhs_eq : (inChart p.chart (chordal k v)).map invertEnds =
        (((reverseLaw (chordal k v)).map (fun y => y.map mirror)).map (fun y => y.map (dilation c⁻¹))).map (fun y => y.map p'.chart) := by
      unfold inChart reverseLaw
      have hae_p : AEMeasurable (fun y : Curve => y.map p.chart) (chordal k v) :=
        N14_1.aemeasurable_map_chordal hk.1 hv_leg.1 hp.2.2.2.2.1.1.1.2
      rw [AEMeasurable.map_map_of_aemeasurable measurable_invertEnds.aemeasurable hae_p]
      rw [Measure.map_map hmir_m N17_2Rev.measurable_changeEnds]
      rw [Measure.map_map hdil_m (hmir_m.comp N17_2Rev.measurable_changeEnds)]
      have hae_p'1' : AEMeasurable (fun y : Curve => y.map p'.chart)
          ((chordal k v).map ((fun y => y.map (dilation c⁻¹)) ∘ (fun y => y.map mirror) ∘ changeEnds)) := by
        have := hae_p'1
        unfold reverseLaw at this
        rwa [Measure.map_map hmir_m N17_2Rev.measurable_changeEnds,
          Measure.map_map hdil_m (hmir_m.comp N17_2Rev.measurable_changeEnds)] at this
      rw [AEMeasurable.map_map_of_aemeasurable hae_p'1' (hdil_m.comp (hmir_m.comp N17_2Rev.measurable_changeEnds)).aemeasurable]
      refine Measure.map_congr ?_
      filter_upwards [N3_2.ae_trace hk.1 hv_leg.1] with y hy
      simp only [Function.comp_apply]
      -- `invertEnds (y.map p.chart) = ((invertEnds y).map (dilation c⁻¹)).map p'.chart`
      -- because `p'.chart (dilation c⁻¹ z) = mirror (p_ex.chart (mirror z)) = mirror (exchange (p.chart (exchange (mirror z))))`!
      have htr_inv : (invertEnds y).trace ⊆ closure half := by
        rw [hinv_trace]; rintro _ ⟨z, hz, rfl⟩
        exact mirror_mapsTo_closure_half (exchange_mapsTo_closure_half (hy hz))
      have htr_dil : ((invertEnds y).map (dilation c⁻¹)).trace ⊆ closure half := by
        rw [trace_map_of_continuousOn isClosed_closure.isCompact htr_inv
          (N17_2Rev.continuous_dilation (inv_pos.2 hc)).continuousOn]
        rintro _ ⟨z, hz, rfl⟩; exact dilation_mapsTo_closure_half (inv_pos.2 hc) (htr_inv hz)
      change invertEnds (y.map p.chart) = ((invertEnds y).map (dilation c⁻¹)).map p'.chart
      conv_rhs =>
        rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact htr_inv
          (N17_2Rev.continuous_dilation (inv_pos.2 hc)).continuousOn
          (fun z hz => dilation_mapsTo_closure_half (inv_pos.2 hc) hz)
          hp'.1.2.2.2.2.1.1.1.2]
      have hcongr_ch : EqOn (p'.chart ∘ dilation c⁻¹) (mirror ∘ exchange ∘ p.chart ∘ exchange ∘ mirror) (closure half) := by
        intro z hz
        simp only [Function.comp_apply]
        rw [hp'_ch (dilation_mapsTo_closure_half (inv_pos.2 hc) hz)]
        dsimp only
        rw [dilation_comp_apply, mul_inv_cancel₀ hc.ne', ChartChoice.dilation_one, id_eq,
          hp_ex_ch.2 (mirror_mapsTo_closure_half hz)]
        rfl
      rw [N17_2Chart.map_congr htr_inv hcongr_ch]
      -- Show `invertEnds (y.map p.chart) = (invertEnds y).map (mirror ∘ exchange ∘ p.chart ∘ exchange ∘ mirror)`!
      unfold invertEnds changeEnds
      let rawInv : RawCurve := N17_2Chart.comp mirror
        (N17_2Chart.comp exchange (N17_2Rev.revRaw y.rep) N17_2Rev.continuous_exchange.continuousOn (fun _ => mem_univ _))
        N1_1.iso_mirror.continuous.continuousOn (fun _ => mem_univ _)
      have hraw_cl : ∀ u, rawInv u ∈ closure half :=
        fun u => mirror_mapsTo_closure_half (exchange_mapsTo_closure_half (hy (N17_2Chart.rep_mem_trace y _)))
      rw [N17_2Chart.map_eq isClosed_closure.isCompact hy hp.2.2.2.2.1.1.1.2,
        N17_2Rev.rev_ofRaw,
        N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N17_2Rev.continuous_exchange.continuousOn,
        N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N1_1.iso_mirror.continuous.continuousOn,
        N17_2Rev.rev_eq y,
        N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N17_2Rev.continuous_exchange.continuousOn,
        N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N1_1.iso_mirror.continuous.continuousOn,
        N17_2Chart.map_ofRaw (p := rawInv) (g := mirror ∘ exchange ∘ p.chart ∘ exchange ∘ mirror) isClosed_closure.isCompact hraw_cl
          ((N1_1.iso_mirror.continuous.comp N17_2Rev.continuous_exchange).comp_continuousOn
            (hp.2.2.2.2.1.1.1.2.comp (N17_2Rev.continuous_exchange.comp N1_1.iso_mirror.continuous).continuousOn
              (fun z hz => exchange_mapsTo_closure_half (mirror_mapsTo_closure_half hz))))]
      congr 1; ext u
      simp [rawInv, N17_2Chart.comp, N17_2Rev.revRaw, N3_2.exchange_exchange, N1_1.mirror_mirror]
    exact ⟨p', v', hp'.1, hp'_s, hp'_first, hp'_ext, hv'_lr.1, hv'_lr.2, hlhs_eq.symm ▸ hEquiv_final⟩
  obtain ⟨p₁', v₁', hp₁', hp₁'s, hp₁'f, hp₁'e, hv₁'_leg, hv₁'_read, hEq1⟩ :=
    hmk_inv_pocket x₁ hx₁ p₁ hp₁ hp₁s hp₁l r₁ hr₁ hr₁e v₁ hv₁_leg hv₁_read
  obtain ⟨p₂', v₂', hp₂', hp₂'s, hp₂'f, hp₂'e, hv₂'_leg, hv₂'_read, hEq2⟩ :=
    hmk_inv_pocket x₂ hx₂ p₂ hp₂ hp₂s hp₂l r₂ hr₂ hr₂e v₂ hv₂_leg hv₂_read
  obtain ⟨J', hJ'_prob, hJ'_fst, hJ'_snd, hJ'_pos⟩ :=
    initial_pocket_couple hk ha0 ha2 hw'_leg ⟨hinv_simple hx₁.1, hinv_hc hx₁.2⟩
      ⟨hinv_simple hx₂.1, hinv_hc hx₂.2⟩ hu₀' hv₀' hagree'
      hp₁' hp₁'s hp₁'f hp₂' hp₂'s hp₂'f (inv_pos.2 hr₁) hp₁'e (inv_pos.2 hr₂) hp₂'e
      hv₁'_leg hv₁'_read hv₂'_leg hv₂'_read
  -- Pull `J'` back by the involution `(y₁, y₂) ↦ (invertEnds y₁, invertEnds y₂)`!
  set T : Curve × Curve → Curve × Curve := fun p => (invertEnds p.1, invertEnds p.2)
  have hTm : Measurable T := (measurable_invertEnds.comp measurable_fst).prodMk (measurable_invertEnds.comp measurable_snd)
  set J := J'.map T
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 hJ'_prob
  have hJ_fst : J.map Prod.fst ≪ inChart p₁.chart (chordal k v₁) := by
    rw [Measure.map_map measurable_fst hTm]
    have : Prod.fst ∘ T = invertEnds ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_invertEnds measurable_fst]
    have h1 := (hJ'_fst.trans hEq1.2).map measurable_invertEnds
    rwa [Measure.map_map measurable_invertEnds measurable_invertEnds,
      show invertEnds ∘ invertEnds = id from funext invertEnds_invertEnds, Measure.map_id] at h1
  have hJ_snd : J.map Prod.snd ≪ inChart p₂.chart (chordal k v₂) := by
    rw [Measure.map_map measurable_snd hTm]
    have : Prod.snd ∘ T = invertEnds ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map measurable_invertEnds measurable_snd]
    have h1 := (hJ'_snd.trans hEq2.2).map measurable_invertEnds
    rwa [Measure.map_map measurable_invertEnds measurable_invertEnds,
      show invertEnds ∘ invertEnds = id from funext invertEnds_invertEnds, Measure.map_id] at h1
  have hJ_pos : 0 < J {p : Curve × Curve | p.1.Simple ∧ p.2.Simple ∧
      ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ b₁ < 1 ∧ 0 < b₂ ∧ b₂ < 1 ∧
        p.1.part b₁ 1 = p.2.part b₂ 1 ∧
        Disjoint ((p.1.part 0 b₁).trace ∪ (p.2.part 0 b₂).trace) (closure Side.left.physicalRay)} := by
    -- Under `T`, any pair `(y₁', y₂')` with `y₁'.Simple ∧ y₂'.Simple ∧ y₁'.part 0 a₁ = y₂'.part 0 a₂`
    -- and `(y₁'.part a₁ 1) ∪ (y₂'.part a₂ 1)` disjoint from `closure (.left.physicalRay)` maps into our target set!
    have hpre_sub : {p : Curve × Curve | p.1.Simple ∧ p.2.Simple ∧
        ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < 1 ∧ 0 < a₂ ∧ a₂ < 1 ∧
          p.1.part 0 a₁ = p.2.part 0 a₂ ∧
          Disjoint ((p.1.part a₁ 1).trace ∪ (p.2.part a₂ 1).trace) (closure Side.left.physicalRay)} ⊆
        T ⁻¹' {p : Curve × Curve | p.1.Simple ∧ p.2.Simple ∧
          ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ b₁ < 1 ∧ 0 < b₂ ∧ b₂ < 1 ∧
            p.1.part b₁ 1 = p.2.part b₂ 1 ∧
            Disjoint ((p.1.part 0 b₁).trace ∪ (p.2.part 0 b₂).trace) (closure Side.left.physicalRay)} := by
      rintro ⟨y₁', y₂'⟩ ⟨hs1, hs2, a₁, a₂, ha10, ha11, ha20, ha21, hpeq, hdisj⟩
      -- Map `yᵢ' ↦ yᵢ := invertEnds yᵢ'`, and find `bᵢ ∈ (0, 1)` where `yᵢ.run bᵢ = mirror (exchange (yᵢ'.run aᵢ))`!
      refine ⟨hinv_simple hs1, hinv_simple hs2, ?_⟩
      have hconv_one : ∀ (y' : Curve) (hs : y'.Simple) (a0 : ℝ) (ha0 : 0 < a0) (ha1 : a0 < 1),
          ∃ b0 : ℝ, 0 < b0 ∧ b0 < 1 ∧
            ((invertEnds y').part b0 1).trace = (mirror ∘ exchange) '' (y'.part 0 a0).trace ∧
            ((invertEnds y').part 0 b0).trace = (mirror ∘ exchange) '' (y'.part a0 1).trace ∧
            (invertEnds y').run b0 = mirror (exchange (y'.run a0)) ∧
            (invertEnds y').finish = mirror (exchange y'.start) := by
        intro y' hs a0 ha0 ha1
        let me : Sph → Sph := mirror ∘ exchange
        have hme_cont : Continuous me := N1_1.iso_mirror.continuous.comp N17_2Rev.continuous_exchange
        have hme_inj : Function.Injective me := mirror_injective.comp N7_1C.exchange_injective
        set raw : RawCurve := (ContinuousMap.mk me hme_cont).comp (N17_2Rev.revRaw y'.rep)
        have hinv_raw : invertEnds y' = Curve.ofRaw raw := by
          unfold invertEnds changeEnds
          rw [N17_2Rev.rev_eq y',
            N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N17_2Rev.continuous_exchange.continuousOn,
            N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) N1_1.iso_mirror.continuous.continuousOn]; rfl
        have hraw_ne : raw 0 ≠ raw 1 := fun h => zero_ne_one (hs unitInterval.zero_mem unitInterval.one_mem (by
          have := hme_inj h
          change y'.rep (unitInterval.symm 0) = y'.rep (unitInterval.symm 1) at this
          simp only [unitInterval.symm_zero, unitInterval.symm_one] at this
          rw [N7_1C.rep_zero, N7_1C.rep_one] at this
          exact this.symm))
        have hLraw : 0 < Curve.clock raw 1 := N6_3.clock_pos_of_ne (u := 1) hraw_ne.symm
        have hσ_mem : (1 - a0) ∈ unitInterval := ⟨by linarith, by linarith⟩
        set b0 : ℝ := StrongMarkov.phr raw (1 - a0)
        have hb0_mem : b0 ∈ unitInterval := StrongMarkov.phr_mem raw (1 - a0)
        have hrun_b0 : (invertEnds y').run b0 = me (y'.run a0) := by
          rw [hinv_raw, StrongMarkov.run_phr hLraw (1 - a0), projIcc_of_mem zero_le_one hσ_mem]
          show me (y'.rep (unitInterval.symm ⟨1 - a0, hσ_mem⟩)) = me (y'.run a0)
          have hsym : unitInterval.symm ⟨1 - a0, hσ_mem⟩ = ⟨a0, ha0.le, ha1.le⟩ := Subtype.ext (by simp)
          rw [hsym, ← N1_2.run_eq_rep]
        have hfin : (invertEnds y').finish = me y'.start := by
          rw [hinv_raw, N4_3Rep.finish_ofRaw]
          change me (y'.rep (unitInterval.symm 1)) = me y'.start
          rw [unitInterval.symm_one, N7_1C.rep_zero]; rfl
        have hst : (invertEnds y').start = me y'.finish := by
          rw [hinv_raw, N4_3Rep.start_ofRaw]
          change me (y'.rep (unitInterval.symm 0)) = me y'.finish
          rw [unitInterval.symm_zero, N7_1C.rep_one]; rfl
        have hb0_pos : 0 < b0 := lt_of_le_of_ne hb0_mem.1 (fun h0 => by
          have hrun0 : (invertEnds y').run b0 = (invertEnds y').start := by
            change (invertEnds y').run b0 = (invertEnds y').run 0; rw [← h0]
          have := hme_inj (hst.symm.trans (hrun0.symm.trans hrun_b0))
          exact ha1.ne (hs ⟨ha0.le, ha1.le⟩ unitInterval.one_mem this.symm))
        have hb0_lt1 : b0 < 1 := lt_of_le_of_ne hb0_mem.2 (fun h1 => by
          have hrun1 : (invertEnds y').run b0 = (invertEnds y').finish := by
            change (invertEnds y').run b0 = (invertEnds y').run 1; rw [h1]
          have := hme_inj (hfin.symm.trans (hrun1.symm.trans hrun_b0))
          exact ha0.ne' (hs ⟨ha0.le, ha1.le⟩ unitInterval.zero_mem this.symm))
        have hpart_hi := StrongMarkov.part_ofRaw hLraw (α := 1 - a0) (β := 1) hσ_mem ⟨zero_le_one, le_rfl⟩ hσ_mem.2
        have hpart_lo := StrongMarkov.part_ofRaw hLraw (α := 0) (β := 1 - a0) ⟨le_rfl, zero_le_one⟩ hσ_mem hσ_mem.1
        rw [StrongMarkov.phr_one hLraw, ← hinv_raw] at hpart_hi
        rw [StrongMarkov.phr_zero hLraw, ← hinv_raw] at hpart_lo
        refine ⟨b0, hb0_pos, hb0_lt1, ?_, ?_, hrun_b0, hfin⟩
        · rw [hpart_hi, N15_1.trace_part y' le_rfl ha0.le ha1.le]
          rw [trace_ofFun_eq (F := fun s => raw (projIcc 0 1 zero_le_one (1 - a0 + (1 - (1 - a0)) * s)))
            (raw.continuous.comp (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn]
          ext z; constructor
          · rintro ⟨s, hsI, rfl⟩
            have hval : 1 - a0 + (1 - (1 - a0)) * s ∈ unitInterval := ⟨by nlinarith [hsI.1, ha0, ha1], by nlinarith [hsI.2, ha0, ha1]⟩
            refine ⟨y'.run (a0 * (1 - s)), ⟨a0 * (1 - s), ⟨by nlinarith [hsI.2, ha0], by nlinarith [hsI.1, ha0]⟩, rfl⟩, ?_⟩
            show me (y'.run (a0 * (1 - s))) = me (y'.rep (unitInterval.symm _))
            have ha0s : a0 * (1 - s) ∈ unitInterval := ⟨by nlinarith [hsI.2, ha0], by nlinarith [hsI.1, ha0, ha1]⟩
            rw [projIcc_of_mem zero_le_one hval,
              show y'.run (a0 * (1 - s)) = y'.run (⟨a0 * (1 - s), ha0s⟩ : unitInterval) from rfl,
              N1_2.run_eq_rep]
            congr 2; ext; simp [unitInterval.symm]; ring
          · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
            refine ⟨(a0 - t) / a0, ⟨div_nonneg (by linarith [ht.2]) ha0.le, (div_le_one ha0).2 (by linarith [ht.1])⟩, ?_⟩
            show me (y'.rep (unitInterval.symm _)) = me (y'.run t)
            have hval : 1 - a0 + (1 - (1 - a0)) * ((a0 - t) / a0) = 1 - t := by field_simp [ha0.ne']; ring
            have hmem1t : (1 - t) ∈ unitInterval := ⟨by linarith [ht.2, ha1], by linarith [ht.1]⟩
            have htI : t ∈ unitInterval := ⟨ht.1, ht.2.trans ha1.le⟩
            rw [hval, projIcc_of_mem zero_le_one hmem1t,
              show y'.run t = y'.run (⟨t, htI⟩ : unitInterval) from rfl, N1_2.run_eq_rep]
            congr 2; ext; simp [unitInterval.symm]
        · rw [hpart_lo, N15_1.trace_part y' ha0.le ha1.le le_rfl]
          rw [trace_ofFun_eq (F := fun s => raw (projIcc 0 1 zero_le_one (0 + (1 - a0 - 0) * s)))
            (raw.continuous.comp (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn]
          ext z; constructor
          · rintro ⟨s, hsI, rfl⟩
            have hval : (1 - a0) * s ∈ unitInterval := ⟨by nlinarith [hsI.1, ha1], by nlinarith [hsI.2, ha0, ha1]⟩
            have h1as : 1 - (1 - a0) * s ∈ unitInterval := ⟨by nlinarith [hsI.2, ha0, ha1], by nlinarith [hsI.1, ha1]⟩
            refine ⟨y'.run (1 - (1 - a0) * s), ⟨1 - (1 - a0) * s, ⟨by nlinarith [hsI.2, ha1], by nlinarith [hsI.1, ha1]⟩, rfl⟩, ?_⟩
            show me (y'.run (1 - (1 - a0) * s)) = me (y'.rep (unitInterval.symm _))
            simp only [zero_add, sub_zero]
            rw [projIcc_of_mem zero_le_one hval,
              show y'.run (1 - (1 - a0) * s) = y'.run (⟨1 - (1 - a0) * s, h1as⟩ : unitInterval) from rfl,
              N1_2.run_eq_rep]
            rfl
          · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
            have h1a : 0 < 1 - a0 := by linarith
            refine ⟨(1 - t) / (1 - a0), ⟨div_nonneg (by linarith [ht.2]) h1a.le, (div_le_one h1a).2 (by linarith [ht.1])⟩, ?_⟩
            show me (y'.rep (unitInterval.symm _)) = me (y'.run t)
            have hval : (1 - a0) * ((1 - t) / (1 - a0)) = 1 - t := mul_div_cancel₀ _ h1a.ne'
            have hmem1t : (1 - t) ∈ unitInterval := ⟨by linarith [ht.2], by linarith [ht.1, ha0]⟩
            have htI : t ∈ unitInterval := ⟨ha0.le.trans ht.1, ht.2⟩
            simp only [zero_add, sub_zero]
            rw [hval, projIcc_of_mem zero_le_one hmem1t,
              show y'.run t = y'.run (⟨t, htI⟩ : unitInterval) from rfl, N1_2.run_eq_rep]
            congr 2; ext; simp [unitInterval.symm]
      obtain ⟨b₁, hb10, hb11, htr1_hi, htr1_lo, hrun1, hfin1⟩ := hconv_one y₁' hs1 a₁ ha10 ha11
      obtain ⟨b₂, hb20, hb21, htr2_hi, htr2_lo, hrun2, hfin2⟩ := hconv_one y₂' hs2 a₂ ha20 ha21
      refine ⟨b₁, b₂, hb10, hb11, hb20, hb21, N6_4.eq_of_trace
        (N4_5B.simple_part (hinv_simple hs1) hb10.le hb11 le_rfl)
        (N4_5B.simple_part (hinv_simple hs2) hb20.le hb21 le_rfl) ?_ ?_ ?_, ?_⟩
      · rw [htr1_hi, htr2_hi, hpeq]
      · rw [N1_1J.part_start, N1_1J.part_start, hrun1, hrun2]
        have := congrArg Curve.finish hpeq
        rw [N1_1J.part_finish, N1_1J.part_finish] at this; rw [this]
      · rw [N1_1J.part_finish, N1_1J.part_finish]
        change (invertEnds y₁').finish = (invertEnds y₂').finish
        rw [hfin1, hfin2]
        have := congrArg Curve.start hpeq
        rw [N1_1J.part_start, N1_1J.part_start] at this
        change mirror (exchange (y₁'.run 0)) = mirror (exchange (y₂'.run 0))
        rw [this]
      · rw [htr1_lo, htr2_lo, ← image_union, ← hinv_left_ray, Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
        have heq : z = w := (mirror_injective.comp N7_1C.exchange_injective) hzw.symm
        exact Set.disjoint_left.1 hdisj hz (heq ▸ hw)
    exact hJ'_pos.trans_le ((measure_mono hpre_sub).trans (Measure.le_map_apply hTm.aemeasurable _))
  exact ⟨J, inferInstance, hJ_fst, hJ_snd, hJ_pos⟩

end IGBlueprint.Lib.N6_5
