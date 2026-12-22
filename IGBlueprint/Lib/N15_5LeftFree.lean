import IGBlueprint.Lib.N3_2Conjugate
import IGBlueprint.Lib.N3_2Join
import IGBlueprint.Lib.N5_1Full

/-!
# Node 15.5: left-free adjacent chords, mirror conjugation of incident charts, and free holder draws

For `narrow K` (`4 < K < 8`), `k := dual K` lies in `(2, 4)`, and for `r ∈ Ioc (-2) (-k/2)` the
left weight `-2 - r` of `adjLaw k (-2 - r) r` is at least `avoid k = k/2 - 2`. Consequently,
almost every sample avoids the entire negative real ray (`FreeLeft`), its incident pocket at `-1`
satisfies `ofChord` with full negative ray base, and `mirror` conjugates normalized incident
charts between the two shores.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N15_5

open IGBlueprint IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### Parameter inequalities for `narrow K` and `r ∈ Ioc (-2) (-dual K / 2)` -/

theorem dual_gt_two {K : ℝ} (hK : narrow K) : 2 < dual K := by
  unfold dual
  rw [lt_div_iff₀ (by linarith [hK.1])]
  linarith [hK.2]

theorem dual_lt_four {K : ℝ} (hK : narrow K) : dual K < 4 := by
  unfold dual
  rw [div_lt_iff₀ (by linarith [hK.1])]
  linarith [hK.1]

theorem flowing_dual {K : ℝ} (hK : narrow K) : flowing (dual K) :=
  ⟨by linarith [dual_gt_two hK], dual_lt_four hK⟩

theorem ordinary_dual {K : ℝ} (hK : narrow K) : ordinary (dual K) :=
  ⟨(flowing_dual hK).1, (flowing_dual hK).2.le⟩

theorem neg_two_lt_m {K : ℝ} (hK : narrow K) : -2 < dual K - 4 := by
  linarith [dual_gt_two hK]

theorem m_lt_zero {K : ℝ} (hK : narrow K) : dual K - 4 < 0 := by
  linarith [dual_lt_four hK]

theorem avoid_le_neg_two_sub {K r : ℝ} (hr : r ≤ -dual K / 2) :
    avoid (dual K) ≤ -2 - r := by
  unfold avoid
  linarith

theorem neg_two_lt_neg_two_sub {K r : ℝ} (hK : narrow K) (hr : r ≤ -dual K / 2) :
    -2 < -2 - r := by
  linarith [dual_gt_two hK]

theorem neg_two_lt_neg_k_sub {K r : ℝ} (hK : narrow K) (hr : r ≤ -dual K / 2) :
    -2 < -dual K - r := by
  linarith [dual_lt_four hK]

theorem neg_two_lt_r_add_k_sub_two {K r : ℝ} (hK : narrow K) (hr : -2 < r) :
    -2 < r + dual K - 2 := by
  linarith [dual_gt_two hK]

theorem r_add_k_sub_two_lt_avoid {K r : ℝ} (hr : r < -dual K / 2) :
    r + dual K - 2 < avoid (dual K) := by
  unfold avoid
  linarith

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

/-- An adjacent chord with left weight `≥ avoid k` is almost surely `FreeLeft`. -/
theorem ae_freeLeft_adj {k a b : ℝ} (hk : ordinary k) (ha : avoid k ≤ a) (hb : -2 < b) :
    ∀ᵐ c ∂adjLaw k a b, FreeLeft c := by
  have ha' : -2 < a := by
    have : -2 < avoid k := by unfold avoid; linarith [hk.1]
    linarith
  have hleg : (Word.adjacent a b).legal := legal_adjacent ha' hb
  have hJ : OpenReading (Word.adjacent a b) .left (Iio 0) a :=
    ⟨isOpen_Iio, isConnected_Iio, fun x hx => by
        show 0 < Side.left.sign * x
        simp only [Side.sign]
        linarith [show x < 0 from hx],
      fun _ _ => cum_adjacent_side _ _ _ (abs_nonneg _)⟩
  have h51 := N5_1Full.n5_1_full _ _ _ _ _ hk (N5_2.ready_of_legal hleg) hJ ha
  filter_upwards [good_adjacent hk ha' hb, h51] with c hc hdis
  refine ⟨hc.1, hc.2, ?_⟩
  convert hdis using 1
  ext x
  simp [Side.ray, Side.sign]

/-- An adjacent chord with right weight `≥ avoid k` is almost surely `Free`. -/
theorem ae_free_adj {k a b : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : avoid k ≤ b) :
    ∀ᵐ c ∂adjLaw k a b, Free c := by
  have hb' : -2 < b := by
    have : -2 < avoid k := by unfold avoid; linarith [hk.1]
    linarith
  have hleg : (Word.adjacent a b).legal := legal_adjacent ha hb'
  have hJ : OpenReading (Word.adjacent a b) .right (Ioi 0) b :=
    ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => by
        show 0 < Side.right.sign * x
        simp only [Side.sign]
        linarith [show 0 < x from hx],
      fun _ _ => cum_adjacent_side _ _ _ (abs_nonneg _)⟩
  have h51 := N5_1Full.n5_1_full _ _ _ _ _ hk (N5_2.ready_of_legal hleg) hJ hb
  filter_upwards [good_adjacent hk ha hb', h51] with c hc hdis
  refine ⟨hc.1, hc.2, ?_⟩
  convert hdis using 1
  ext x
  simp [Side.ray, Side.sign]

/-! ### Mirror action on curves and normalized incident charts -/

theorem mirror_real (x : ℝ) : mirror (realPt x) = realPt (-x) := by
  unfold realPt
  rw [N1_1.mirror_pt]
  simp

theorem mirror_zero : mirror (pt 0) = pt 0 := by
  rw [N1_1.mirror_pt]
  simp

theorem mirror_upper {z : ℂ} (hz : z ∈ H) : -conj z ∈ H := by
  show 0 < (-conj z).im
  simp only [Complex.neg_im, Complex.conj_im, neg_neg]
  exact hz

theorem mirror_half : MapsTo mirror half half := by
  rintro _ ⟨z, hz, rfl⟩
  rw [N1_1.mirror_pt]
  exact N6_6.pt_mem_half (mirror_upper hz)

theorem mirror_ray {s : Side} {t : ℝ} (ht : t ∈ s.ray) : -t ∈ s.opp.ray := by
  cases s <;> simpa [Side.ray, Side.sign, Side.opp] using ht

theorem mirror_map_raw (c : Curve) :
    c.map mirror = Curve.ofRaw (N1_1.rawMap N1_1.iso_mirror c.rep) := by
  rw [N1_1.map_eq_cmap N1_1.iso_mirror]
  conv_lhs => rw [← N17_2Chart.ofRaw_rep c]
  rw [N1_1.cmap_ofRaw]

theorem mirror_invol_curve (c : Curve) : (c.map mirror).map mirror = c := by
  rw [N1_1.map_eq_cmap N1_1.iso_mirror, N1_1.map_eq_cmap N1_1.iso_mirror]
  exact N1_1.cmap_invol N1_1.iso_mirror N1_1.mirror_mirror c

theorem trace_mirror (c : Curve) : (c.map mirror).trace = mirror '' c.trace := by
  rw [mirror_map_raw, N19_2.trace_ofRaw, N7_1C.trace_eq_range]
  ext z
  simp only [mem_range, N1_1.rawMap_apply, mem_image]
  exact ⟨fun ⟨u, hu⟩ => ⟨c.rep u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ => ⟨u, hu⟩⟩

theorem mirror_trace_iff {c : Curve} {z : Sph} : mirror z ∈ (c.map mirror).trace ↔ z ∈ c.trace := by
  rw [trace_mirror]
  constructor
  · rintro ⟨x, hx, he⟩
    have := congrArg mirror he
    rw [N1_1.mirror_mirror, N1_1.mirror_mirror] at this
    exact this ▸ hx
  · exact fun h => ⟨z, h, rfl⟩

theorem mirror_simple {c : Curve} (hc : c.Simple) : (c.map mirror).Simple := by
  rw [mirror_map_raw]
  refine N4_5B.simple_ofRaw fun a b he => N7_1C.injective_rep hc ?_
  have := congrArg mirror he
  simpa only [N1_1.rawMap_apply, N1_1.mirror_mirror] using this

theorem mirror_halfChord {c : Curve} (hc : halfChord c) : halfChord (c.map mirror) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mirror_map_raw, N4_3Rep.start_ofRaw, N1_1.rawMap_apply, N7_1C.rep_zero]
    change mirror c.start = pt 0
    rw [hc.1, mirror_zero]
  · rw [mirror_map_raw, N4_3Rep.finish_ofRaw, N1_1.rawMap_apply, N7_1C.rep_one]
    change mirror c.finish = pole
    rw [hc.2.1, N1_1.mirror_pole]
  · rw [trace_mirror]
    exact (mapsTo_mirror.mono_left hc.2.2).image_subset

theorem FreeLeft.mirror_free {c : Curve} (hc : FreeLeft c) : Free (c.map mirror) := by
  refine ⟨mirror_simple hc.1, mirror_halfChord hc.2.1, Set.disjoint_left.2 ?_⟩
  intro t ht hy
  apply Set.disjoint_left.1 hc.2.2 _ (mirror_ray hy)
  change realPt (-t) ∈ c.trace
  rw [← mirror_real t, ← mirror_trace_iff, N1_1.mirror_mirror]
  exact ht

theorem Free.mirror_freeLeft {c : Curve} (hc : Free c) : FreeLeft (c.map mirror) := by
  refine ⟨mirror_simple hc.1, mirror_halfChord hc.2.1, Set.disjoint_left.2 ?_⟩
  intro t ht hy
  apply Set.disjoint_left.1 hc.2.2 _ (mirror_ray hy)
  change realPt (-t) ∈ c.trace
  rw [← mirror_real t, ← mirror_trace_iff, N1_1.mirror_mirror]
  exact ht

theorem Fit.mirrored {c : Curve} {s : Side} {f : SphereMap} (h : Fit c s f) :
    Fit (c.map mirror) s.opp (mirror ∘ f ∘ mirror) := by
  have hi : InjOn (mirror ∘ f ∘ mirror) (closure half) := by
    intro x hx y hy he
    have he1 : f (mirror x) = f (mirror y) := by
      have := congrArg mirror he
      simpa only [Function.comp_apply, N1_1.mirror_mirror] using this
    have he2 := h.inj (mapsTo_mirror hx) (mapsTo_mirror hy) he1
    have := congrArg mirror he2
    simpa only [N1_1.mirror_mirror] using this
  have h₀ : realPt 0 = pt 0 := by simp [realPt]
  refine ⟨?_, hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let u : ℂ → ℂ := fun z => -conj (localCoord f (-conj z))
    have hd : DifferentiableOn ℂ u H := by
      intro z hz
      have hmz : -conj z ∈ H := mirror_upper hz
      have hu := h.upper hmz
      have he : DifferentiableAt ℂ (localCoord f) (-conj z) :=
        h.ext.1.2.2.2.2 (-conj z) (N6_6.pt_mem_half hmz)
          (by rw [hu.2]; exact OnePoint.coe_ne_infty _)
      have he' : DifferentiableAt ℂ (fun w : ℂ => localCoord f (-w)) (conj z) :=
        he.comp (conj z) differentiableAt_id.neg
      have hc : DifferentiableAt ℂ (conj ∘ (fun w : ℂ => localCoord f (-w)) ∘ conj) z :=
        differentiableAt_conj_conj_iff.2 he'
      exact hc.neg.differentiableWithinAt
    refine ext_of_upper hd ?_ (continuous_mirror.comp_continuousOn
      (h.ext.2.comp continuous_mirror.continuousOn mapsTo_mirror)) hi
    intro z hz
    have hu := h.upper (mirror_upper hz)
    change mirror (f (mirror (pt z))) = pt (-conj (localCoord f (-conj z)))
    rw [N1_1.mirror_pt]
    change mirror (f (pt (-conj z))) = _
    rw [hu.2, N1_1.mirror_pt]
    rfl
  · rintro _ ⟨w, hw, rfl⟩
    have a := h.inside (mem_image_of_mem _ (mirror_half hw))
    exact ⟨mirror_half a.1, fun hx => a.2 (mirror_trace_iff.mp hx)⟩
  · intro x hx
    rw [Function.comp_apply, Function.comp_apply, mirror_real x]
    have hrx : -x ∈ s.ray := by
      have := mirror_ray hx
      cases s <;> simpa [Side.opp] using this
    have a := h.shore (-x) hrx
    refine ⟨fun hz => a.1 ?_, fun hz => a.2 (mirror_trace_iff.mp hz)⟩
    have := mirror_half hz
    simpa only [N1_1.mirror_mirror] using this
  · intro x hx
    rw [Function.comp_apply, Function.comp_apply, mirror_real x, mirror_trace_iff]
    have hrx : -x ∈ s.opp.ray := by
      have := mirror_ray hx
      cases s <;> simpa [Side.opp] using this
    exact h.opposite (-x) hrx
  · rw [Function.comp_apply, Function.comp_apply, h₀, mirror_zero, ← h₀, mirror_trace_iff]
    exact h.entry
  · rw [Function.comp_apply, Function.comp_apply, N1_1.mirror_pole, mirror_trace_iff]
    exact h.exit
  · have e1 : mirror (realPt s.opp.sign) = realPt s.sign := by
      rw [mirror_real]
      cases s <;> simp [Side.opp, Side.sign]
    have e2 : mirror (realPt s.sign) = realPt s.opp.sign := by
      rw [mirror_real]
      cases s <;> simp [Side.opp, Side.sign]
    rw [Function.comp_apply, Function.comp_apply, e1, h.mark, e2]

theorem mirror_conjugate_chart {c : Curve} {s : Side} {p q : Pocket}
    (hp : N9_8.ispec c s.sign p) (hq : N9_8.ispec (c.map mirror) s.opp.sign q) :
    EqOn q.chart (mirror ∘ p.chart ∘ mirror) (closure half) :=
  (wallChart_and_fit hq).2.unique (Fit.mirrored (wallChart_and_fit hp).2)

theorem mirror_conjugate_chart_right {c : Curve} (hc : Free c) :
    EqOn (incident (c.map mirror) (-1)).chart
      (mirror ∘ (incident c 1).chart ∘ mirror) (closure half) :=
  mirror_conjugate_chart (s := .right) hc.spec (Free.mirror_freeLeft hc).spec

theorem mirror_conjugate_chart_left {c : Curve} (hc : FreeLeft c) :
    EqOn (incident (c.map mirror) 1).chart
      (mirror ∘ (incident c (-1)).chart ∘ mirror) (closure half) :=
  mirror_conjugate_chart (s := .left) hc.spec hc.mirror_free.spec

/-! ### General free-shore `holderDraw` identification for adjacent words -/

theorem free_left_holder {k a c b : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : -2 < b)
    {R : Curve} (hR : FreeLeft R) :
    HolderLaw k (Word.adjacent a c) .left b R (inChart (incident R (-1)).chart (adjLaw k a b)) := by
  let p := incident R (-1)
  have hp : N9_8.ispec R (-1) p := hR.spec
  have hs : p.side = .left := hR.side_eq
  haveI : IsProbabilityMeasure (adjLaw k a b) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure (inChart p.chart (adjLaw k a b)) := by unfold inChart; infer_instance
  refine ⟨inferInstance, free_pasted_ae hR.2.2 hR.1 hR.2.1 hp.1 hs hk ha hb, ?_, ?_⟩
  · intro q hq ht
    refine ⟨Word.adjacent a b, ⟨ordered_adj _ _, ?_, ?_⟩, ?_⟩
    · intro r hr
      rw [ht, cum_adjacent_side _ _ _ hr]
      rfl
    · intro x hx
      unfold Pocket.read
      rw [ht, cum_adjacent_side _ _ _ (abs_nonneg _), cum_adjacent_side _ _ _ (abs_nonneg _)]
      rfl
    · rw [free_chart_law hR.2.2 hR.1 hR.2.1 hp.1 hs hk.1 hq ht]
      exact free_branch_law hR.2.2 hR.1 hR.2.1 hq ht hk ha hb
  · intro n q hq hi
    haveI : Subsingleton (Fin n) :=
      ⟨fun i j => hi (free_domain hR.2.2 (hq i).1 (hq i).2 (hq j).1 (hq j).2)⟩
    exact iIndepFun.of_subsingleton

theorem free_left_draw {k a c b : ℝ} (hk : 0 < k) {R : Curve} (hR : FreeLeft R)
    {P : Measure Curve} (hl : HolderLaw k (Word.adjacent a c) .left b R P) :
    P = inChart (incident R (-1)).chart (adjLaw k a b) := by
  let p := incident R (-1)
  have hp : N9_8.ispec R (-1) p := hR.spec
  have hside : p.side = .left := hR.side_eq
  have hfl := hR.first_last
  have hcomp : (fun y => (p.branch y).map p.chart) =ᵐ[P] id := by
    filter_upwards [hl.2.1] with y hy
    exact N14_1.map_branch hp.1 hfl hR.2.1.1 hR.2.1.2.1 hy.2.1 hy.1.1 hy.1.2.1
      (hy.2.2.2.1 p hp.1 hside)
  obtain ⟨v, hv, h⟩ := hl.2.2.1 p hp.1 hside
  have he := branch_adjacent hk (a := a) (fun r hr => by
    rw [hside, cum_adjacent_side _ _ _ hr]; rfl) hv
  rw [hside] at he
  simp only [Side.select, reduceCtorEq, ↓reduceIte] at he
  rw [he] at h
  have hm : AEMeasurable (fun y : Curve => y.map p.chart) (P.map p.branch) := by
    rw [h.2]
    exact N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp.1.2.2.2.2.1.1.1.2
      (ae_trace hk (ordered_adj _ _))
  rw [inChart, ← h.2, AEMeasurable.map_map_of_aemeasurable hm h.1]
  exact (Measure.map_congr hcomp).trans Measure.map_id |>.symm

theorem free_left_holderDraw {k a c b : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : -2 < b)
    {R : Curve} (hR : FreeLeft R) :
    holderDraw k (Word.adjacent a c) .left b R = inChart (incident R (-1)).chart (adjLaw k a b) :=
  free_left_draw hk.1 hR (Classical.epsilon_spec ⟨_, free_left_holder (c := c) hk ha hb hR⟩)

theorem free_right_holder {k a c b : ℝ} (hk : ordinary k) (hc : -2 < c) (hb : -2 < b)
    {L : Curve} (hL : Free L) :
    HolderLaw k (Word.adjacent a c) .right b L (inChart (incident L 1).chart (adjLaw k b c)) := by
  let p := incident L 1
  have hp : N9_8.ispec L 1 p := hL.spec
  have hs : p.side = .right :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by norm_num [Side.sign])
  haveI : IsProbabilityMeasure (adjLaw k b c) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure (inChart p.chart (adjLaw k b c)) := by unfold inChart; infer_instance
  refine ⟨inferInstance, free_pasted_ae hL.2.2 hL.1 hL.2.1 hp.1 hs hk hb hc, ?_, ?_⟩
  · intro q hq ht
    refine ⟨Word.adjacent b c, ⟨ordered_adj _ _, ?_, ?_⟩, ?_⟩
    · intro r hr
      rw [ht, cum_adjacent_side _ _ _ hr]
      rfl
    · intro x hx
      unfold Pocket.read
      rw [ht, cum_adjacent_side _ _ _ (abs_nonneg _), cum_adjacent_side _ _ _ (abs_nonneg _)]
      rfl
    · rw [free_chart_law hL.2.2 hL.1 hL.2.1 hp.1 hs hk.1 hq ht]
      exact free_branch_law hL.2.2 hL.1 hL.2.1 hq ht hk hb hc
  · intro n q hq hi
    haveI : Subsingleton (Fin n) :=
      ⟨fun i j => hi (free_domain hL.2.2 (hq i).1 (hq i).2 (hq j).1 (hq j).2)⟩
    exact iIndepFun.of_subsingleton

theorem free_right_draw {k a c b : ℝ} (hk : 0 < k) {L : Curve} (hL : Free L)
    {P : Measure Curve} (hl : HolderLaw k (Word.adjacent a c) .right b L P) :
    P = inChart (incident L 1).chart (adjLaw k b c) := by
  let p := incident L 1
  have hp : N9_8.ispec L 1 p := hL.spec
  have hside : p.side = .right :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by norm_num [Side.sign])
  have hfl := N14_1.first_last hL.1 hL.2.1.1 hL.2.1.2.1 hp.1 (by rw [hside]; exact hL.2.2)
  have hcomp : (fun y => (p.branch y).map p.chart) =ᵐ[P] id := by
    filter_upwards [hl.2.1] with y hy
    exact N14_1.map_branch hp.1 hfl hL.2.1.1 hL.2.1.2.1 hy.2.1 hy.1.1 hy.1.2.1
      (hy.2.2.2.1 p hp.1 hside)
  obtain ⟨v, hv, h⟩ := hl.2.2.1 p hp.1 hside
  have he := branch_adjacent hk (a := c) (fun r hr => by
    rw [hside, cum_adjacent_side _ _ _ hr]; rfl) hv
  rw [hside] at he
  simp only [Side.select, reduceCtorEq, ↓reduceIte] at he
  rw [he] at h
  have hm : AEMeasurable (fun y : Curve => y.map p.chart) (P.map p.branch) := by
    rw [h.2]
    exact N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp.1.2.2.2.2.1.1.1.2
      (ae_trace hk (ordered_adj _ _))
  rw [inChart, ← h.2, AEMeasurable.map_map_of_aemeasurable hm h.1]
  exact (Measure.map_congr hcomp).trans Measure.map_id |>.symm

theorem free_right_holderDraw {k a c b : ℝ} (hk : ordinary k) (hc : -2 < c) (hb : -2 < b)
    {L : Curve} (hL : Free L) :
    holderDraw k (Word.adjacent a c) .right b L = inChart (incident L 1).chart (adjLaw k b c) :=
  free_right_draw hk.1 hL (Classical.epsilon_spec ⟨_, free_right_holder (a := a) hk hc hb hL⟩)

end IGBlueprint.Lib.N15_5
