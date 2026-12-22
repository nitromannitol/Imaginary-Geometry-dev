import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N6_6Compose
import IGBlueprint.Lib.N3_2SampleRead

/-!
# Node 6.5, part 4: pocket exchange, unmarked holder reversal, and mirror symmetry

* `changeEnds_changeEnds`: `changeEnds (changeEnds c) = c`.
* `ispec_exchange_chart`, `branch_changeEnds_ispec`: for `N9_8.ispec c x p` and
  `N9_8.ispec (changeEnds c) (-x⁻¹) q`, `EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half)`
  and `q.branch (changeEnds y) = changeEnds (p.branch y)`.
* `pasted_changeEnds`, `holder_changeEnds`: `changeEnds` preserves `Pasted` and `Holder`
  (flipping the side and checking the word).
* `reverseLaw_holderDraw_unmarked`: if `w` has no nonzero marks on side `s`, then under `n3_2`,
  `reverseLaw (holderDraw k w s b c) = holderDraw k w.check s.opp b (changeEnds c)`.
* Mirror symmetry: `changeEnds_mirror`, `sideD_mirror`, `sideTilt_swap`, `holder_mirror`,
  `pasted_mirror`, `holderDraw_mirror`, and `componentProduct_left` (mirrored `n6_6`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N6_5

open IGBlueprint IGBlueprint.Lib

/-! ### `changeEnds` involution and pocket exchange -/

theorem changeEnds_changeEnds (c : Curve) : changeEnds (changeEnds c) = c := by
  unfold changeEnds
  rw [N17_2Rev.rev_eq (c := c), N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)
    N17_2Rev.continuous_exchange.continuousOn]
  rw [N17_2Rev.rev_ofRaw, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)
    N17_2Rev.continuous_exchange.continuousOn]
  have hcomp : N17_2Chart.comp exchange
      (N17_2Rev.revRaw (N17_2Chart.comp exchange (N17_2Rev.revRaw c.rep)
        N17_2Rev.continuous_exchange.continuousOn (fun _ => mem_univ _)))
      N17_2Rev.continuous_exchange.continuousOn (fun _ => mem_univ _) = c.rep := by
    ext u
    simp only [N17_2Chart.comp, N17_2Rev.revRaw, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
      Function.comp_apply, unitInterval.symm_symm, N3_2.exchange_exchange]
  rw [hcomp, N17_2Chart.ofRaw_rep]

theorem reverseLaw_reverseLaw (μ : Measure Curve) : reverseLaw (reverseLaw μ) = μ := by
  unfold reverseLaw
  rw [Measure.map_map N17_2Rev.measurable_changeEnds N17_2Rev.measurable_changeEnds]
  have h : changeEnds ∘ changeEnds = id := funext changeEnds_changeEnds
  rw [h, Measure.map_id]

theorem halfChord_changeEnds {c : Curve} (hc : halfChord c) : halfChord (changeEnds c) := by
  refine ⟨?_, ?_, N17_2Ends.trace_changeEnds_subset hc.2.2⟩
  · rw [N17_2Ends.start_changeEnds, hc.2.1, N17_2Ends.exchange_pole]
  · rw [N17_2Ends.finish_changeEnds, hc.1, N17_2Ends.exchange_pt_zero]

theorem exchange_realPt {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  unfold realPt
  rw [N6_3.exchange_pt (by exact_mod_cast hx)]
  congr 1
  push_cast
  rfl

theorem exchange_mapsTo_closure_half : MapsTo exchange (closure half) (closure half) :=
  (show MapsTo exchange half half from fun _ hz => N17_2Raw.mapsTo_exchange_half hz).closure
    N17_2Rev.continuous_exchange

theorem exchange_physicalRay (s : Side) :
    exchange '' s.physicalRay = s.opp.physicalRay := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
    rw [exchange_realPt hx0]
    refine ⟨-x⁻¹, ?_, rfl⟩
    cases s with
    | left =>
      have : (0 : ℝ) < (-1 : ℝ) * x := hx
      show 0 < (1 : ℝ) * (-x⁻¹)
      rw [one_mul, neg_pos, inv_lt_zero]; linarith
    | right =>
      have : (0 : ℝ) < (1 : ℝ) * x := hx
      show 0 < (-1 : ℝ) * (-x⁻¹)
      rw [neg_one_mul, neg_neg, inv_pos]; linarith
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
    refine ⟨realPt (-x⁻¹), ⟨-x⁻¹, ?_, rfl⟩, ?_⟩
    · cases s with
      | left =>
        have : (0 : ℝ) < (1 : ℝ) * x := hx
        show 0 < (-1 : ℝ) * (-x⁻¹)
        rw [neg_one_mul, neg_neg, inv_pos]; linarith
      | right =>
        have : (0 : ℝ) < (-1 : ℝ) * x := hx
        show 0 < (1 : ℝ) * (-x⁻¹)
        rw [one_mul, neg_pos, inv_lt_zero]; linarith
    · rw [exchange_realPt (neg_ne_zero.2 (inv_ne_zero hx0))]
      simp

/-- Conformal `Extended` property for `exchange ∘ p.chart ∘ exchange` on the flipped pocket domain. -/
theorem extended_exchange_conj {c : Curve} {p q : Pocket} (hp : p.ofChord c)
    (hq : q.ofChord (changeEnds c)) (hdom : exchange '' onSphere p.dom = onSphere q.dom) :
    Extended (exchange ∘ p.chart ∘ exchange) half (onSphere q.dom) := by
  have hpU := hp.2.2.2.2.1.1.1
  have hex := N17_2Rev.continuous_exchange
  have hex_half : BijOn exchange half half := by
    refine ⟨fun _ hz => N17_2Raw.mapsTo_exchange_half hz,
      fun _ _ _ _ h => N7_1C.exchange_injective h,
      fun y hy => ⟨exchange y, N17_2Raw.mapsTo_exchange_half hy, N3_2.exchange_exchange y⟩⟩
  refine ⟨⟨hpU.1.1, N6_6Region.dom_region hq, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hdom]
    refine ⟨fun z hz => mem_image_of_mem _ (hpU.1.2.2.1.mapsTo (hex_half.mapsTo hz)),
      fun z hz w hw h => N7_1C.exchange_injective
        (hpU.1.2.2.1.injOn (hex_half.mapsTo hz) (hex_half.mapsTo hw) (N7_1C.exchange_injective h)),
      fun y hy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, hv, rfl⟩ := hpU.1.2.2.1.surjOn hu
    exact ⟨exchange v, hex_half.mapsTo hv, by simp [Function.comp_apply, N3_2.exchange_exchange]⟩
  · exact hex.comp_continuousOn
      (hpU.1.2.2.2.1.comp hex.continuousOn fun _ hz => N17_2Raw.mapsTo_exchange_half hz)
  · intro z hz hne
    have hzH : z ∈ QuantumZipper.H := N6_6.mem_of_pt_mem_half hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hzH; simp [QuantumZipper.H] at hzH
    have hex_z : exchange (pt z) = pt (-z⁻¹) := N6_3.exchange_pt hz0
    have hmzH : pt (-z⁻¹) ∈ half := hex_z ▸ N17_2Raw.mapsTo_exchange_half hz
    have hdom_mem : p.chart (pt (-z⁻¹)) ∈ onSphere p.dom := hpU.1.2.2.1.mapsTo hmzH
    obtain ⟨w, hw, hw_eq⟩ := hdom_mem
    have hwH : w ∈ QuantumZipper.H := (N9_8.dom_subset hp hw).1
    have hw0 : w ≠ 0 := by intro h; rw [h] at hwH; simp [QuantumZipper.H] at hwH
    have hp_ne : p.chart (pt (-z⁻¹)) ≠ pole := hw_eq ▸ OnePoint.coe_ne_infty w
    have hdiff_p := hpU.1.2.2.2.2 (-z⁻¹) hmzH hp_ne
    have hdiff_inv : DifferentiableAt ℂ (fun u : ℂ => -u⁻¹) z :=
      (differentiableAt_id.inv hz0).neg
    have hcomp_diff : DifferentiableAt ℂ (fun u : ℂ => -(localCoord p.chart (-u⁻¹))⁻¹) z := by
      have hval : localCoord p.chart (-z⁻¹) = w := by
        show value (p.chart (pt (-z⁻¹))) = w
        rw [← hw_eq]; rfl
      exact ((hdiff_p.comp z hdiff_inv).inv (by simpa [Function.comp_apply, hval] using hw0)).neg
    refine hcomp_diff.congr_of_eventuallyEq ?_
    filter_upwards [N4_5.isOpen_QH.mem_nhds hzH] with u hu
    have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp [QuantumZipper.H] at hu
    have hu_ex : exchange (pt u) = pt (-u⁻¹) := N6_3.exchange_pt hu0
    have hu_dom : p.chart (pt (-u⁻¹)) ∈ onSphere p.dom :=
      hpU.1.2.2.1.mapsTo (hu_ex ▸ N17_2Raw.mapsTo_exchange_half (N6_6.pt_mem_half hu))
    obtain ⟨wu, hwu, hwu_eq⟩ := hu_dom
    have hwu0 : wu ≠ 0 := by
      have hwuH : wu ∈ QuantumZipper.H := (N9_8.dom_subset hp hwu).1
      intro h; rw [h] at hwuH; simp [QuantumZipper.H] at hwuH
    change value (exchange (p.chart (exchange (pt u)))) = -(value (p.chart (pt (-u⁻¹))))⁻¹
    rw [hu_ex, ← hwu_eq, N6_3.exchange_pt hwu0]
    rfl
  · exact hex.comp_continuousOn (hpU.2.comp hex.continuousOn exchange_mapsTo_closure_half)

/-- For incident pockets `p` of `c` at `x` and `q` of `changeEnds c` at `-x⁻¹`,
`q.chart = exchange ∘ p.chart ∘ exchange` on `closure half`. -/
theorem ispec_exchange_chart {c : Curve} {x : ℝ} {p q : Pocket} (hp : N9_8.ispec c x p)
    (hq : N9_8.ispec (changeEnds c) (-x⁻¹) q) :
    EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half) := by
  have hx0 : x ≠ 0 := by
    have := N6_6.ispec_sign hp
    rintro rfl; simp at this
  have hdom : exchange '' onSphere p.dom = onSphere q.dom :=
    N6_6Exchange.flip_dom hp hq (exchange_realPt hx0)
  have hext := extended_exchange_conj hp.1 hq.1 hdom
  have hside : q.side = p.side.opp := by
    refine N6_6.side_eq_of_sign (N6_6.ispec_sign hq) ?_
    have h1 := N6_6.ispec_sign hp
    cases hp_s : p.side with
    | left =>
      rw [hp_s] at h1
      have : (0 : ℝ) < (-1 : ℝ) * x := h1
      show 0 < (1 : ℝ) * (-x⁻¹)
      rw [one_mul, neg_pos, inv_lt_zero]; linarith
    | right =>
      rw [hp_s] at h1
      have : (0 : ℝ) < (1 : ℝ) * x := h1
      show 0 < (-1 : ℝ) * (-x⁻¹)
      rw [neg_one_mul, neg_neg, inv_pos]; linarith
  have hqc := hq.1.2.2.2.2.1
  refine EqOn.symm (N6_6.eqOn_of_signs (σ := q.side.sign) (T := (changeEnds c).trace)
    (N6_6.sign_mul_self _) hext hqc.1.1 hqc.2
    (fun _ hu => by obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · intro t ht hmem
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht
    rw [Function.comp_apply, Function.comp_apply, N6_6Pocket.trace_changeEnds,
      N6_6Exchange.flip_mem] at hmem
    have hray : exchange (realPt t) ∈ p.side.physicalRay := by
      have h1 : realPt t ∈ q.side.physicalRay := N9_8.mem_physicalRay.2 ht
      have h2 := exchange_physicalRay q.side
      have hmem' : exchange (realPt t) ∈ q.side.opp.physicalRay := h2 ▸ mem_image_of_mem _ h1
      rwa [hside, show p.side.opp.opp = p.side by cases p.side <;> rfl] at hmem'
    exact Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 ⟨exchange (realPt t), hray, rfl⟩ hmem
  · intro t ht
    rw [Function.comp_apply, Function.comp_apply, N6_6Pocket.trace_changeEnds,
      N6_6Exchange.flip_mem]
    have h1 : realPt t ∈ q.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign]; linarith)
    have h2 : exchange (realPt t) ∈ p.side.opp.physicalRay := by
      have hm : exchange (realPt t) ∈ q.side.opp.opp.physicalRay :=
        (exchange_physicalRay q.side.opp) ▸ mem_image_of_mem _ h1
      rwa [show q.side.opp.opp = q.side by cases q.side <;> rfl, hside] at hm
    have hb : p.chart (exchange (realPt t)) ∈ bank p.chart p.side.opp := ⟨_, h2, rfl⟩
    rw [hp.1.2.2.2.2.2.2.2.1] at hb
    exact N9_8.openTrace_part_subset c _ _ hb
  · intro t ht hmem
    exact Set.disjoint_left.1 hq.1.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩ hmem
  · intro t ht
    have hm : realPt t ∈ q.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign]; linarith)
    have hb : q.chart (realPt t) ∈ bank q.chart q.side.opp := ⟨_, hm, rfl⟩
    rw [hq.1.2.2.2.2.2.2.2.1] at hb
    exact N9_8.openTrace_part_subset _ _ _ hb
  · rw [hqc.1.2.1]
    exact N9_8.run_mem_trace _ _
  · rw [Function.comp_apply, Function.comp_apply, hq.2.2.1, hside, N6_6.opp_sign,
      exchange_realPt (by cases p.side <;> norm_num [Side.sign])]
    have hinv : -((-p.side.sign)⁻¹) = p.side.sign := by cases p.side <;> norm_num [Side.sign]
    rw [hinv, hp.2.2.1, exchange_realPt hx0]

/-- If `q.chart = exchange ∘ p.chart ∘ exchange` on `closure half` and `y` is simple and
follows `p`, then `q.branch (changeEnds y) = changeEnds (p.branch y)`. -/
theorem branch_changeEnds_of_chart {c y : Curve} {p q : Pocket} (hc : c.Simple) (hy : y.Simple)
    (hp : p.ofChord c) (hq : q.ofChord (changeEnds c))
    (hdom : exchange '' onSphere p.dom = onSphere q.dom)
    (hchart : EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half))
    (hf : p.follows y) :
    q.branch (changeEnds y) = changeEnds (p.branch y) := by
  obtain ⟨heq, hxq⟩ := N6_6Exchange.flip_ends hc hp hq hdom
  obtain ⟨hprec, htr_seg⟩ := N6_6Exchange.reverse_segment hy hf.1
  have hfq : q.follows (changeEnds y) := by
    refine ⟨?_, ?_⟩
    · rw [heq, hxq]; exact hprec
    · rw [heq, hxq, htr_seg, ← hdom, N6_6Exchange.flip_closure]
      exact image_mono hf.2
  have hbp := N6_6Branch.branch_geometry hp hy hf
  have hbq := N6_6Branch.branch_geometry hq (N6_6Pocket.simple_changeEnds hy) hfq
  have hch_simp : (changeEnds (p.branch y)).Simple := N6_6Pocket.simple_changeEnds hbp.1
  have hch_start : (changeEnds (p.branch y)).start = pt 0 := by
    rw [N17_2Ends.start_changeEnds, hbp.2.2.1, N17_2Ends.exchange_pole]
  have hch_finish : (changeEnds (p.branch y)).finish = pole := by
    rw [N17_2Ends.finish_changeEnds, hbp.2.1, N17_2Ends.exchange_pt_zero]
  refine N6_4.eq_of_trace hbq.1 hch_simp ?_ (hbq.2.1.trans hch_start.symm)
    (hbq.2.2.1.trans hch_finish.symm)
  -- Compare traces by applying the injective map `q.chart` on `closure half`.
  have hinj : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have htr_left : (q.branch (changeEnds y)).trace ⊆ closure half := hbq.2.2.2.1
  have htr_right : (changeEnds (p.branch y)).trace ⊆ closure half :=
    N17_2Ends.trace_changeEnds_subset hbp.2.2.2.1
  have himg_eq : q.chart '' (q.branch (changeEnds y)).trace =
      q.chart '' (changeEnds (p.branch y)).trace := by
    rw [hbq.2.2.2.2, heq, hxq, htr_seg, N6_6Pocket.trace_changeEnds, ← hbp.2.2.2.2]
    ext z
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨exchange u, ⟨u, hu, rfl⟩, ?_⟩
      rw [hchart (exchange_mapsTo_closure_half (hbp.2.2.2.1 hu)), Function.comp_apply,
        Function.comp_apply, N3_2.exchange_exchange]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [hchart (exchange_mapsTo_closure_half (hbp.2.2.2.1 hu)), Function.comp_apply,
        Function.comp_apply, N3_2.exchange_exchange]
      exact ⟨p.chart u, ⟨u, hu, rfl⟩, rfl⟩
  ext u
  constructor
  · intro hu
    have hmem : q.chart u ∈ q.chart '' (changeEnds (p.branch y)).trace :=
      himg_eq ▸ mem_image_of_mem _ hu
    obtain ⟨v, hv, hvu⟩ := hmem
    rwa [hinj (htr_right hv) (htr_left hu) hvu] at hv
  · intro hu
    have hmem : q.chart u ∈ q.chart '' (q.branch (changeEnds y)).trace :=
      himg_eq.symm ▸ mem_image_of_mem _ hu
    obtain ⟨v, hv, hvu⟩ := hmem
    rwa [hinj (htr_left hv) (htr_right hu) hvu] at hv

theorem set_eq_of_onSphere_eq {A B : Window} (h : onSphere A = onSphere B) :
    points A = points B := by
  ext z
  constructor
  · intro hz
    have hm : pt z ∈ onSphere B := by rw [← h]; exact ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hm
    exact OnePoint.coe_injective hwe ▸ hw
  · intro hz
    have hm : pt z ∈ onSphere A := by rw [h]; exact ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hm
    exact OnePoint.coe_injective hwe ▸ hw

theorem ispec_eqOn_of_chart {c : Curve} {p p' : Pocket} {x : ℝ} (hp : p.ofChord c)
    (hxray : x ∈ p.side.ray) (hpx : p.chart (realPt p.side.sign) = realPt x)
    (hp' : N9_8.ispec c x p') :
    onSphere p'.dom = onSphere p.dom ∧ p'.side = p.side ∧ EqOn p'.chart p.chart (closure half) := by
  have hsign : p.side.sign ∈ p.side.ray := by
    show 0 < p.side.sign * p.side.sign; rw [N6_6.sign_mul_self]; exact one_pos
  have hbase_mem : realPt x ∈ p.base := ⟨realPt p.side.sign, ⟨p.side.sign, hsign, rfl⟩, hpx⟩
  have hx_not : realPt x ∉ c.trace := Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hbase_mem
  have hdom_p : onSphere p'.dom = onSphere p.dom :=
    N6_6Region.region_at (N6_6Region.dom_region hp'.1) (N6_6Region.dom_region hp)
      (N6_6Region.dom_in hp'.1) (N6_6Region.dom_in hp)
      (N6_6Region.dom_closed hp'.1) (N6_6Region.dom_closed hp)
      hx_not (N6_6Region.base_closure hp'.1 hp'.2.1) (N6_6Region.base_closure hp hbase_mem)
  have hside_p' : p'.side = p.side := N6_6.side_eq_of_sign (N6_6.ispec_sign hp') hxray
  have hpc := hp.2.2.2.2.1
  refine ⟨hdom_p, hside_p', N6_6.eqOn_of_signs (σ := p.side.sign) (T := c.trace)
    (N6_6.sign_mul_self _) (hdom_p ▸ hp'.1.2.2.2.2.1.1.1) hpc.1.1 hpc.2
    (fun _ hu => by obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z)
    ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro t ht hmem
    rw [← hside_p'] at ht
    exact Set.disjoint_left.1 hp'.1.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩ hmem
  · intro t ht
    rw [← hside_p'] at ht
    have hm : realPt t ∈ p'.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign]; linarith)
    have hb : p'.chart (realPt t) ∈ bank p'.chart p'.side.opp := ⟨_, hm, rfl⟩
    rw [hp'.1.2.2.2.2.2.2.2.1] at hb
    exact N9_8.openTrace_part_subset c _ _ hb
  · intro t ht hmem
    exact Set.disjoint_left.1 hp.2.2.2.2.2.2.1 ⟨realPt t, N9_8.mem_physicalRay.2 ht, rfl⟩ hmem
  · intro t ht
    have hm : realPt t ∈ p.side.opp.physicalRay :=
      N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign]; linarith)
    have hb : p.chart (realPt t) ∈ bank p.chart p.side.opp := ⟨_, hm, rfl⟩
    rw [hp.2.2.2.2.2.2.2.1] at hb
    exact N9_8.openTrace_part_subset c _ _ hb
  · rw [hpc.1.2.1]
    exact N9_8.run_mem_trace _ _
  · rw [hpx, ← hp'.2.2.1, hside_p']

/-- For any pocket `p` of a simple half-chord `c`, there is a corresponding flipped pocket `q`
of `changeEnds c` with `q.side = p.side.opp`, `onSphere q.dom = exchange '' onSphere p.dom`, and
`EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half)`. -/
theorem exists_exchange_pocket {c : Curve} (hc : c.Simple) (hch : halfChord c) {p : Pocket}
    (hp : p.ofChord c) :
    ∃ q : Pocket, q.ofChord (changeEnds c) ∧ q.side = p.side.opp ∧
      exchange '' onSphere p.dom = onSphere q.dom ∧
      EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half) := by
  have hsign : p.side.sign ∈ p.side.ray := by
    show 0 < p.side.sign * p.side.sign
    rw [N6_6.sign_mul_self]; exact one_pos
  have hbase_mem : p.chart (realPt p.side.sign) ∈ p.base :=
    ⟨realPt p.side.sign, ⟨p.side.sign, hsign, rfl⟩, rfl⟩
  obtain ⟨x, hxray, hpx⟩ := hp.2.2.2.2.2.1 hbase_mem
  have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxray
  have hx_not : realPt x ∉ c.trace :=
    Set.disjoint_left.1 hp.2.2.2.2.2.2.1 (hpx ▸ hbase_mem)
  obtain ⟨p', hp'⟩ := N6_6Pocket.ispec_of_chart hp hsign hpx.symm
  obtain ⟨hdom_p, hside_p', hchart_p'⟩ := ispec_eqOn_of_chart hp hxray hpx.symm hp'
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec_changeEnds hc hch (neg_ne_zero.2 (inv_ne_zero hx0))
    (by rwa [inv_neg, inv_inv, neg_neg])
  have hdom : exchange '' onSphere p.dom = onSphere q.dom := by
    rw [← hdom_p]
    exact N6_6Exchange.flip_dom hp' hq (exchange_realPt hx0)
  have hchart_q := ispec_exchange_chart hp' hq
  have hside_q : q.side = p.side.opp := by
    refine N6_6.side_eq_of_sign (N6_6.ispec_sign hq) ?_
    cases hp_s : p.side with
    | left =>
      rw [hp_s] at hxray
      have : (0 : ℝ) < (-1 : ℝ) * x := hxray
      show 0 < (1 : ℝ) * (-x⁻¹)
      rw [one_mul, neg_pos, inv_lt_zero]; linarith
    | right =>
      rw [hp_s] at hxray
      have : (0 : ℝ) < (1 : ℝ) * x := hxray
      show 0 < (-1 : ℝ) * (-x⁻¹)
      rw [neg_one_mul, neg_neg, inv_pos]; linarith
  refine ⟨q, hq.1, hside_q, hdom, fun z hz => ?_⟩
  rw [hchart_q hz, Function.comp_apply, Function.comp_apply,
    hchart_p' (exchange_mapsTo_closure_half hz)]
  rfl

/-- `changeEnds` preserves `Pasted` (flipping the side). -/
theorem pasted_changeEnds {c y : Curve} {s : Side} (hc : c.Simple) (hch : halfChord c)
    (h : Pasted c y s) : Pasted (changeEnds c) (changeEnds y) s.opp := by
  have hys := h.2.1
  have hcs' := N6_6Pocket.simple_changeEnds hc
  have hch' := halfChord_changeEnds hch
  refine ⟨halfChord_changeEnds h.1, N6_6Pocket.simple_changeEnds hys, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨hzc, hzr⟩
    rw [N6_6Pocket.trace_changeEnds] at hzc ⊢
    obtain ⟨w, hw, rfl⟩ := hzc
    have hwr : w ∈ s.physicalRay := by
      have := exchange_physicalRay s.opp
      have hm : exchange (exchange w) ∈ s.opp.opp.physicalRay := this ▸ mem_image_of_mem _ hzr
      rwa [N3_2.exchange_exchange, show s.opp.opp = s by cases s <;> rfl] at hm
    exact mem_image_of_mem _ (h.2.2.1 w ⟨hw, hwr⟩)
  · intro q hq hqs
    obtain ⟨p, hp, hps, hdom, -⟩ := exists_exchange_pocket hcs' hch' hq
    rw [changeEnds_changeEnds] at hp
    have hps' : p.side = s := by rw [hps, hqs]; cases s <;> rfl
    have hdom' : exchange '' onSphere p.dom = onSphere q.dom := by
      rw [← hdom]
      ext z; simp [N6_6Exchange.flip_mem, N3_2.exchange_exchange]
    obtain ⟨heq, hxq⟩ := N6_6Exchange.flip_ends hc hp hq hdom'
    have hfp := h.2.2.2.1 p hp hps'
    obtain ⟨hprec, htr⟩ := N6_6Exchange.reverse_segment hys hfp.1
    refine ⟨heq ▸ hxq ▸ hprec, ?_⟩
    rw [heq, hxq, htr, ← hdom', N6_6Exchange.flip_closure]
    exact image_mono hfp.2
  · intro q1 q2 hq1 hq1s hq2 hq2s hle
    obtain ⟨p1, hp1, hp1s, hdom1, -⟩ := exists_exchange_pocket hcs' hch' hq1
    obtain ⟨p2, hp2, hp2s, hdom2, -⟩ := exists_exchange_pocket hcs' hch' hq2
    rw [changeEnds_changeEnds] at hp1 hp2
    have hdom1' : exchange '' onSphere p1.dom = onSphere q1.dom := by
      rw [← hdom1]; ext z; simp [N6_6Exchange.flip_mem, N3_2.exchange_exchange]
    have hdom2' : exchange '' onSphere p2.dom = onSphere q2.dom := by
      rw [← hdom2]; ext z; simp [N6_6Exchange.flip_mem, N3_2.exchange_exchange]
    obtain ⟨he1, hx1⟩ := N6_6Exchange.flip_ends hc hp1 hq1 hdom1'
    obtain ⟨he2, hx2⟩ := N6_6Exchange.flip_ends hc hp2 hq2 hdom2'
    -- Compare the reversed clock endpoints `p2.last ≤ p1.first` from `q1.last ≤ q2.first`.
    obtain ⟨f, hf, hsur, hfr⟩ := N6_6Exchange.reverse_clock hc
    have hord : p2.last ≤ p1.first := by
      -- Since `q1.exit = exchange p1.entry` and `q2.entry = exchange p2.exit`,
      -- `f (p1.first) = q1.last ≤ q2.first = f (p2.last)` and `f` is `StrictAnti`, hence `p2.last ≤ p1.first`!
      have ha1 : (⟨p1.first, hp1.1, hp1.2.1.le.trans hp1.2.2.1⟩ : unitInterval) ∈ Set.univ := trivial
      have hb2 : (⟨p2.last, hp2.1.trans hp2.2.1.le, hp2.2.2.1⟩ : unitInterval) ∈ Set.univ := trivial
      have hfq1 : (f ⟨p1.first, hp1.1, hp1.2.1.le.trans hp1.2.2.1⟩ : ℝ) = q1.last := by
        have hrun : (changeEnds c).run (f ⟨p1.first, hp1.1, hp1.2.1.le.trans hp1.2.2.1⟩) =
            (changeEnds c).run q1.last := by
          rw [hfr, ← hp1.2.2.2.2.1.1.2.1]
          change exchange p1.entry = (changeEnds c).run q1.last
          rw [← hx1]
          exact hq1.2.2.2.2.1.1.2.2
        exact hcs' (f _).2 ⟨hq1.1.trans hq1.2.1.le, hq1.2.2.1⟩ hrun
      have hfq2 : (f ⟨p2.last, hp2.1.trans hp2.2.1.le, hp2.2.2.1⟩ : ℝ) = q2.first := by
        have hrun : (changeEnds c).run (f ⟨p2.last, hp2.1.trans hp2.2.1.le, hp2.2.2.1⟩) =
            (changeEnds c).run q2.first := by
          rw [hfr, ← hp2.2.2.2.2.1.1.2.2]
          change exchange p2.exit = (changeEnds c).run q2.first
          rw [← he2]
          exact hq2.2.2.2.2.1.1.2.1
        exact hcs' (f _).2 ⟨hq2.1, hq2.2.1.le.trans hq2.2.2.1⟩ hrun
      have hle' : f ⟨p1.first, hp1.1, hp1.2.1.le.trans hp1.2.2.1⟩ ≤
          f ⟨p2.last, hp2.1.trans hp2.2.1.le, hp2.2.2.1⟩ := by
        change (f _ : ℝ) ≤ (f _ : ℝ)
        rw [hfq1, hfq2]; exact hle
      exact hf.le_iff_ge.1 hle'
    have hprec := h.2.2.2.2.1 p2 p1 hp2 (by rw [hp2s, hq2s]; cases s <;> rfl)
      hp1 (by rw [hp1s, hq1s]; cases s <;> rfl) hord
    rw [hx1, he2]
    exact (N6_6Exchange.reverse_segment hys hprec).1
  · rw [N6_6Pocket.trace_changeEnds]
    refine (image_mono h.2.2.2.2.2).trans ?_
    rw [← N6_6Exchange.flip_closure]
    refine closure_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, ⟨hp, hps⟩, hzp⟩ := mem_iUnion₂.1 hz
    obtain ⟨q, hq, hqs, hdom, -⟩ := exists_exchange_pocket hc hch hp
    obtain ⟨heq, hxq⟩ := N6_6Exchange.flip_ends hc hp hq hdom
    have hfp := h.2.2.2.1 p hp hps
    obtain ⟨-, htr⟩ := N6_6Exchange.reverse_segment hys hfp.1
    refine mem_iUnion₂.2 ⟨q, ⟨hq, hqs.trans (congrArg Side.opp hps)⟩, ?_⟩
    rw [heq, hxq, htr]
    exact mem_image_of_mem _ hzp

/-- **Unmarked holder reversal**: when `w` has no nonzero marks on side `s`, reversing
`holderDraw k w s b c` gives `holderDraw k w.check s.opp b (changeEnds c)`. -/
theorem reverseLaw_holderDraw_unmarked {k b : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    {s : Side} (hno : w.sites s \ {0} = ∅) (hb : -2 < b) {c : Curve} (hc : Holder c s w)
    (h32 : ∀ a b' : ℝ, -2 < a → -2 < b' → AdjacentReversal k a b') :
    reverseLaw (holderDraw k w s b c) = holderDraw k w.check s.opp b (changeEnds c) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hchk_leg : w.check.legal := N7_1K.legal_check hw
  have hH : HolderLaw k w s b c (holderDraw k w s b c) :=
    N6_4.holderLaw_holderDraw hk hw.1 (fun r hr => hw.2 s r hr) hb hc
  have hcs' : (changeEnds c).Simple := N6_6Pocket.simple_changeEnds hc.1
  have hch' : halfChord (changeEnds c) := halfChord_changeEnds hc.2.1
  have hno_int : noRealInterval (changeEnds c) s.opp := by
    unfold noRealInterval
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
    rw [mem_interior] at hy
    obtain ⟨U, hUsub, hUo, hyU⟩ := hy
    have hyray : y ∈ s.opp.ray := (hUsub hyU).2
    have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hyray
    set f : ℝ → ℝ := fun t => -t⁻¹
    have hfcont : ContinuousAt f (-y⁻¹) :=
      (continuousAt_id.inv₀ (neg_ne_zero.2 (inv_ne_zero hy0))).neg
    have hpre : f ⁻¹' U ∈ 𝓝 (-y⁻¹) := hfcont (hUo.mem_nhds (by simp [f, hyU]))
    obtain ⟨V, hVsub, hVo, hVmem⟩ := mem_nhds_iff.1 hpre
    have hVray : V ∩ s.ray ⊆ c.realTrace ∩ s.ray := by
      rintro t ⟨htV, htray⟩
      have ht0 : t ≠ 0 := by rintro rfl; simp [Side.ray] at htray
      have hft : realPt (f t) ∈ (changeEnds c).trace := (hUsub (hVsub htV)).1
      refine ⟨?_, htray⟩
      change realPt t ∈ c.trace
      rw [N6_6Pocket.trace_changeEnds] at hft
      obtain ⟨z, hz, hze⟩ := hft
      have hzt : z = realPt t := by
        have := congrArg exchange hze
        rw [N3_2.exchange_exchange] at this
        rw [this, exchange_realPt (neg_ne_zero.2 (inv_ne_zero ht0))]
        simp [f]
      rwa [← hzt]
    have hray_open : IsOpen s.ray := by
      cases s <;> exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
    have hmem_ray : -y⁻¹ ∈ s.ray := by
      cases s with
      | left =>
        have : (0 : ℝ) < (1 : ℝ) * y := hyray
        show 0 < (-1 : ℝ) * (-y⁻¹); rw [neg_one_mul, neg_neg, inv_pos]; linarith
      | right =>
        have : (0 : ℝ) < (-1 : ℝ) * y := hyray
        show 0 < (1 : ℝ) * (-y⁻¹); rw [one_mul, neg_pos, inv_lt_zero]; linarith
    have hint := interior_maximal hVray (hVo.inter hray_open) ⟨hVmem, hmem_ray⟩
    rw [show interior (c.realTrace ∩ s.ray) = ∅ from hc.2.2.1] at hint
    exact hint
  -- Verify `HolderLaw k w.check s.opp b (changeEnds c) (reverseLaw (holderDraw k w s b c))`.
  have hHL : HolderLaw k w.check s.opp b (changeEnds c) (reverseLaw (holderDraw k w s b c)) := by
    haveI := hH.1
    have hm_ch := N17_2Rev.measurable_changeEnds
    have hprob : IsProbabilityMeasure (reverseLaw (holderDraw k w s b c)) :=
      (Measure.isProbabilityMeasure_map_iff hm_ch.aemeasurable).2 inferInstance
    have hpasted : ∀ᵐ y ∂reverseLaw (holderDraw k w s b c), Pasted (changeEnds c) y s.opp := by
      unfold reverseLaw
      exact N1_1.ae_map_invol hm_ch changeEnds_changeEnds
        (hH.2.1.mono fun y hy => pasted_changeEnds hc.1 hc.2.1 hy)
    have hcum_const : ∀ r : ℝ, 0 ≤ r → w.cum s r = w.total s := fun r hr =>
      cum_eq_total_of_sepMark_none (sepMark_eq_none_iff.2 hno) hr
    have hchk_const : ∀ r : ℝ, 0 ≤ r → w.check.cum s.opp r = w.total s := fun r hr => by
      obtain ⟨u, hu, he⟩ := N7_1K.cum_check w s hr
      rw [he, hcum_const u hu]
    have htot_gt : -2 < w.total s := by
      rw [← hcum_const 0 le_rfl]; exact hw.2 s 0 le_rfl
    -- Helper: map any pocket `q` of `changeEnds c` on side `s.opp` back to its pocket `p` of `c`.
    have hbranch : ∀ q : Pocket, q.ofChord (changeEnds c) → q.side = s.opp →
        ∃ v, q.readsWord w.check v b ∧
          HasLawOn (reverseLaw (holderDraw k w s b c)) q.branch (chordal k v) ∧
          ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧
            exchange '' onSphere p.dom = onSphere q.dom ∧
            (∀ᵐ y ∂holderDraw k w s b c, q.branch (changeEnds y) = changeEnds (p.branch y)) := by
      intro q hq hqs
      obtain ⟨p, hp, hps, hdom, hchart⟩ := exists_exchange_pocket hcs' hch' hq
      rw [changeEnds_changeEnds] at hp
      have hps' : p.side = s := by rw [hps, hqs]; cases s <;> rfl
      have hdom' : exchange '' onSphere p.dom = onSphere q.dom := by
        rw [← hdom]; ext z; simp [N6_6Exchange.flip_mem, N3_2.exchange_exchange]
      have hchart' : EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half) := by
        intro z hz
        have h1 := hchart (exchange_mapsTo_closure_half hz)
        have := congrArg exchange h1
        rw [Function.comp_apply, Function.comp_apply, N3_2.exchange_exchange,
          N3_2.exchange_exchange] at this
        exact this.symm
      have hae_br : ∀ᵐ y ∂holderDraw k w s b c, q.branch (changeEnds y) = changeEnds (p.branch y) := by
        filter_upwards [hH.2.1] with y hy
        exact branch_changeEnds_of_chart hc.1 hy.2.1 hp hq hdom' hchart' (hy.2.2.2.1 p hp hps')
      obtain ⟨v0, hv0_read, hv0_law⟩ := hH.2.2.1 p hp hps'
      -- `v0` has constant cumulatives `w.total s` on side `s` and `b` on side `s.opp`.
      let a_l := s.select (w.total s) b
      let a_r := s.select b (w.total s)
      have hv0_reads_adj : p.readsWord w (Word.adjacent a_l a_r) b := by
        refine ⟨N6_3.ordered_adjacent a_l a_r, fun r hr => ?_, fun x hx => ?_⟩
        · rw [N3_2.cum_adjacent_side a_l a_r p.side.opp hr, hps']
          cases s <;> simp [a_l, a_r, Side.opp, Side.select]
        · rw [N3_2.cum_adjacent_side a_l a_r p.side (abs_nonneg _), Pocket.read, hps',
            hcum_const _ (abs_nonneg _)]
          cases s <;> simp [a_l, a_r, Side.select]
      have hv0_adj : chordal k v0 = adjLaw k a_l a_r :=
        N14_1.chordal_eq_of_cum hk.1 hv0_read.1 (N6_3.ordered_adjacent a_l a_r)
          (N5_3.readsWord_cum_eq hv0_read hv0_reads_adj)
      have hq_reads_adj : q.readsWord w.check (Word.adjacent a_r a_l) b := by
        refine ⟨N6_3.ordered_adjacent a_r a_l, fun r hr => ?_, fun x hx => ?_⟩
        · rw [N3_2.cum_adjacent_side a_r a_l q.side.opp hr, hqs]
          cases s <;> simp [a_l, a_r, Side.opp, Side.select]
        · rw [N3_2.cum_adjacent_side a_r a_l q.side (abs_nonneg _), Pocket.read, hqs,
            hchk_const _ (abs_nonneg _)]
          cases s <;> simp [a_l, a_r, Side.opp, Side.select]
      have ha_l_gt : -2 < a_l := by cases s <;> simp [a_l, Side.select] <;> assumption
      have ha_r_gt : -2 < a_r := by cases s <;> simp [a_r, Side.select] <;> assumption
      have hrev_adj : reverseLaw (chordal k v0) = adjLaw k a_r a_l := by
        rw [hv0_adj]
        exact reverseLaw_adjLaw (h32 a_l a_r ha_l_gt ha_r_gt)
      -- Push `hv0_law` forward by `changeEnds`.
      have hmeas_qbr : AEMeasurable q.branch (reverseLaw (holderDraw k w s b c)) := by
        have hcomp_aem : AEMeasurable (q.branch ∘ changeEnds) (holderDraw k w s b c) :=
          (hm_ch.comp_aemeasurable hv0_law.1).congr (hae_br.mono fun _ h => h.symm)
        have hmap_back : (reverseLaw (holderDraw k w s b c)).map changeEnds =
            holderDraw k w s b c := reverseLaw_reverseLaw _
        rw [← hmap_back] at hcomp_aem
        have h2 : AEMeasurable ((q.branch ∘ changeEnds) ∘ changeEnds)
            (reverseLaw (holderDraw k w s b c)) :=
          hcomp_aem.comp_aemeasurable hm_ch.aemeasurable
        refine h2.congr (ae_of_all _ fun y => ?_)
        simp only [Function.comp_apply, changeEnds_changeEnds]
      have hlaw_q : HasLawOn (reverseLaw (holderDraw k w s b c)) q.branch
          (adjLaw k a_r a_l) := by
        refine ⟨hmeas_qbr, ?_⟩
        unfold reverseLaw
        rw [AEMeasurable.map_map_of_aemeasurable hmeas_qbr hm_ch.aemeasurable]
        change Measure.map (fun y => q.branch (changeEnds y)) (holderDraw k w s b c) = adjLaw k a_r a_l
        rw [Measure.map_congr hae_br]
        change Measure.map (changeEnds ∘ p.branch) (holderDraw k w s b c) = adjLaw k a_r a_l
        rw [← AEMeasurable.map_map_of_aemeasurable hm_ch.aemeasurable hv0_law.1, hv0_law.2]
        exact hrev_adj
      exact ⟨Word.adjacent a_r a_l, hq_reads_adj, hlaw_q, p, hp, hps', hdom', hae_br⟩
    -- Assemble `Across` via `exists_exchange_pocket` and `H.2.2.2`.
    have hacross : Across (reverseLaw (holderDraw k w s b c))
        (fun q => q.ofChord (changeEnds c) ∧ q.side = s.opp) Pocket.branch := by
      intro n qs hqs hinj
      choose v hv_read hv_law p hp hps hdom hbr using fun i => hbranch (qs i) (hqs i).1 (hqs i).2
      have hpinj : Function.Injective (Pocket.dom ∘ p) := by
        intro i j hij
        apply hinj
        show (qs i).dom = (qs j).dom
        apply TopologicalSpace.Opens.ext
        have hsph : onSphere (qs i).dom = onSphere (qs j).dom := by
          rw [← hdom i, ← hdom j, show (p i).dom = (p j).dom from hij]
        ext z
        constructor
        · intro hz
          have hm : pt z ∈ onSphere (qs j).dom := hsph ▸ ⟨z, hz, rfl⟩
          obtain ⟨w, hw, hwe⟩ := hm
          exact OnePoint.coe_injective hwe ▸ hw
        · intro hz
          have hm : pt z ∈ onSphere (qs i).dom := hsph.symm ▸ ⟨z, hz, rfl⟩
          obtain ⟨w, hw, hwe⟩ := hm
          exact OnePoint.coe_injective hwe ▸ hw
      have hind_p := hH.2.2.2 n p (fun i => ⟨hp i, hps i⟩) hpinj
      have hind_ch : iIndepFun (fun i y => changeEnds ((p i).branch y)) (holderDraw k w s b c) :=
        hind_p.comp (fun _ => changeEnds) (fun _ => hm_ch)
      exact N3_2.across_factor hm_ch (fun i => (hv_law i).1) hind_ch
        (fun i => (hbr i).mono fun _ h => h.symm)
    exact ⟨hprob, hpasted, fun q hq hqs => by
      obtain ⟨v, hv1, hv2, -⟩ := hbranch q hq hqs; exact ⟨v, hv1, hv2⟩, hacross⟩
  exact (holderDraw_eq_of_holderLaw hk' hchk_leg hb ⟨hcs', hch'⟩ hno_int hHL).symm

end IGBlueprint.Lib.N6_5
