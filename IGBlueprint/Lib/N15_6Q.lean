import IGBlueprint.Lib.N15_6P
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N61_1K

/-!
# Node 15.6: the incident pocket of a landed chord at `-1`

For a landed chord `c` (`N15_6P.Land c y`):

* `ispec_of`: a pocket of `c` whose chart sends some negative real point to `-1` gives a witness of
  `ispec c (-1)`: precompose the chart with a dilation, cut it off outside `closure half`, and take
  a calibrated argument (`N4_5.exists_calibrated`).
* `Land.exists_ispec`: the pocket of `N15_6P.Land.exists_pocket` is such a pocket, since `-1` lies
  in the closure of its domain.
* `Land.last_eq`: every witness has last time `1`. Its base is a connected set of negative real
  points containing `-1` and missing `y`, so its limit at `-∞`, the chart at `pole`, is a real
  point in `[y, 0]` on the trace: it is the end of the chord.
* `Land.incident`: the two pocket conjuncts of `landed`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_6P

open IGBlueprint IGBlueprint.Lib

/-! ### Dilations of the half-plane -/

theorem dil_pt (r : ℝ) (z : ℂ) : dilation r (pt z) = pt ((r : ℂ) * z) := rfl

theorem dil_half {r : ℝ} (hr : 0 < r) : BijOn (dilation r) half half := by
  refine ⟨?_, (N61_1.dilation_injective hr.ne').injOn, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(r : ℂ) * z, ?_, rfl⟩
    show 0 < ((r : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hr hz
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨pt (w / r), ⟨w / r, ?_, rfl⟩, ?_⟩
    · show 0 < (w / (r : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos hw hr
    · rw [dil_pt]
      congr 1
      have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      field_simp

theorem dil_closure {r : ℝ} (hr : 0 < r) : MapsTo (dilation r) (closure half) (closure half) :=
  fun z hz => closure_mono (dil_half hr).mapsTo.image_subset
    (image_closure_subset_closure_image (N17_2Rev.continuous_dilation hr) ⟨z, hz, rfl⟩)

open scoped Classical in
/-- The chart precomposed with a dilation, cut off outside `closure half`. -/
def cut (f : SphereMap) (r : ℝ) : SphereMap :=
  fun z => if z ∈ closure half then f (dilation r z) else pole

variable {f : SphereMap} {r : ℝ}

theorem cut_eq {z : Sph} (hz : z ∈ closure half) : cut f r z = f (dilation r z) := by
  simp only [cut, if_pos hz]

theorem cut_off {z : Sph} (hz : z ∉ closure half) : cut f r z = pole := by
  simp only [cut, if_neg hz]

theorem eqOn_cut : EqOn (cut f r) (f ∘ dilation r) (closure half) := fun _ hz => cut_eq hz

theorem pt0_mem : pt 0 ∈ closure half := by
  have h := N9_8.realPt_mem_closure_half 0
  rwa [realPt, Complex.ofReal_zero] at h

theorem stripChart_cut {U : Region} {x y : Sph} (hf : StripChart f U x y) (hr : 0 < r) :
    StripChart (cut f r) U x y := by
  obtain ⟨⟨⟨⟨hRh, hRU, hbij, hcont, hdiff⟩, hcl⟩, hx, hy⟩, hinj⟩ := hf
  have hE : EqOn (cut f r) (f ∘ dilation r) half := eqOn_cut.mono subset_closure
  have hD := dil_half hr
  have hDc := N17_2Rev.continuous_dilation hr
  refine ⟨⟨⟨⟨hRh, hRU, (hbij.comp hD).congr hE.symm,
    (hcont.comp hDc.continuousOn hD.mapsTo).congr hE, ?_⟩,
    (hcl.comp hDc.continuousOn (dil_closure hr)).congr eqOn_cut⟩, ?_, ?_⟩,
    (hinj.comp (N61_1.dilation_injective hr.ne').injOn (dil_closure hr)).congr eqOn_cut.symm⟩
  · intro z hz hne
    have hz' : pt ((r : ℂ) * z) ∈ half := hD.mapsTo hz
    have hne' : f (pt ((r : ℂ) * z)) ≠ pole := by
      rwa [cut_eq (subset_closure hz)] at hne
    have hm : DifferentiableAt ℂ (fun w : ℂ => (r : ℂ) * w) z := by fun_prop
    have hd := (hdiff _ hz' hne').comp z hm
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [N4_5.isOpen_QH.mem_nhds (N4_5.mem_H_of_pt hz)] with w hw
    show value (cut f r (pt w)) = value (f (pt ((r : ℂ) * w)))
    rw [cut_eq (subset_closure (N4_5.pt_mem_half hw))]
    rfl
  · rw [cut_eq pt0_mem, dil_pt, mul_zero]
    exact hx
  · rw [cut_eq N17_2Chart.pole_mem]
    exact hy

theorem image_cut (hr : 0 < r) (s : Side) : cut f r '' s.physicalRay = f '' s.physicalRay := by
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨realPt (r * t), ⟨r * t, ?_, rfl⟩, ?_⟩
    · have h : 0 < s.sign * t := ht
      show 0 < s.sign * (r * t)
      have : s.sign * (r * t) = r * (s.sign * t) := by ring
      rw [this]
      exact mul_pos hr h
    · rw [cut_eq (N9_8.realPt_mem_closure_half t), N61_1.dilation_realPt]
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨realPt (t / r), ⟨t / r, ?_, rfl⟩, ?_⟩
    · have h : 0 < s.sign * t := ht
      show 0 < s.sign * (t / r)
      rw [← mul_div_assoc]
      exact div_pos h hr
    · rw [cut_eq (N9_8.realPt_mem_closure_half _), N61_1.dilation_realPt,
        mul_div_cancel₀ t hr.ne']

/-! ### The normalized witness -/

theorem neg_one_mem_left : (-1 : ℝ) ∈ Side.left.ray := by
  show (0 : ℝ) < -1 * -1
  norm_num

/-- **Normalization**: a left pocket whose chart sends a negative real point `t` to `-1` gives a
witness of `ispec c (-1)`. -/
theorem ispec_of {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side = Side.left) {t : ℝ}
    (ht : t < 0) (hpt : p.chart (realPt t) = realPt (-1)) : ∃ q, N9_8.ispec c (-1) q := by
  have hU : onSphere p.dom ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    exact N4_5.pt_mem_half (N9_8.dom_subset hp hz).1
  obtain ⟨h0, h01, h1, hcomp, hchart, hbase, hdisj, hbank, hsimp, -⟩ := hp
  have hr : 0 < -t := neg_pos.2 ht
  have hch := stripChart_cut (r := -t) hchart hr
  have hb : cut p.chart (-t) '' Side.left.physicalRay = p.base := by
    rw [image_cut hr]
    show _ = p.chart '' p.side.physicalRay
    rw [hs]
  have hreal : ∀ s ∈ Side.left.ray, ∃ x : ℝ, cut p.chart (-t) (realPt s) = realPt x := by
    intro s hs'
    have hm : cut p.chart (-t) (realPt s) ∈ p.base := hb ▸ mem_image_of_mem _ ⟨s, hs', rfl⟩
    obtain ⟨x, -, hx⟩ := hbase hm
    exact ⟨x, hx.symm⟩
  obtain ⟨a, ha, hlim⟩ := N4_5.exists_calibrated hch hU hreal
  have hn : cut p.chart (-t) (realPt (-1)) = realPt (-1) := by
    rw [cut_eq (N9_8.realPt_mem_closure_half _), N61_1.dilation_realPt,
      show -t * -1 = t by ring]
    exact hpt
  have hbank' := hbank
  rw [hs] at hbank'
  classical
  refine ⟨⟨Side.left, p.first, p.last, p.dom, cut p.chart (-t),
    fun z => if z ∈ IGBlueprint.H then a z else 0⟩,
    ⟨h0, h01, h1, hcomp, hch, ?_, ?_, ?_, hsimp, ?_⟩, ?_, hn, fun z hz => cut_off hz,
    fun z hz => if_neg hz⟩
  · show cut p.chart (-t) '' Side.left.physicalRay ⊆ Side.left.physicalRay
    rw [hb, ← hs]
    exact hbase
  · show Disjoint (cut p.chart (-t) '' Side.left.physicalRay) c.trace
    rw [hb]
    exact hdisj
  · show cut p.chart (-t) '' Side.left.opp.physicalRay = (c.part p.first p.last).openTrace
    rw [image_cut hr]
    exact hbank'
  · refine ⟨⟨ha.1.congr fun z hz => if_pos hz, fun z hz => ?_⟩, fun x hx => (hlim x hx).congr' ?_⟩
    · show ArgOf (if z ∈ IGBlueprint.H then a z else 0) _
      rw [if_pos hz]
      exact ha.2 z hz
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (if_pos hz).symm
  · exact ⟨realPt (-1), ⟨-1, neg_one_mem_left, rfl⟩, hn⟩

variable {c : Curve} {y : ℝ}

theorem Land.not_mem_trace (hL : Land c y) {x : ℝ} (hx : x < 0) (hxy : x ≠ y) :
    realPt x ∉ c.trace := by
  rintro ⟨t, ht, he⟩
  exact (hL.run_ne ht hx hxy).1 he

/-- The chart of the pocket of a landed chord sends a negative real point to `-1`. -/
theorem Land.exists_base (hL : Land c y) {p : Pocket} (hp : p.ofChord c)
    (hside : p.side = Side.left) (hcl : realPt (-1) ∈ closure (onSphere p.dom)) :
    ∃ t < 0, p.chart (realPt t) = realPt (-1) := by
  have hchart := hp.2.2.2.2.1
  have hbank := hp.2.2.2.2.2.2.2.1
  have hnt : realPt (-1) ∉ c.trace := hL.not_mem_trace (by norm_num) (by linarith [hL.far])
  have hK : IsCompact (p.chart '' closure half) :=
    isClosed_closure.isCompact.image_of_continuousOn hchart.1.1.2
  have hsub : closure (onSphere p.dom) ⊆ p.chart '' closure half := by
    rw [← N9_8.image_half hp]
    exact closure_minimal (image_mono subset_closure) hK.isClosed
  obtain ⟨w, hw, hwy⟩ := hsub hcl
  induction w using OnePoint.rec with
  | infty =>
    exfalso
    apply hnt
    have h2 : p.chart pole = c.run p.last := hchart.1.2.2
    rw [← hwy]
    show p.chart pole ∈ c.trace
    rw [h2]
    exact N9_8.run_mem_trace c _
  | coe z =>
    have hz : 0 ≤ z.im := N1_1.mem_closure_half hw
    rcases hz.lt_or_eq with him | him
    · exfalso
      have h1 : p.chart (pt z) ∈ onSphere p.dom := by
        rw [← N9_8.image_half hp]
        exact mem_image_of_mem _ (N17_2Chart.mem_half.2 him)
      obtain ⟨u, hu, hu'⟩ := h1
      have hu2 := (N9_8.dom_subset hp hu).1
      have hu3 : pt u = pt ((-1 : ℝ) : ℂ) := hu'.trans hwy
      rw [OnePoint.coe_injective hu3] at hu2
      have : (0 : ℝ) < ((-1 : ℝ) : ℂ).im := hu2
      simp at this
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← him])
      have hpz : (↑z : OnePoint ℂ) = realPt z.re := by
        show pt z = pt ((z.re : ℝ) : ℂ)
        rw [← hzr]
      rw [hpz] at hwy
      rcases lt_trichotomy z.re 0 with hr | hr | hr
      · exact ⟨z.re, hr, hwy⟩
      · exfalso
        apply hnt
        have h2 : p.chart (pt 0) = c.run p.first := hchart.1.2.1
        rw [← hwy, hr]
        show p.chart (pt ((0 : ℝ) : ℂ)) ∈ c.trace
        rw [Complex.ofReal_zero, h2]
        exact N9_8.run_mem_trace c _
      · exfalso
        apply hnt
        have h1 : p.chart (realPt z.re) ∈ bank p.chart p.side.opp := by
          refine mem_image_of_mem _ (N9_8.mem_physicalRay.2 ?_)
          rw [hside]
          show 0 < 1 * z.re
          linarith
        rw [hbank] at h1
        rw [← hwy]
        exact N9_8.openTrace_part_subset c _ _ h1

theorem Land.exists_ispec (hL : Land c y) : ∃ q, N9_8.ispec c (-1) q := by
  obtain ⟨p, hs, -, -, hp, hcl⟩ := hL.exists_pocket
  obtain ⟨t, ht, hpt⟩ := hL.exists_base hp hs hcl
  exact ispec_of hp hs ht hpt

/-! ### Every witness ends at the end of the chord -/

theorem continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem Land.last_eq (hL : Land c y) {q : Pocket} (hq : N9_8.ispec c (-1) q) : q.last = 1 := by
  have hside := N9_8.side_left hq
  obtain ⟨⟨h0, h01, h1, -, hchart, hbase, hdisj, -, -, -⟩, hmem, -, -, -⟩ := hq
  have hcont : ContinuousOn q.chart (closure half) := hchart.1.1.2
  have hray : Side.left.physicalRay = realPt '' Iio 0 := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      have h : 0 < -1 * x := hx
      show x < 0
      linarith
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      have h : x < 0 := hx
      show 0 < -1 * x
      linarith
  have hB : q.base = q.chart '' (realPt '' Iio 0) := by
    show q.chart '' q.side.physicalRay = _
    rw [hside, hray]
  have hsubcl : realPt '' Iio 0 ⊆ closure half := by
    rintro _ ⟨x, -, rfl⟩
    exact N9_8.realPt_mem_closure_half x
  have hpre : IsPreconnected q.base := by
    rw [hB]
    exact (isPreconnected_Iio.image _ continuous_realPt.continuousOn).image _
      (hcont.mono hsubcl)
  have hBsub : q.base ⊆ realPt '' Iio 0 := by
    rw [← hray, ← hside]
    exact hbase
  have hφ : ContinuousOn (fun p : Sph => (value p).re) q.base := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := hBsub hp
    exact (Complex.continuous_re.continuousAt.comp
      (N4_5.continuousAt_value (realPt_ne_pole x))).continuousWithinAt
  have hS := hpre.image _ hφ
  have hφr : ∀ x : ℝ, (value (realPt x)).re = x := fun x => rfl
  have hf1 : c.run 1 = realPt y := hL.finish
  have hyB : realPt y ∉ q.base := fun h =>
    Set.disjoint_left.1 hdisj h (hf1 ▸ N9_8.run_mem_trace c 1)
  have hsub2 : q.base ⊆ realPt '' Icc y 0 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := hBsub hb
    refine ⟨x, ⟨?_, le_of_lt hx⟩, rfl⟩
    by_contra hxy
    push_neg at hxy
    have hm1 : (-1 : ℝ) ∈ (fun p : Sph => (value p).re) '' q.base := ⟨realPt (-1), hmem, hφr _⟩
    have hmx : x ∈ (fun p : Sph => (value p).re) '' q.base := ⟨realPt x, hb, hφr x⟩
    obtain ⟨b', hb', hb'e⟩ := hS.Icc_subset hmx hm1 ⟨hxy.le, by linarith [hL.far]⟩
    obtain ⟨x', -, rfl⟩ := hBsub hb'
    have hx' : x' = y := hb'e
    rw [hx'] at hb'
    exact hyB hb'
  have hclosed : IsClosed (realPt '' Icc y 0) := (isCompact_Icc.image continuous_realPt).isClosed
  have ht1 : Tendsto realPt atBot (𝓝 pole) := by
    show Tendsto (fun x : ℝ => pt (x : ℂ)) atBot (𝓝 pole)
    apply N1_1.tendsto_pole_of_norm
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact tendsto_abs_atBot_atTop
  have ht2 : Tendsto realPt atBot (𝓝[closure half] pole) :=
    tendsto_nhdsWithin_iff.2 ⟨ht1, Eventually.of_forall fun x => N9_8.realPt_mem_closure_half x⟩
  have ht3 : Tendsto (fun x => q.chart (realPt x)) atBot (𝓝 (q.chart pole)) :=
    (hcont pole N17_2Chart.pole_mem).tendsto.comp ht2
  have hpoleB : q.chart pole ∈ realPt '' Icc y 0 := by
    apply hclosed.mem_of_tendsto ht3
    filter_upwards [eventually_lt_atBot 0] with x hx
    refine hsub2 ?_
    rw [hB]
    exact mem_image_of_mem _ (mem_image_of_mem _ hx)
  have hcp : q.chart pole = c.run q.last := hchart.1.2.2
  obtain ⟨x, hx, hxe⟩ := hpoleB
  rw [hcp] at hxe
  have hlI : q.last ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h1⟩
  rcases eq_or_lt_of_le hx.2 with hx0 | hx0
  · exfalso
    have he : c.run q.last = c.run 0 := by
      rw [← hxe, hx0]
      show pt ((0 : ℝ) : ℂ) = c.run 0
      rw [Complex.ofReal_zero]
      exact hL.start.symm
    have := hL.simple hlI ⟨le_rfl, zero_le_one⟩ he
    linarith
  · rcases eq_or_lt_of_le hx.1 with hxy | hxy
    · refine hL.simple hlI ⟨zero_le_one, le_rfl⟩ ?_
      rw [← hxe, ← hxy, hf1]
    · exact absurd hxe.symm (hL.run_ne hlI hx0 hxy.ne').1

/-- **The pocket conjuncts of `landed`** for a landed chord. -/
theorem Land.incident (hL : Land c y) :
    (incident c (-1)).ofChord c ∧ (incident c (-1)).last = 1 := by
  have h := N9_8.incident_spec hL.exists_ispec
  exact ⟨h.1, hL.last_eq h⟩

/-- **The curve conjuncts of `landed` give the pocket conjuncts.** -/
theorem landed_of {c : Curve} (h : c.Simple ∧ c.start = pt 0 ∧ c.finish ∈ realPt '' Iio (-1) ∧
    c.run '' Ico 0 1 ⊆ half ∪ realPt '' Ici 0) : landed c := by
  obtain ⟨hs, h0, ⟨y, hy, hf⟩, hr⟩ := h
  have hL : Land c y := ⟨hs, h0, hf.symm, hy, hr⟩
  exact ⟨hs, h0, ⟨y, hy, hf⟩, hr, hL.incident⟩

theorem ae_landed_of {μ : MeasureTheory.Measure Curve}
    (h : ∀ᵐ c ∂μ, c.Simple ∧ c.start = pt 0 ∧ c.finish ∈ realPt '' Iio (-1) ∧
      c.run '' Ico 0 1 ⊆ half ∪ realPt '' Ici 0) : ∀ᵐ c ∂μ, landed c :=
  h.mono fun _ hc => landed_of hc

end IGBlueprint.Lib.N15_6P
