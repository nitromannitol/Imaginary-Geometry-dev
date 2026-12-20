import IGBlueprint.Lib.N6_6Rec
import IGBlueprint.Lib.N4_5H
import IGBlueprint.Lib.N15_6Q
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Derivatives

/-!
# Node 6.6, part 1: the incident pocket of a simple half chord at a real point off it

* `ispec_of_chart`: a pocket whose chart sends a real point `t` of its side to `x` gives a witness
  of `N9_8.ispec c x` (dilate the chart, cut it off outside `closure half`, calibrate the argument);
  the general form of `N15_6P.ispec_of`.
* `exists_base`: a pocket whose domain has a real point `x` off the curve in its closure sends a
  real point of its side to `x` (the general form of `N15_6P.Land.exists_base`).
* `exists_ispec`: **a simple chord in `closure half` from `0` to `pole` has an incident pocket at
  every real point off its trace** (record order `N6_6Rec.rec_of_simple`, every component is a
  pocket `N4_5H.all_pocket`).
* `simple_changeEnds`, `trace_changeEnds`, `exists_ispec_changeEnds`: the same for the end exchange
  of a simple half chord, at `x` with `-x⁻¹` off the original trace.
* `exists_ispec_mark`: the incident pocket of `changeEnds C` at `-(m.1)⁻¹` for every nonzero mark of
  `w.right`, when `C` is a right holder of `w`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N6_6Pocket

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_6P

theorem sign_ne_zero (s : Side) : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]

theorem sign_mul_self (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

/-- **Normalization at any real point.** -/
theorem ispec_of_chart {c : Curve} {p : Pocket} (hp : p.ofChord c) {t x : ℝ}
    (ht : 0 < p.side.sign * t) (hpt : p.chart (realPt t) = realPt x) : ∃ q, N9_8.ispec c x q := by
  set s := p.side with hsdef
  have hU : onSphere p.dom ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩
    exact N4_5.pt_mem_half (N9_8.dom_subset hp hz).1
  obtain ⟨h0, h01, h1, hcomp, hchart, hbase, hdisj, hbank, hsimp, -⟩ := hp
  have hr : 0 < s.sign * t := ht
  have hch := stripChart_cut (r := s.sign * t) hchart hr
  have hb : cut p.chart (s.sign * t) '' s.physicalRay = p.base := by
    rw [image_cut hr]; rfl
  have hreal : ∀ u ∈ s.ray, ∃ y : ℝ, cut p.chart (s.sign * t) (realPt u) = realPt y := by
    intro u hu
    have hm : cut p.chart (s.sign * t) (realPt u) ∈ p.base := hb ▸ mem_image_of_mem _ ⟨u, hu, rfl⟩
    obtain ⟨y, -, hy⟩ := hbase hm
    exact ⟨y, hy.symm⟩
  obtain ⟨a, ha, hlim⟩ := N4_5.exists_calibrated hch hU hreal
  have hn : cut p.chart (s.sign * t) (realPt s.sign) = realPt x := by
    rw [cut_eq (N9_8.realPt_mem_closure_half _), N61_1.dilation_realPt,
      show s.sign * t * s.sign = t by rw [mul_comm, ← mul_assoc, sign_mul_self, one_mul]]
    exact hpt
  have hsign : s.sign ∈ s.ray := by
    show 0 < s.sign * s.sign
    rw [sign_mul_self]; exact one_pos
  classical
  refine ⟨⟨s, p.first, p.last, p.dom, cut p.chart (s.sign * t),
    fun z => if z ∈ IGBlueprint.H then a z else 0⟩,
    ⟨h0, h01, h1, hcomp, hch, ?_, ?_, ?_, hsimp, ?_⟩, ?_, hn, fun z hz => cut_off hz,
    fun z hz => by simp [hz]⟩
  · show cut p.chart (s.sign * t) '' s.physicalRay ⊆ s.physicalRay
    rw [hb]; exact hbase
  · show Disjoint (cut p.chart (s.sign * t) '' s.physicalRay) c.trace
    rw [hb]; exact hdisj
  · show cut p.chart (s.sign * t) '' s.opp.physicalRay = (c.part p.first p.last).openTrace
    rw [image_cut hr]
    exact hbank
  · refine ⟨⟨ha.1.congr fun z hz => by simp [hz], fun z hz => ?_⟩, fun y hy => (hlim y hy).congr' ?_⟩
    · show ArgOf (if z ∈ IGBlueprint.H then a z else 0) _
      simp only [hz, ↓reduceIte]
      exact ha.2 z hz
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp [hz]
  · exact ⟨realPt s.sign, ⟨s.sign, hsign, rfl⟩, hn⟩

/-- A real point off the curve in the closure of a pocket domain is in its base. -/
theorem exists_base {c : Curve} {p : Pocket} (hp : p.ofChord c) {x : ℝ}
    (hnt : realPt x ∉ c.trace) (hcl : realPt x ∈ closure (onSphere p.dom)) :
    ∃ t, 0 < p.side.sign * t ∧ p.chart (realPt t) = realPt x := by
  have hchart := hp.2.2.2.2.1
  have hbank := hp.2.2.2.2.2.2.2.1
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
      have hu3 : pt u = pt ((x : ℝ) : ℂ) := hu'.trans hwy
      rw [OnePoint.coe_injective hu3] at hu2
      have : (0 : ℝ) < ((x : ℝ) : ℂ).im := hu2
      simp at this
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← him])
      have hpz : (↑z : OnePoint ℂ) = realPt z.re := by
        show pt z = pt ((z.re : ℝ) : ℂ)
        rw [← hzr]
      rw [hpz] at hwy
      rcases lt_trichotomy (p.side.sign * z.re) 0 with hr | hr | hr
      · exfalso
        apply hnt
        have h1 : p.chart (realPt z.re) ∈ bank p.chart p.side.opp := by
          refine mem_image_of_mem _ (N9_8.mem_physicalRay.2 ?_)
          have : p.side.opp.sign = -p.side.sign := by
            cases p.side <;> norm_num [Side.sign, Side.opp]
          rw [this]; linarith
        rw [hbank] at h1
        rw [← hwy]
        exact N9_8.openTrace_part_subset c _ _ h1
      · exfalso
        apply hnt
        have hre : z.re = 0 := (mul_eq_zero.1 hr).resolve_left (sign_ne_zero _)
        have h2 : p.chart (pt 0) = c.run p.first := hchart.1.2.1
        rw [← hwy, hre]
        show p.chart (pt ((0 : ℝ) : ℂ)) ∈ c.trace
        rw [Complex.ofReal_zero, h2]
        exact N9_8.run_mem_trace c _
      · exact ⟨z.re, hr, hwy⟩

/-- **The incident pocket of a simple half chord at a real point off its trace.** -/
theorem exists_ispec {c : Curve} (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hin : c.trace ⊆ closure half) {x : ℝ} (hx : realPt x ∉ c.trace) :
    ∃ p, N9_8.ispec c x p := by
  have hrec := N6_6Rec.rec_of_simple hs h0 h1 hin
  set A := IGBlueprint.H \ c.finiteTrace
  have hcl : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
  have hxf : (x : ℂ) ∉ c.finiteTrace := hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hxf
  set B := Metric.ball (x : ℂ) ε ∩ QuantumZipper.H
  have hBc : IsPreconnected B :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hBA : B ⊆ A := fun z hz => ⟨hz.2, hball hz.1⟩
  have hpt : ∀ r : ℝ, 0 < r → r < ε → (x : ℂ) + (r : ℂ) * Complex.I ∈ B := by
    intro r hr hrε
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact hrε
    · show 0 < ((x : ℂ) + (r : ℂ) * Complex.I).im
      simpa using hr
  set z₀ : ℂ := x + ((ε / 2 : ℝ) : ℂ) * Complex.I
  have hz₀ : z₀ ∈ B := hpt _ (half_pos hε) (half_lt_self hε)
  have hcomp : IsComp A (connectedComponentIn A z₀) := ⟨z₀, hBA hz₀, rfl⟩
  obtain ⟨p, hp, hdom⟩ := N4_5H.all_pocket hs h0 h1 hin hrec hcomp
  have hBsub : B ⊆ points p.dom := hdom ▸ hBc.subset_connectedComponentIn hz₀ hBA
  -- `x` is a limit of points of the domain
  have hxcl : realPt x ∈ closure (onSphere p.dom) := by
    have hlim : Tendsto (fun n : ℕ => pt (x + ((ε / (n + 2) : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 (realPt x)) := by
      have h : Tendsto (fun n : ℕ => (x : ℂ) + ((ε / (n + 2) : ℝ) : ℂ) * Complex.I) atTop
          (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) := by
        refine tendsto_const_nhds.add (Tendsto.mul ?_ tendsto_const_nhds)
        refine (Complex.continuous_ofReal.tendsto 0).comp ?_
        have := (tendsto_const_div_atTop_nhds_zero_nat ε).comp (tendsto_add_atTop_nat 2)
        refine this.congr fun n => ?_
        simp
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
      have := (OnePoint.continuous_coe.tendsto _).comp h
      refine this.congr fun n => ?_
      simp [pt]
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨_, hBsub (hpt _ (div_pos hε hn) ?_), rfl⟩
    rw [div_lt_iff₀ hn]
    nlinarith
  obtain ⟨t, ht, hpt⟩ := exists_base hp hx hxcl
  exact ispec_of_chart hp ht hpt

/-! ### The end exchange -/

theorem simple_changeEnds {c : Curve} (hs : c.Simple) : (changeEnds c).Simple := by
  rw [N17_2Ends.changeEnds_eq]
  refine N4_5B.simple_ofRaw fun a b he => ?_
  have he' := N7_1C.exchange_injective he
  have : c.run (unitInterval.symm a) = c.run (unitInterval.symm b) := by
    rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact he'
  have := hs (unitInterval.symm a).2 (unitInterval.symm b).2 this
  have h2 := congrArg unitInterval.symm (Subtype.ext this : unitInterval.symm a = unitInterval.symm b)
  simpa using h2

theorem trace_changeEnds (c : Curve) : (changeEnds c).trace = exchange '' c.trace := by
  rw [N17_2Ends.changeEnds_eq, N19_2.trace_ofRaw]
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨c.run (unitInterval.symm a), ⟨_, (unitInterval.symm a).2, rfl⟩, by
      show exchange (c.run _) = exchange (c.rep (unitInterval.symm a)); rw [N17_2Chart.run_coe]⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨unitInterval.symm ⟨s, hs⟩, ?_⟩
    show exchange (c.rep (unitInterval.symm (unitInterval.symm ⟨s, hs⟩))) = exchange (c.run s)
    rw [unitInterval.symm_symm]
    exact congrArg exchange (N17_2Chart.run_coe c ⟨s, hs⟩).symm

/-- **The incident pocket of the end exchange of a simple half chord**, at a real point `x` whose
image `-x⁻¹` is off the original trace. -/
theorem exists_ispec_changeEnds {c : Curve} (hs : c.Simple) (hc : halfChord c) {x : ℝ} (hx0 : x ≠ 0)
    (hx : realPt (-x⁻¹) ∉ c.trace) : ∃ p, N9_8.ispec (changeEnds c) x p := by
  obtain ⟨hst, hfin, hin⟩ := hc
  refine exists_ispec (simple_changeEnds hs) ?_ ?_ (N17_2Ends.trace_changeEnds_subset hin) ?_
  · have := N17_2Ends.start_changeEnds c
    rw [Curve.start] at this
    rw [this, show c.finish = pole from hfin, N17_2Ends.exchange_pole]
  · have := N17_2Ends.finish_changeEnds c
    rw [Curve.finish] at this
    rw [this, show c.start = pt 0 from hst, N17_2Ends.exchange_pt_zero]
  · rw [trace_changeEnds]
    rintro ⟨q, hq, he⟩
    apply hx
    have hq0 : q ≠ pt 0 := by
      rintro rfl
      rw [N17_2Ends.exchange_pt_zero] at he
      exact OnePoint.coe_ne_infty _ he.symm
    induction q using OnePoint.rec with
    | infty =>
      rw [show (OnePoint.infty : Sph) = pole from rfl, N17_2Ends.exchange_pole] at he
      exact absurd (OnePoint.coe_injective he) (by exact_mod_cast hx0.symm)
    | coe z =>
      have hz : z ≠ 0 := fun h => hq0 (by rw [h]; rfl)
      rw [show (z : Sph) = pt z from rfl, N6_3.exchange_pt hz] at he
      have he' : -z⁻¹ = (x : ℂ) := OnePoint.coe_injective he
      have : z = ((-x⁻¹ : ℝ) : ℂ) := by
        push_cast
        rw [← he']; simp
      rw [this] at hq
      exact hq


/-- **The incident pocket of the reversed holder at each mark** (part 1 of 6.6). -/
theorem exists_ispec_mark {w : Word} {C : Curve} (hc : Holder C .right w) {m : ℝ × ℝ}
    (hm : m ∈ w.right) (hm0 : m.1 ≠ 0) : ∃ p, N9_8.ispec (changeEnds C) (-(m.1)⁻¹) p := by
  refine exists_ispec_changeEnds hc.1 hc.2.1 (neg_ne_zero.2 (inv_ne_zero hm0)) ?_
  rw [inv_neg, inv_inv, neg_neg]
  intro hmem
  have hsite : m.1 ∈ w.sites .right \ {0} := ⟨⟨m.2, hm⟩, hm0⟩
  exact Set.disjoint_left.1 hc.2.2.2 hsite hmem

end IGBlueprint.Lib.N6_6Pocket
