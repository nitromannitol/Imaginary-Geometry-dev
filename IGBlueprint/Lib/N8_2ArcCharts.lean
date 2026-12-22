import IGBlueprint.Lib.N8_2ArcChartDefs
import IGBlueprint.Lib.N8_2ArcFarChart
import IGBlueprint.Lib.N8_2ArcUp
import IGBlueprint.Lib.N7_3GeomConnect
import IGBlueprint.Lib.N7_3GeomTermArc
import IGBlueprint.Lib.N27_4Hull

/-! Node 8.2, card 35: the charts of the two finished arcs, read through the chart of the past. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open Bornology (cobounded)
open IGBlueprint.Lib.N7_3Geometry (CodedCursor CursorGeom PieceSpec TermArc)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

/-! ## The chart of the past -/

/-- What the geometric invariant of 7.3 says about the chart of an unfinished left pass. -/
structure PastChart (F : SphereMap) (past : Curve) (y : ℝ) : Prop where
  cont : ContinuousOn F (closure half)
  maps : MapsTo F (closure half) (closure half)
  diff : DifferentiableOn ℂ (localCoord F) H
  inj : InjOn (localCoord F) H
  dom : localCoord F '' H = H \ InteractingSLE.fillH past.finiteTrace
  pole_eq : F pole = pole
  y0 : 0 ≤ y
  zero : F (realPt y) = pt 0
  finite : ∀ z : ℂ, 0 ≤ z.im → F (pt z) ≠ pole
  finish : past.finish = F (pt 0)
  right : ∀ x, y < x → F (realPt x) ∈ Side.right.physicalRay
  mid : ∀ x, 0 < x → x < y → F (realPt x) ∈ past.trace
  left : ∀ x : ℝ, x < 0 → F (realPt x) ∈ Side.left.physicalRay
  disj : Disjoint (F '' (realPt '' Side.left.ray)) past.trace
  mono : StrictMonoOn (fun t : ℝ => -(value (F (realPt (-t)))).re) (Ioi 0)
  start : past.start = pt 0
  simple : past = Curve.const (pt 0) ∨ past.Simple
  in_cl : past.trace ⊆ closure half
  disj_right : Disjoint past.trace Side.right.physicalRay
  const_y : past = Curve.const (pt 0) → y = 0
  pole_not : pole ∉ past.trace

theorem realPt_zero : realPt 0 = pt 0 := by simp [realPt]

theorem chart_realPt_ne_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _

theorem mem_ray_left {x : ℝ} : x ∈ Side.left.ray ↔ x < 0 := by simp [Side.ray, Side.sign]

theorem mem_ray_right {x : ℝ} : x ∈ Side.right.ray ↔ 0 < x := by simp [Side.ray, Side.sign]

theorem closure_half_cases {a : Sph} (ha : a ∈ closure half) :
    a = pole ∨ ∃ z : ℂ, a = pt z ∧ 0 ≤ z.im := by
  by_cases h : a = pole
  · exact Or.inl h
  · have e : pt (value a) = a := N17_2Chart.pt_value h
    have h1 : value a ∈ QuantumZipper.Hbar := N1_1.mem_closure_half (by rw [e]; exact ha)
    exact Or.inr ⟨value a, e.symm, h1⟩

theorem pt_eq_realPt {z : ℂ} (h : z.im = 0) : pt z = realPt z.re := by
  have : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)
  show pt z = pt (z.re : ℂ)
  rw [← this]

theorem pt_ne_realPt {z : ℂ} (h : 0 < z.im) (x : ℝ) : pt z ≠ realPt x := fun e => by
  have h1 : z = (x : ℂ) := OnePoint.coe_injective e
  rw [h1] at h
  simp at h

theorem pastChart_of_codeGeom {k : ℝ} {w : Wall} {z : CodedCursor} (hz : CodeGeom k w z) :
    ∃ (h0 : HField) (c : Cursor) (y : ℝ), CursorGeom k .left w h0 c ∧ c.done = false ∧
      c.w = z.2.1 ∧ c.past = z.2.2.2 ∧ (∀ x : K, c.chart x = z.1 x) ∧
      PastChart c.chart z.2.2.2 y := by
  obtain ⟨h0, c, hgeom, hnd, hw, hpast, hch⟩ := hz
  obtain ⟨y, α, hy, hcont, hmaps, hdiff, hinj, hdom, hpole, hzero, hopp, -, hsray, hdisj, hmono,
    -, hside, -⟩ := hgeom.chart_spec hnd
  have hpiece := hgeom.piece
  have hfin : c.past.finish = c.chart (pt 0) := by
    have := hgeom.finish_eq
    simpa [hnd] using this
  have hy0 : 0 ≤ y := by
    rcases hy.1 with h | h
    · exact h.ge
    · have : 0 < y := by simpa [Side.opp, mem_ray_right] using h
      exact this.le
  refine ⟨h0, c, y, hgeom, hnd, hw, hpast, hch, ?_⟩
  rw [← hpast]
  refine
    { cont := hcont, maps := hmaps, diff := hdiff, inj := hinj, dom := hdom, pole_eq := hpole
      y0 := hy0, zero := hzero, finite := hgeom.finite_on_cl hnd, finish := hfin
      right := ?_, mid := ?_, left := ?_, disj := hdisj, mono := ?_, start := hpiece.start_eq
      simple := hpiece.simple, in_cl := hpiece.in_cl, disj_right := hpiece.disj_opp
      const_y := hy.2, pole_not := hgeom.pole_not_mem hnd }
  · intro x hx
    exact hopp x (by simp [Side.opp, Side.sign]; linarith)
  · intro x hx0 hxy
    exact (hside x (by simpa [Side.opp, Side.sign] using hx0)
      (by simpa [Side.opp, Side.sign] using hxy)).1
  · intro x hx
    exact hsray x (by simpa [Side.sign] using hx)
  · simpa [Side.sign] using hmono

theorem finish_mem_trace (c : Curve) : c.finish ∈ c.trace :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem isCompact_cl : IsCompact (closure half) := isClosed_closure.isCompact

theorem finish_map_eq {F : SphereMap} {Q : Curve} (hF : ContinuousOn F (closure half))
    (hQ : Q.trace ⊆ closure half) : (Q.map F).finish = F Q.finish := by
  rw [N17_2Chart.map_eq isCompact_cl hQ hF, N4_3Rep.finish_ofRaw]
  change F (Q.rep 1) = F (Q.run ((1 : unitInterval) : ℝ))
  rw [N1_2.run_eq_rep Q 1]

namespace PastChart
variable {F : SphereMap} {past : Curve} {y : ℝ}

theorem half_pt (T : PastChart F past y) {z : ℂ} (hz : z ∈ H) :
    F (pt z) = pt (localCoord F z) ∧ localCoord F z ∈ H ∧
      localCoord F z ∉ past.finiteTrace := by
  have hz0 : 0 < z.im := hz
  have h1 : F (pt z) = pt (localCoord F z) := (N17_2Chart.pt_value (T.finite z hz0.le)).symm
  have h2 : localCoord F z ∈ H \ InteractingSLE.fillH past.finiteTrace := by
    rw [← T.dom]; exact mem_image_of_mem _ hz
  exact ⟨h1, h2.1, fun h => h2.2 (N27_4.inter_subset_fillH ⟨h2.1, h⟩)⟩

theorem half_not_trace (T : PastChart F past y) {z : ℂ} (hz : z ∈ H) : F (pt z) ∉ past.trace := by
  intro h
  obtain ⟨h1, -, h3⟩ := T.half_pt hz
  rw [h1] at h
  exact h3 h

theorem half_ne_realPt (T : PastChart F past y) {z : ℂ} (hz : z ∈ H) (x : ℝ) :
    F (pt z) ≠ realPt x := by
  obtain ⟨h1, h2, -⟩ := T.half_pt hz
  rw [h1]
  exact pt_ne_realPt h2 x

theorem real_cases (T : PastChart F past y) (x : ℝ) :
    F (realPt x) ∈ past.trace ∨ F (realPt x) ∈ range realPt := by
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨u, -, hu⟩ := T.left x h
    exact Or.inr ⟨u, hu⟩
  · left
    rw [h, realPt_zero, ← T.finish]
    exact finish_mem_trace past
  · rcases lt_trichotomy x y with hy | hy | hy
    · exact Or.inl (T.mid x h hy)
    · exact Or.inr ⟨0, by rw [hy, T.zero, realPt_zero]⟩
    · obtain ⟨u, -, hu⟩ := T.right x hy
      exact Or.inr ⟨u, hu⟩

/-- The chart of the past is injective off the right ray. -/
theorem injOn (T : PastChart F past y) : InjOn F (closure half \ Side.right.physicalRay) := by
  have key : ∀ a ∈ closure half \ Side.right.physicalRay,
      a = pole ∨ (∃ z ∈ H, a = pt z) ∨ ∃ x : ℝ, x ≤ 0 ∧ a = realPt x := by
    rintro a ⟨ha, hr⟩
    rcases closure_half_cases ha with h | ⟨z, rfl, hz⟩
    · exact Or.inl h
    · rcases hz.lt_or_eq with h | h
      · exact Or.inr (Or.inl ⟨z, h, rfl⟩)
      · refine Or.inr (Or.inr ⟨z.re, ?_, pt_eq_realPt h.symm⟩)
        by_contra hc
        exact hr ⟨z.re, mem_ray_right.2 (not_le.1 hc), (pt_eq_realPt h.symm).symm⟩
  have hreal : ∀ x : ℝ, x ≤ 0 → F (realPt x) ≠ pole := fun x _ =>
    T.finite x (by simp)
  have hpast0 : F (pt 0) ∈ past.trace := by
    rw [← T.finish]
    exact finish_mem_trace past
  have hneg : ∀ x : ℝ, x < 0 → F (realPt x) ∉ past.trace := fun x hx h =>
    Set.disjoint_left.1 T.disj ⟨_, ⟨x, mem_ray_left.2 hx, rfl⟩, rfl⟩ h
  have hreal2 : ∀ x : ℝ, x ≤ 0 → ∀ z ∈ H, F (realPt x) ≠ F (pt z) := by
    intro x hx z hz e
    rcases hx.lt_or_eq with h | h
    · obtain ⟨u, -, hu⟩ := T.left x h
      exact T.half_ne_realPt hz u (by rw [← e, hu])
    · rw [h, realPt_zero] at e
      exact T.half_not_trace hz (e ▸ hpast0)
  have hbdry : ∀ x x' : ℝ, x ≤ 0 → x' ≤ 0 → F (realPt x) = F (realPt x') → x = x' := by
    intro x x' hx hx' e
    rcases hx.lt_or_eq with h | h <;> rcases hx'.lt_or_eq with h' | h'
    · have e' : (fun t : ℝ => -(value (F (realPt (-t)))).re) (-x) =
          (fun t : ℝ => -(value (F (realPt (-t)))).re) (-x') := by simp only [neg_neg, e]
      have := T.mono.injOn (show -x ∈ Ioi (0 : ℝ) by simpa using h)
        (show -x' ∈ Ioi (0 : ℝ) by simpa using h') e'
      linarith
    · rw [h', realPt_zero] at e
      exact absurd (e ▸ hpast0) (hneg x h)
    · rw [h, realPt_zero] at e
      exact absurd (e.symm ▸ hpast0) (hneg x' h')
    · rw [h, h']
  intro a ha b hb e
  rcases key a ha with rfl | ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases key b hb with rfl | ⟨z', hz', rfl⟩ | ⟨x', hx', rfl⟩
  · rfl
  · rw [T.pole_eq] at e
    exact absurd e.symm (T.finite z' (le_of_lt hz'))
  · rw [T.pole_eq] at e
    exact absurd e.symm (hreal x' hx')
  · rw [T.pole_eq] at e
    exact absurd e (T.finite z (le_of_lt hz))
  · obtain ⟨h1, -⟩ := T.half_pt hz
    obtain ⟨h2, -⟩ := T.half_pt hz'
    rw [h1, h2] at e
    rw [T.inj hz hz' (OnePoint.coe_injective e)]
  · exact absurd e.symm (hreal2 x' hx' z hz)
  · rw [T.pole_eq] at e
    exact absurd e (hreal x hx)
  · exact absurd e (hreal2 x hx z' hz')
  · rw [hbdry x x' hx hx' e]

end PastChart

/-! ## The past followed by the image of a curve -/

/-- A simple chord of the half-plane from `0` to infinity which does not touch the right ray. -/
structure LeftChord (Q : Curve) : Prop where
  simple : Q.Simple
  start : Q.start = pt 0
  finish : Q.finish = pole
  in_cl : Q.trace ⊆ closure half
  disj : Disjoint Q.trace Side.right.physicalRay

theorem LeftChord.sub {Q : Curve} (hQ : LeftChord Q) :
    Q.trace ⊆ closure half \ Side.right.physicalRay := fun _ h =>
  ⟨hQ.in_cl h, Set.disjoint_left.1 hQ.disj h⟩

theorem LeftChord.halfChord {Q : Curve} (hQ : LeftChord Q) : halfChord Q :=
  ⟨hQ.start, hQ.finish, hQ.in_cl⟩

section Join
variable {F : SphereMap} {past : Curve} {y : ℝ} {Q : Curve}

theorem map_trace_eq (T : PastChart F past y) (hQ : LeftChord Q) :
    (Q.map F).trace = F '' Q.trace :=
  N7_3Base.curve_trace_map isCompact_cl T.cont hQ.in_cl

theorem map_start_eq (T : PastChart F past y) (hQ : LeftChord Q) :
    (Q.map F).start = F (pt 0) := by
  rw [N7_3Base.curve_start_map isCompact_cl T.cont hQ.in_cl, hQ.start]

theorem join_hyp (T : PastChart F past y) (hQ : LeftChord Q) :
    past.finish = (Q.map F).start := by
  rw [map_start_eq T hQ, T.finish]

theorem map_leftChord (T : PastChart F past y) (hQ : LeftChord Q) :
    LeftChord (past.join (Q.map F)) := by
  have haf := join_hyp T hQ
  have htr : (past.join (Q.map F)).trace = past.trace ∪ F '' Q.trace := by
    rw [N42_1JoinGeometry.trace_join haf, map_trace_eq T hQ]
  have hQs : (Q.map F).Simple :=
    N7_3Base.curve_simple_map hQ.simple
      (isCompact_Icc.image (N17_2Window.continuous_run Q) : IsCompact Q.trace)
      (T.cont.mono hQ.in_cl) subset_rfl (T.injOn.mono hQ.sub)
  have himg : Disjoint (F '' Q.trace) Side.right.physicalRay := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨u, hu, hau⟩
    have hu0 := mem_ray_right.1 hu
    rcases closure_half_cases (hQ.in_cl ha) with rfl | ⟨z, rfl, hz⟩
    · rw [T.pole_eq] at hau
      exact chart_realPt_ne_pole u hau
    · rcases hz.lt_or_eq with h | h
      · exact T.half_ne_realPt h u hau.symm
      · have e := pt_eq_realPt h.symm
        have hz0 : z.re ≤ 0 := by
          by_contra hc
          exact Set.disjoint_left.1 hQ.disj ha ⟨z.re, mem_ray_right.2 (not_le.1 hc), e.symm⟩
        rcases hz0.lt_or_eq with h0 | h0
        · obtain ⟨v, hv, hve⟩ := T.left z.re h0
          rw [e, ← hve] at hau
          have h1 : (u : ℂ) = (v : ℂ) := OnePoint.coe_injective hau
          have h2 : u = v := by exact_mod_cast h1
          have := mem_ray_left.1 hv
          linarith
        · rw [e, h0, realPt_zero, ← T.finish] at hau
          exact Set.disjoint_left.1 T.disj_right (finish_mem_trace past) ⟨u, hu, hau⟩
  refine
    { simple := ?_, start := ?_, finish := ?_, in_cl := ?_, disj := ?_ }
  · rcases eq_or_ne past (Curve.const (pt 0)) with hp | hp
    · have h0 : (Q.map F).start = pt 0 := by
        have hz := T.zero
        rw [T.const_y hp, realPt_zero] at hz
        rw [map_start_eq T hQ]
        exact hz
      rw [hp, N7_3Geometry.const_join_eq h0]
      exact hQs
    · have hps := T.simple.resolve_left hp
      refine N42_1JoinGeometry.simple_join hps hQs haf ?_
      rintro q ⟨hq, hq'⟩
      rw [map_trace_eq T hQ] at hq'
      obtain ⟨a, ha, rfl⟩ := hq'
      rcases closure_half_cases (hQ.in_cl ha) with rfl | ⟨z, rfl, hz⟩
      · rw [T.pole_eq] at hq
        exact absurd hq T.pole_not
      · rcases hz.lt_or_eq with h | h
        · exact absurd hq (T.half_not_trace h)
        · have e := pt_eq_realPt h.symm
          have hz0 : z.re ≤ 0 := by
            by_contra hc
            exact Set.disjoint_left.1 hQ.disj ha ⟨z.re, mem_ray_right.2 (not_le.1 hc), e.symm⟩
          rcases hz0.lt_or_eq with h0 | h0
          · rw [e] at hq
            exact absurd hq (Set.disjoint_left.1 T.disj ⟨_, ⟨z.re, mem_ray_left.2 h0, rfl⟩, rfl⟩)
          · rw [e, h0, realPt_zero, T.finish]
  · rw [N31_6.start_join haf, T.start]
  · rw [N31_6.finish_join haf, finish_map_eq T.cont hQ.in_cl, hQ.finish, T.pole_eq]
  · rw [htr]
    refine union_subset T.in_cl ?_
    rintro _ ⟨a, ha, rfl⟩
    exact T.maps (hQ.in_cl ha)
  · rw [htr, disjoint_union_left]
    exact ⟨T.disj_right, himg⟩

end Join

/-! ## Boundary values -/

theorem tendsto_up {f : SphereMap} (hf : ContinuousOn f (closure half)) (c : ℝ) :
    Tendsto (fun e : ℝ => f (pt ((c : ℂ) + (e : ℂ) * Complex.I))) (𝓝[>] 0) (𝓝 (f (realPt c))) := by
  have h1 : Tendsto (fun e : ℝ => pt ((c : ℂ) + (e : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (realPt c)) := by
    have hcont : Continuous fun e : ℝ => pt ((c : ℂ) + (e : ℂ) * Complex.I) :=
      OnePoint.continuous_coe.comp (by fun_prop)
    have e0 : pt ((c : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = realPt c := by simp [realPt]
    rw [← e0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hf (realPt c) (N4_5J.realPt_mem_closure c)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with e he
  refine N14_1.mem_closure_half_of_im ?_
  have : (0 : ℝ) < e := he
  simpa using this.le

theorem meets_ball {U : Set ℂ} {g : ℝ → Sph} (hg : Tendsto g (𝓝[>] 0) (𝓝 (realPt 1)))
    (hU : ∀ᶠ e in 𝓝[>] (0 : ℝ), g e ∈ pt '' U) {r : ℝ} (hr : 0 < r) :
    (U ∩ ball (1 : ℂ) r).Nonempty := by
  have hopen : IsOpen (pt '' ball (1 : ℂ) r) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h1 : realPt 1 ∈ pt '' ball (1 : ℂ) r :=
    ⟨1, mem_ball_self hr, by simp [realPt]⟩
  obtain ⟨e, he1, u, hu, hue⟩ := ((hg.eventually (hopen.mem_nhds h1)).and hU).exists
  obtain ⟨v, hv, hve⟩ := he1
  have : u = v := OnePoint.coe_injective (hue.trans hve.symm)
  exact ⟨u, hu, this ▸ hv⟩

theorem comp_eq_of_meet {A V W S : Set ℂ} (hV : IsComp A V) (hW : IsComp A W)
    (hS : IsPreconnected S) (hSA : S ⊆ A) (h1 : (V ∩ S).Nonempty) (h2 : (W ∩ S).Nonempty) :
    V = W := by
  obtain ⟨a, -, rfl⟩ := hV
  obtain ⟨b, -, rfl⟩ := hW
  obtain ⟨p, hpV, hpS⟩ := h1
  obtain ⟨q, hqW, hqS⟩ := h2
  rw [connectedComponentIn_eq hpV, connectedComponentIn_eq hqW]
  exact connectedComponentIn_eq (hS.subset_connectedComponentIn hpS hSA hqS)

theorem value_tendsto {α : Type*} {l : Filter α} {f : α → Sph} (hf : Tendsto f l (𝓝 pole))
    (hne : ∀ᶠ a in l, f a ≠ pole) : Tendsto (fun a => ‖value (f a)‖) l atTop := by
  have hcob : comap pt (𝓝 pole) = cobounded ℂ := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.comap_coe_nhds_infty
  refine tendsto_norm_atTop_iff_cobounded.2 ?_
  rw [← hcob, tendsto_comap_iff]
  refine hf.congr' ?_
  filter_upwards [hne] with a ha
  exact (N17_2Chart.pt_value ha).symm

theorem tendsto_realPt_pole {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto (fun a => |f a|) l atTop) :
    Tendsto (fun a => realPt (f a)) l (𝓝 pole) := by
  have h1 : Tendsto (fun a => (f a : ℂ)) l (coclosedCompact ℂ) := by
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hf
  exact OnePoint.tendsto_coe_infty.comp h1

theorem continuousOn_re {G : SphereMap} (hc : ContinuousOn G (closure half)) {S : Set ℝ}
    (hne : ∀ x ∈ S, G (realPt x) ≠ pole) :
    ContinuousOn (fun x : ℝ => (value (G (realPt x))).re) S := by
  have hr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hG : ContinuousOn (fun x => G (realPt x)) S :=
    hc.comp hr.continuousOn fun x _ => N4_5J.realPt_mem_closure x
  intro x hx
  have hv : ContinuousAt value (G (realPt x)) := by
    rw [← N17_2Chart.pt_value (hne x hx)]
    exact continuousAt_value _
  exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
    (ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ => G (realPt x)) hv (hG x hx))

theorem eq_realPt_re {p : Sph} (hp : p ∈ range realPt) : p = realPt (value p).re := by
  obtain ⟨u, rfl⟩ := hp
  rfl

/-! ## Uniqueness of the chart -/

theorem chart_eq_strip {f g : SphereMap} {D : Region} (hD : pole ∉ D) (hfb : BijOn f half D)
    (hfc : ContinuousOn f (closure half))
    (hfd : ∀ z ∈ H, DifferentiableAt ℂ (localCoord f) z) (hfp : f pole = pole)
    (hf0 : f (pt 0) = pt 0) (hg : StripChart g D (pt 0) pole)
    (h1 : f (realPt 1) = realPt 1) (hg1 : g (realPt 1) = realPt 1) :
    EqOn f g (closure half) := by
  have hne : ∀ z ∈ H, f (pt z) ≠ pole := fun z hz h => by
    have hm := hfb.mapsTo (N17_2Chart.mem_half.2 hz)
    rw [h] at hm
    exact hD hm
  have hfpt : ∀ z ∈ H, f (pt z) = pt (localCoord f z) := fun z hz =>
    (N17_2Chart.pt_value (hne z hz)).symm
  have hF : IsConformalBijection (localCoord f) H {w | pt w ∈ D} := by
    refine ⟨fun z hz => (hfd z hz).differentiableWithinAt, ?_, ?_, ?_⟩
    · intro z hz
      show pt (localCoord f z) ∈ D
      rw [← hfpt z hz]
      exact hfb.mapsTo (N17_2Chart.mem_half.2 hz)
    · intro a ha b hb e
      have h2 : f (pt a) = f (pt b) := by rw [hfpt a ha, hfpt b hb, e]
      exact OnePoint.coe_injective
        (hfb.injOn (N17_2Chart.mem_half.2 ha) (N17_2Chart.mem_half.2 hb) h2)
    · intro w hw
      obtain ⟨p, hp, hpw⟩ := hfb.surjOn (show pt w ∈ D from hw)
      obtain ⟨z, hz, rfl⟩ := hp
      refine ⟨z, hz, OnePoint.coe_injective ?_⟩
      exact (hfpt z hz).symm.trans hpw
  have hG := N17_2Chart.conformal hD hg
  set θ := Function.invFunOn (localCoord g) H ∘ localCoord f with hθ
  have hθc : IsConformalBijection θ H H :=
    InteractingSLE.isConformalBijection_comp
      (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hG) hF
  have hGθ : ∀ z ∈ H, localCoord g (θ z) = localCoord f z := fun z hz =>
    (Function.invFunOn_pos (hG.2.surjOn (hF.2.mapsTo hz))).2
  have key : ∀ z ∈ H, g (pt (θ z)) = f (pt z) := fun z hz => by
    rw [N17_2Chart.chart_pt hD hg (hθc.2.mapsTo hz), hfpt z hz]
    exact congrArg pt (hGθ z hz)
  have hftend : Tendsto (fun z => f (pt z)) (cobounded ℂ ⊓ 𝓟 H) (𝓝 pole) := by
    have h2 : Tendsto pt (cobounded ℂ ⊓ 𝓟 H) (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := OnePoint.tendsto_coe_infty (X := ℂ)
        rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
        exact h.mono_left inf_le_left
      · filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
        exact subset_closure (N17_2Chart.mem_half.2 hz)
    have h3 := (hfc pole N17_2Chart.pole_mem).tendsto
    rw [hfp] at h3
    exact h3.comp h2
  have hinf : Tendsto θ (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ) := by
    have hcob : comap pt (𝓝 pole) = cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.comap_coe_nhds_infty
    refine (tendsto_comap_iff.2 ?_).mono_right hcob.le
    apply tendsto_nhds_of_unique_mapClusterPt
    intro q hq
    have hmap : map (pt ∘ θ) (cobounded ℂ ⊓ 𝓟 H) ≤ 𝓟 half := by
      refine tendsto_principal.2 ?_
      filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
      exact N17_2Chart.mem_half.2 (hθc.2.mapsTo hz)
    have hqc : q ∈ closure half := mem_closure_iff_clusterPt.2 (ClusterPt.mono hq hmap)
    have hlim : Tendsto (g ∘ (pt ∘ θ)) (cobounded ℂ ⊓ 𝓟 H) (𝓝 pole) := by
      refine hftend.congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
      exact (key z hz).symm
    have hcl : MapClusterPt (g q) (cobounded ℂ ⊓ 𝓟 H) (g ∘ (pt ∘ θ)) := by
      refine MapClusterPt.tendsto_comp' ?_ hq
      refine (hg.1.1.2 q hqc).tendsto.mono_left ?_
      exact inf_le_inf_left _ (hmap.trans (principal_mono.2 subset_closure))
    have hgq : g q = pole := eq_of_nhds_neBot (ClusterPt.mono hcl hlim)
    exact hg.2 hqc N17_2Chart.pole_mem (hgq.trans hg.1.2.2.symm)
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hθc hinf
  have hEq : EqOn f (g ∘ N17_2Chart.aff a b) half := by
    rintro _ ⟨z, hz, rfl⟩
    show f (pt z) = g (N17_2Chart.aff a b (pt z))
    rw [N17_2Chart.aff_pt, ← hab z hz, key z hz]
  have hEqc : EqOn f (g ∘ N17_2Chart.aff a b) (closure half) :=
    hEq.of_subset_closure hfc (hg.1.1.2.comp (N17_2Chart.continuous_aff ha b).continuousOn
      (N17_2Chart.mapsTo_aff ha b)) subset_closure subset_rfl
  have hb : b = 0 := by
    have h0 := hEqc N17_2Chart.pt_zero_mem
    have h2 : g (N17_2Chart.aff a b (pt 0)) = g (pt 0) := h0.symm.trans (hf0.trans hg.1.2.1.symm)
    have h3 := hg.2 (N17_2Chart.mapsTo_aff ha b N17_2Chart.pt_zero_mem) N17_2Chart.pt_zero_mem h2
    rw [N17_2Chart.aff_pt] at h3
    have h4 : (a : ℂ) * 0 + b = 0 := OnePoint.coe_injective h3
    simpa using h4
  have haff : N17_2Chart.aff a b (realPt 1) = realPt a := by
    rw [hb]
    show pt ((a : ℂ) * ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ)) = pt (a : ℂ)
    simp
  have ha1 : a = 1 := by
    have h0 := hEqc (N4_5J.realPt_mem_closure 1)
    rw [h1] at h0
    have h2 : g (realPt a) = g (realPt 1) := by
      rw [hg1, ← haff]
      exact h0.symm
    have h3 := hg.2 (N4_5J.realPt_mem_closure a) (N4_5J.realPt_mem_closure 1) h2
    have h4 : (a : ℂ) = ((1 : ℝ) : ℂ) := OnePoint.coe_injective h3
    exact_mod_cast h4
  intro p hp
  have h0 := hEqc hp
  have haffid : N17_2Chart.aff a b p = p := by
    rw [hb, ha1]
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((1 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) = pt z
      simp
  rw [h0]
  show g (N17_2Chart.aff a b p) = g p
  rw [haffid]

/-! ## The pocket to the right of a chord -/

theorem chord_pocket {Q : Curve} (hQ : LeftChord Q) :
    N9_8.ispec Q 1 (incident Q 1) ∧
    IsComp (H \ Q.finiteTrace) (points (incident Q 1).dom) ∧
    StripChart (incident Q 1).chart (onSphere (incident Q 1).dom) (pt 0) pole ∧
    (incident Q 1).chart '' Side.right.physicalRay = Side.right.physicalRay ∧
    (incident Q 1).chart (pt 0) = pt 0 ∧ (incident Q 1).chart pole = pole ∧
    (incident Q 1).chart (realPt 1) = realPt 1 := by
  obtain ⟨hisp, hof, hside, hbase, hfirst, hlast, hentry, hexit⟩ :=
    N7_3ActiveStep.full_ray_pocket_ext (c := Q) (s := .right) hQ.simple hQ.halfChord hQ.disj
  have hsign : Side.right.sign = 1 := rfl
  rw [hsign] at hisp hof hside hbase hfirst hlast hentry hexit
  refine ⟨hisp, hof.2.2.2.1, ?_, ?_, hentry, hexit, ?_⟩
  · have h := hof.2.2.2.2.1
    rw [hfirst, hlast] at h
    have h0 : Q.run 0 = pt 0 := hQ.start
    have h1 : Q.run 1 = pole := hQ.finish
    rwa [h0, h1] at h
  · have h : (incident Q 1).chart '' (incident Q 1).side.physicalRay =
        Side.right.physicalRay := hbase
    rwa [hside] at h
  · have h := hisp.2.2.1
    rwa [hside, hsign] at h

/-- The real line under a strip chart normalised as in `chord_pocket`. -/
theorem strip_real {G : SphereMap} {D : Region} (hG : StripChart G D (pt 0) pole)
    (hbase : G '' Side.right.physicalRay = Side.right.physicalRay) (hG0 : G (pt 0) = pt 0)
    (hGp : G pole = pole) :
    (∀ x, 0 ≤ x → G (realPt x) = realPt (value (G (realPt x))).re) ∧
    StrictMonoOn (fun x : ℝ => (value (G (realPt x))).re) (Ici 0) ∧
    (∀ u : ℝ, 0 ≤ u → ∃ b, 0 ≤ b ∧ G (realPt b) = realPt u) := by
  set k := fun x : ℝ => (value (G (realPt x))).re with hk
  have hpos : ∀ x : ℝ, 0 < x → ∃ u, 0 < u ∧ G (realPt x) = realPt u := fun x hx => by
    have : G (realPt x) ∈ Side.right.physicalRay := by
      rw [← hbase]
      exact ⟨_, ⟨x, mem_ray_right.2 hx, rfl⟩, rfl⟩
    obtain ⟨u, hu, hue⟩ := this
    exact ⟨u, mem_ray_right.1 hu, hue.symm⟩
  have h00 : G (realPt 0) = realPt 0 := by rw [realPt_zero, hG0]
  have hreal : ∀ x, 0 ≤ x → G (realPt x) = realPt (k x) := fun x hx => by
    refine eq_realPt_re ?_
    rcases hx.lt_or_eq with h | h
    · obtain ⟨u, -, hu⟩ := hpos x h
      exact ⟨u, hu.symm⟩
    · exact ⟨0, by rw [← h, h00]⟩
  have hne : ∀ x ∈ Ici (0 : ℝ), G (realPt x) ≠ pole := fun x hx => by
    rw [hreal x hx]
    exact chart_realPt_ne_pole _
  have hk0 : k 0 = 0 := by
    show (value (G (realPt 0))).re = 0
    rw [h00]
    rfl
  have hkpos : ∀ x, 0 ≤ x → 0 ≤ k x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · obtain ⟨u, hu, hue⟩ := hpos x h
      have : k x = u := by
        show (value (G (realPt x))).re = u
        rw [hue]
        rfl
      linarith
    · rw [← h, hk0]
  have hcont : ContinuousOn k (Ici 0) := continuousOn_re hG.1.1.2 hne
  have hinj : InjOn k (Ici 0) := fun a ha b hb e => by
    have h1 : G (realPt a) = G (realPt b) := by rw [hreal a ha, hreal b hb, e]
    have h2 := hG.2 (N4_5J.realPt_mem_closure a) (N4_5J.realPt_mem_closure b) h1
    have h3 : (a : ℂ) = (b : ℂ) := OnePoint.coe_injective h2
    exact_mod_cast h3
  refine ⟨hreal, strictMonoOn_Ici_of_injOn hcont hinj fun x hx => ?_, fun u hu => ?_⟩
  · rw [hk0]
    exact hkpos x hx
  · rcases hu.lt_or_eq with h | h
    · have : realPt u ∈ G '' Side.right.physicalRay := by
        rw [hbase]
        exact ⟨u, mem_ray_right.2 h, rfl⟩
      obtain ⟨_, ⟨b, hb, rfl⟩, hbu⟩ := this
      exact ⟨b, (mem_ray_right.1 hb).le, hbu⟩
    · exact ⟨0, le_rfl, by rw [h00, h]⟩

/-! ## The domain to the right of the past followed by the image of a chord -/

theorem affSph_eq_aff (a b : ℝ) : affSph a b = N17_2Chart.aff a b := by
  funext p
  induction p using OnePoint.rec with
  | infty => exact if_pos rfl
  | coe z =>
    show affSph a b (pt z) = pt ((a : ℂ) * z + b)
    exact if_neg (OnePoint.coe_ne_infty _)

section Domain
variable {F : SphereMap} {past : Curve} {y : ℝ} {Q : Curve}

theorem comp_image (T : PastChart F past y) (hQ : LeftChord Q) {V : Set ℂ}
    (hV : IsComp (H \ Q.finiteTrace) V) :
    IsComp (H \ (past.join (Q.map F)).finiteTrace) (localCoord F '' V) := by
  have haf := join_hyp T hQ
  have hft : (past.join (Q.map F)).finiteTrace = past.finiteTrace ∪ (Q.map F).finiteTrace :=
    N7_3Base.curve_finiteTrace_join haf
  obtain ⟨v0, hv0, rfl⟩ := hV
  set V := connectedComponentIn (H \ Q.finiteTrace) v0 with hVdef
  have hQclosed : IsClosed Q.finiteTrace :=
    (isCompact_Icc.image (N17_2Window.continuous_run Q) : IsCompact Q.trace).isClosed.preimage
      OnePoint.continuous_coe
  have hVsub : V ⊆ H \ Q.finiteTrace := connectedComponentIn_subset _ _
  have hVH : V ⊆ H := hVsub.trans sdiff_subset
  have hVopen : IsOpen V := (N1_1.isOpen_H.sdiff hQclosed).connectedComponentIn
  have hv0V : v0 ∈ V := mem_connectedComponentIn hv0
  have hsubA : localCoord F '' V ⊆ H \ (past.join (Q.map F)).finiteTrace := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h1, h2, h3⟩ := T.half_pt (hVH hv)
    refine ⟨h2, fun h => ?_⟩
    rw [hft] at h
    rcases h with h | h
    · exact h3 h
    · have h' : pt (localCoord F v) ∈ (Q.map F).trace := h
      rw [← h1, map_trace_eq T hQ] at h'
      obtain ⟨a, ha, hae⟩ := h'
      have hv' : pt v ∈ closure half \ Side.right.physicalRay := by
        refine ⟨subset_closure (N17_2Chart.mem_half.2 (hVH hv)), ?_⟩
        rintro ⟨u, -, hu⟩
        exact pt_ne_realPt (hVH hv) u hu.symm
      have := T.injOn (hQ.sub ha) hv' hae
      exact (hVsub hv).2 (show pt v ∈ Q.trace from this ▸ ha)
  have hcontF : ContinuousOn (localCoord F) H := T.diff.continuousOn
  refine ⟨localCoord F v0, hsubA (mem_image_of_mem _ hv0V), Subset.antisymm ?_ ?_⟩
  · exact (isPreconnected_connectedComponentIn.image _ (hcontF.mono hVH)).subset_connectedComponentIn
      (mem_image_of_mem _ hv0V) hsubA
  · have hopen : IsOpen (localCoord F '' V) := by
      have han := T.diff.analyticOnNhd N1_1.isOpen_H
      have hpre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
      rcases han.is_constant_or_isOpen hpre with ⟨c, hc⟩ | h
      · have h1 : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp
        have h2 : (2 : ℂ) * Complex.I ∈ H := show (0 : ℝ) < ((2 : ℂ) * Complex.I).im by simp
        have h3 := T.inj h1 h2 ((hc _ h1).trans (hc _ h2).symm)
        have h4 := congrArg Complex.im h3
        simp at h4
      · exact h V hVH hVopen
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
      ⟨localCoord F v0, mem_connectedComponentIn (hsubA (mem_image_of_mem _ hv0V)),
        mem_image_of_mem _ hv0V⟩ ?_
    rintro w ⟨hwcl, hwC⟩
    have hwA := connectedComponentIn_subset _ _ hwC
    have hwH : w ∈ H := hwA.1
    have hwJ := hwA.2
    rw [hft] at hwJ
    have hclV : closure (pt '' V) ⊆ closure half := by
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨v, hv, rfl⟩
      exact subset_closure (N17_2Chart.mem_half.2 (hVH hv))
    have himc : IsClosed (F '' closure (pt '' V)) :=
      (isClosed_closure.isCompact.image_of_continuousOn (T.cont.mono hclV)).isClosed
    have hsubim : pt '' (localCoord F '' V) ⊆ F '' closure (pt '' V) := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨pt v, subset_closure (mem_image_of_mem _ hv), (T.half_pt (hVH hv)).1⟩
    have hwim : pt w ∈ F '' closure (pt '' V) :=
      closure_minimal hsubim himc
        (image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hwcl))
    obtain ⟨a, ha, haw⟩ := hwim
    have hane : a ≠ pole := fun h => by
      rw [h, T.pole_eq] at haw
      exact OnePoint.coe_ne_infty w haw.symm
    obtain ⟨α, rfl⟩ : ∃ α, a = pt α := ⟨value a, (N17_2Chart.pt_value hane).symm⟩
    have hαcl : α ∈ closure V := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact ha
    have hαim : 0 ≤ α.im := N1_1.mem_closure_half (hclV ha)
    have hαH : α ∈ H := by
      rcases hαim.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [pt_eq_realPt h.symm] at haw
        rcases T.real_cases α.re with h' | h'
        · rw [haw] at h'
          exact hwJ (Or.inl h')
        · rw [haw] at h'
          obtain ⟨u, hu⟩ := h'
          exact pt_ne_realPt hwH u hu.symm
    have hαQ : α ∉ Q.finiteTrace := fun h => by
      refine hwJ (Or.inr ?_)
      show pt w ∈ (Q.map F).trace
      rw [← haw, map_trace_eq T hQ]
      exact ⟨pt α, h, rfl⟩
    have hins : IsPreconnected (insert α V) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hαcl subset_closure)
    have hαV : α ∈ V :=
      hins.subset_connectedComponentIn (mem_insert_of_mem _ hv0V)
        (insert_subset (show α ∈ H \ Q.finiteTrace from ⟨hαH, hαQ⟩) hVsub) (mem_insert _ _)
    refine ⟨α, hαV, OnePoint.coe_injective ?_⟩
    exact ((T.half_pt hαH).1.symm).trans haw

/-- The chart of the pocket of the past followed by the image of a chord. -/
theorem pocket_chart (T : PastChart F past y) (hQ : LeftChord Q) {l : ℝ} (hl : 0 < l)
    (hl1 : F (realPt (l + y)) = realPt 1) :
    ∃ m b : ℝ, 0 < m ∧ 0 ≤ b ∧ (incident Q 1).chart (realPt b) = realPt y ∧
      (incident Q 1).chart (realPt (m + b)) = realPt (l + y) ∧
      ∀ x : K, N7_3Pocket.wallChartAt .right 1 (past.join (Q.map F)) x =
        F ((incident Q 1).chart (affSph m b x)) := by
  obtain ⟨-, hQcomp, hG, hGbase, hG0, hGp, -⟩ := chord_pocket hQ
  set G := (incident Q 1).chart with hGdef
  set V := points (incident Q 1).dom with hVdef
  obtain ⟨hGreal, hGmono, hGsurj⟩ := strip_real hG hGbase hG0 hGp
  obtain ⟨b, hb0, hbe⟩ := hGsurj y T.y0
  obtain ⟨c, hc0, hce⟩ := hGsurj (l + y) (by linarith [T.y0])
  have hkb : (value (G (realPt b))).re = y := by rw [hbe]; rfl
  have hkc : (value (G (realPt c))).re = l + y := by rw [hce]; rfl
  have hbc : b < c := (hGmono.lt_iff_lt hb0 hc0).1 (by
    show (value (G (realPt b))).re < (value (G (realPt c))).re
    rw [hkb, hkc]; linarith)
  set m := c - b with hmdef
  have hm : 0 < m := sub_pos.2 hbc
  have hmb : m + b = c := by simp [hmdef]
  refine ⟨m, b, hm, hb0, hbe, by rw [hmb]; exact hce, ?_⟩
  set f : SphereMap := fun p => F (G (N17_2Chart.aff m b p)) with hfdef
  have hVH : V ⊆ H := by
    obtain ⟨v0, -, e⟩ := hQcomp
    rw [e]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hGbij : BijOn G half (pt '' V) := hG.1.1.1.2.2.1
  have hGcl : MapsTo G (closure half) (closure half) := by
    have hsub : pt '' V ⊆ half := by
      rintro _ ⟨v, hv, rfl⟩
      exact N17_2Chart.mem_half.2 (hVH hv)
    refine MapsTo.closure_of_continuousOn (fun p hp => hsub (hGbij.mapsTo hp)) hG.1.1.2
  have hsur : SurjOn (N17_2Chart.aff m b) half half := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 < z.im := hz
    refine ⟨pt ((z - (b : ℂ)) / (m : ℂ)), N17_2Chart.mem_half.2 ?_, ?_⟩
    · rw [Complex.div_ofReal_im]
      simpa using div_pos hz0 hm
    · have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [N17_2Chart.aff_pt]
      congr 1
      field_simp
      ring
  have haffinj : Function.Injective (N17_2Chart.aff m b) := by
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    refine Option.map_injective fun a a' e => ?_
    exact mul_left_cancel₀ hmc (add_right_cancel e)
  have haffb : BijOn (N17_2Chart.aff m b) half half :=
    ⟨N17_2Chart.mapsTo_aff_half hm b, haffinj.injOn, hsur⟩
  have hGaff : BijOn (fun p => G (N17_2Chart.aff m b p)) half (pt '' V) := hGbij.comp haffb
  have hFD : BijOn F (pt '' V) (pt '' (localCoord F '' V)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨localCoord F v, mem_image_of_mem _ hv, (T.half_pt (hVH hv)).1.symm⟩
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ e
      rw [(T.half_pt (hVH hv)).1, (T.half_pt (hVH hv')).1] at e
      rw [T.inj (hVH hv) (hVH hv') (OnePoint.coe_injective e)]
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨pt v, mem_image_of_mem _ hv, (T.half_pt (hVH hv)).1⟩
  have hfb : BijOn f half (pt '' (localCoord F '' V)) := hFD.comp hGaff
  have hfc : ContinuousOn f (closure half) :=
    T.cont.comp (hG.1.1.2.comp (N17_2Chart.continuous_aff hm b).continuousOn
      (N17_2Chart.mapsTo_aff hm b)) (hGcl.comp (N17_2Chart.mapsTo_aff hm b))
  have hfd : ∀ z ∈ H, DifferentiableAt ℂ (localCoord f) z := fun z hz => by
    have hz0 : 0 < z.im := hz
    have haz : (m : ℂ) * z + b ∈ H := by
      show 0 < ((m : ℂ) * z + b).im
      simpa using mul_pos hm hz0
    have hloc : ∀ z' ∈ H, localCoord f z' = localCoord F (localCoord G ((m : ℂ) * z' + b)) := by
      intro z' hz'
      have hz0' : 0 < z'.im := hz'
      have haz' : (m : ℂ) * z' + b ∈ H := by
        show 0 < ((m : ℂ) * z' + b).im
        simpa using mul_pos hm hz0'
      have h1 : G (pt ((m : ℂ) * z' + b)) = pt (localCoord G ((m : ℂ) * z' + b)) :=
        N17_2Chart.chart_pt (by
          rintro ⟨v, -, hv⟩
          exact OnePoint.coe_ne_infty v hv) hG haz'
      show value (F (G (N17_2Chart.aff m b (pt z')))) = _
      rw [N17_2Chart.aff_pt, h1]
      rfl
    have hGz : localCoord G ((m : ℂ) * z + b) ∈ H := by
      have hD : pole ∉ pt '' V := by
        rintro ⟨v, -, hv⟩
        exact OnePoint.coe_ne_infty v hv
      have := (N17_2Chart.conformal hD hG).2.mapsTo haz
      obtain ⟨v, hv, hve⟩ := this
      rw [← OnePoint.coe_injective hve]
      exact hVH hv
    have hD : pole ∉ pt '' V := by
      rintro ⟨v, -, hv⟩
      exact OnePoint.coe_ne_infty v hv
    have hdG : DifferentiableAt ℂ (localCoord G) ((m : ℂ) * z + b) :=
      (N17_2Chart.conformal hD hG).1.differentiableAt (N1_1.isOpen_H.mem_nhds haz)
    have hdF : DifferentiableAt ℂ (localCoord F) (localCoord G ((m : ℂ) * z + b)) :=
      T.diff.differentiableAt (N1_1.isOpen_H.mem_nhds hGz)
    have hd := hdF.comp z (hdG.comp z (f := fun z' : ℂ => (m : ℂ) * z' + b)
      (by fun_prop))
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (N1_1.isOpen_H.mem_nhds hz) hloc)
  have hfp : f pole = pole := by
    show F (G (N17_2Chart.aff m b pole)) = pole
    rw [show N17_2Chart.aff m b pole = pole from rfl, hGp, T.pole_eq]
  have haffr : ∀ x : ℝ, N17_2Chart.aff m b (realPt x) = realPt (m * x + b) := fun x => by
    rw [← affSph_eq_aff, affSph]
    rw [if_neg (chart_realPt_ne_pole x)]
    show pt ((m : ℂ) * (x : ℂ) + b) = pt ((m * x + b : ℝ) : ℂ)
    push_cast
    rfl
  have hf0 : f (pt 0) = pt 0 := by
    show F (G (N17_2Chart.aff m b (pt 0))) = pt 0
    rw [← realPt_zero, haffr, mul_zero, zero_add, hbe, T.zero, realPt_zero]
  have hf1 : f (realPt 1) = realPt 1 := by
    show F (G (N17_2Chart.aff m b (realPt 1))) = realPt 1
    rw [haffr, mul_one, hmb, hce, hl1]
  have hQ' := map_leftChord T hQ
  obtain ⟨hisp, hPcomp, hP, -, -, -, hP1⟩ := chord_pocket hQ'
  set J := past.join (Q.map F) with hJ
  set W := points (incident J 1).dom with hW
  have hWV : W = localCoord F '' V := by
    have hVc := comp_image T hQ hQcomp
    have hJc : IsCompact J.trace := isCompact_Icc.image (N17_2Window.continuous_run J)
    have h1J : realPt 1 ∉ J.trace := fun h =>
      Set.disjoint_left.1 hQ'.disj h ⟨1, mem_ray_right.2 one_pos, rfl⟩
    have hnhds : (pt ⁻¹' J.traceᶜ) ∈ 𝓝 (1 : ℂ) := by
      refine (hJc.isClosed.isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds ?_
      show pt 1 ∉ J.trace
      have e1 : realPt 1 = pt 1 := by simp [realPt]
      rwa [e1] at h1J
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    set S := H ∩ ball (1 : ℂ) r with hS
    have hSp : IsPreconnected S :=
      ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    have hSA : S ⊆ H \ J.finiteTrace := fun z hz => ⟨hz.1, fun h => hball hz.2 h⟩
    have hmeet : ∀ {U : Set ℂ}, U ⊆ H → (U ∩ ball (1 : ℂ) r).Nonempty → (U ∩ S).Nonempty :=
      fun hU ⟨u, hu, hub⟩ => ⟨u, hu, hU hu, hub⟩
    refine comp_eq_of_meet hPcomp hVc hSp hSA (hmeet ?_ ?_) (hmeet ?_ ?_)
    · obtain ⟨v0, -, e⟩ := hPcomp
      rw [e]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    · refine meets_ball (g := fun e : ℝ =>
        (incident J 1).chart (pt (((1 : ℝ) : ℂ) + (e : ℂ) * Complex.I))) ?_ ?_ hr
      · have := tendsto_up hP.1.1.2 1
        rwa [hP1] at this
      · filter_upwards [self_mem_nhdsWithin] with e he
        refine hP.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 ?_)
        have : (0 : ℝ) < e := he
        simpa using this
    · rintro _ ⟨v, hv, rfl⟩
      exact (T.half_pt (hVH hv)).2.1
    · refine meets_ball (g := fun e : ℝ =>
        f (pt (((1 : ℝ) : ℂ) + (e : ℂ) * Complex.I))) ?_ ?_ hr
      · have := tendsto_up hfc 1
        rwa [hf1] at this
      · filter_upwards [self_mem_nhdsWithin] with e he
        refine hfb.mapsTo (N17_2Chart.mem_half.2 ?_)
        have : (0 : ℝ) < e := he
        simpa using this
  have hD : pole ∉ onSphere (incident J 1).dom := by
    rintro ⟨v, -, hv⟩
    exact OnePoint.coe_ne_infty v hv
  have hfb' : BijOn f half (onSphere (incident J 1).dom) := by
    have e : onSphere (incident J 1).dom = pt '' (localCoord F '' V) := by
      show pt '' W = _
      rw [hWV]
    rw [e]
    exact hfb
  have huniq := chart_eq_strip hD hfb' hfc hfd hfp hf0 hP hf1 hP1
  intro x
  have hx1 : (1 : ℝ) ∈ Side.right.ray := mem_ray_right.2 one_pos
  have hspec := (N7_3Pocket.wallChartAt_spec hx1 hisp) x.2
  rw [N7_3Pocket.fill_at _ x.2] at hspec
  rw [hspec, ← huniq x.2, affSph_eq_aff]

end Domain

/-! ## The straight chord -/

theorem alongRay_trace_axis (s : Side) {p : Sph} (hp : p ∈ (alongRay s).trace) :
    p = pole ∨ ∃ t : ℝ, 0 ≤ t ∧ p = realPt (s.sign * t) := by
  rw [N7_3Base.alongRay_eq_ofRaw, N4_1.trace_ofRaw] at hp
  obtain ⟨u, rfl⟩ := hp
  dsimp only [N7_3Base.rawAlongRay, ContinuousMap.coe_mk]
  by_cases h : (u : ℝ) < 1
  · refine Or.inr ⟨(u : ℝ) / (1 - (u : ℝ)), div_nonneg u.2.1 (by linarith), ?_⟩
    change (if (u : ℝ) < 1 then realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) else pole) = _
    rw [if_pos h, mul_div_assoc]
  · exact Or.inl (if_neg h)

theorem leftChord_alongRay : LeftChord (alongRay .left) := by
  refine
    { simple := N7_4.alongRay_simple .left, start := N7_3Base.alongRay_start .left,
      finish := N7_3Base.alongRay_finish .left, in_cl := N7_3Base.alongRay_trace_subset .left,
      disj := ?_ }
  rw [Set.disjoint_left]
  rintro p hp ⟨u, hu, rfl⟩
  have hu0 := mem_ray_right.1 hu
  rcases alongRay_trace_axis .left hp with h | ⟨t, ht, h⟩
  · exact chart_realPt_ne_pole u h
  · have h1 : (u : ℂ) = ((Side.left.sign * t : ℝ) : ℂ) := OnePoint.coe_injective h
    have h2 : u = Side.left.sign * t := by exact_mod_cast h1
    have h3 : Side.left.sign * t = -t := by simp [Side.sign]
    linarith

theorem alongRay_chart :
    EqOn (incident (alongRay .left) 1).chart id (closure half) := by
  obtain ⟨-, hcomp, hG, -, -, -, hG1⟩ := chord_pocket leftChord_alongRay
  set V := points (incident (alongRay .left) 1).dom with hV
  have hft : H \ (alongRay .left).finiteTrace = H := by
    refine sdiff_eq_left.2 (Set.disjoint_left.2 fun z hz h => ?_)
    have h' : pt z ∈ (alongRay .left).trace := h
    rcases alongRay_trace_axis .left h' with h | ⟨t, -, h⟩
    · exact OnePoint.coe_ne_infty z h
    · exact pt_ne_realPt hz _ h
  have hVH : V = H := by
    obtain ⟨v0, hv0, e⟩ := hcomp
    rw [hft] at hv0 e
    rw [e]
    have hpre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
    exact (connectedComponentIn_subset _ _).antisymm
      (hpre.subset_connectedComponentIn hv0 subset_rfl)
  have hD : pole ∉ onSphere (incident (alongRay .left) 1).dom := by
    rintro ⟨v, -, hv⟩
    exact OnePoint.coe_ne_infty v hv
  have hid : BijOn id half (onSphere (incident (alongRay .left) 1).dom) := by
    have e : onSphere (incident (alongRay .left) 1).dom = half := by
      show pt '' V = pt '' H
      rw [hVH]
    rw [e]
    exact bijOn_id _
  have h := chart_eq_strip (f := id) hD hid continuousOn_id
    (fun z _ => by
      have e : localCoord id = fun w : ℂ => w := rfl
      rw [e]
      exact differentiableAt_fun_id) rfl rfl hG rfl hG1
  exact h.symm

/-! ## Card 35 -/

theorem last_chart {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0)
    {z : CodedCursor} (hz : CodeGeom k w z) (hl : lastConn z) : LastChartData w z := by
  obtain ⟨h0, c, y, hgeom, hnd, hcw, hpast, hch, T⟩ := pastChart_of_codeGeom hz
  set F := c.chart with hF
  set past := z.2.2.2 with hpastdef
  have heval : ∀ a ∈ closure half, N42_1ChartRead.eval z.1 a = F a := fun a ha => by
    unfold N42_1ChartRead.eval
    rw [dif_pos ha]
    exact (hch ⟨a, ha⟩).symm
  have hevalr : ∀ x : ℝ, N42_1ChartRead.eval z.1 (realPt x) = F (realPt x) := fun x =>
    heval _ (N4_5J.realPt_mem_closure x)
  have hFr : ∀ x : ℝ, F (realPt x) ≠ pole := fun x => T.finite x (by simp)
  -- the image of the point `l + y`
  have hex : ∃ x : ℝ, y < x ∧ F (realPt x) = realPt 1 := by
    set h := fun x : ℝ => (value (F (realPt x))).re with hh
    have hreal : ∀ x, y ≤ x → F (realPt x) = realPt (h x) := fun x hx => by
      refine eq_realPt_re ?_
      rcases hx.lt_or_eq with h' | h'
      · obtain ⟨u, -, hu⟩ := T.right x h'
        exact ⟨u, hu⟩
      · exact ⟨0, by rw [← h', T.zero, realPt_zero]⟩
    have hhy : h y = 0 := by
      show (value (F (realPt y))).re = 0
      rw [T.zero]
      rfl
    have hpos : ∀ x, y < x → 0 < h x := fun x hx => by
      obtain ⟨u, hu, hue⟩ := T.right x hx
      have : h x = u := by
        show (value (F (realPt x))).re = u
        rw [← hue]
        rfl
      rw [this]
      exact mem_ray_right.1 hu
    have htend : Tendsto (fun x => F (realPt x)) atTop (𝓝 pole) := by
      have h1 : Tendsto realPt atTop (𝓝[closure half] pole) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_realPt_pole (f := id) tendsto_abs_atTop_atTop,
          Eventually.of_forall N4_5J.realPt_mem_closure⟩
      have h2 := (T.cont pole N17_2Chart.pole_mem).tendsto
      rw [T.pole_eq] at h2
      exact h2.comp h1
    have hnorm := value_tendsto htend (Eventually.of_forall hFr)
    obtain ⟨X, hX1, hXy⟩ := ((hnorm.eventually_ge_atTop 1).and (eventually_gt_atTop y)).exists
    have hX : 1 ≤ h X := by
      have e : value (F (realPt X)) = (h X : ℂ) := by
        rw [hreal X hXy.le]
        rfl
      rw [e, Complex.norm_real, Real.norm_of_nonneg (hpos X hXy).le] at hX1
      exact hX1
    have hcont : ContinuousOn h (Icc y X) := continuousOn_re T.cont fun x _ => hFr x
    obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc hXy.le hcont
      (show (1 : ℝ) ∈ Icc (h y) (h X) from ⟨by rw [hhy]; exact zero_le_one, hX⟩)
    refine ⟨x, lt_of_le_of_ne hx.1 fun e => ?_, by rw [hreal x hx.1, hx1]⟩
    rw [← e, hhy] at hx1
    exact zero_ne_one hx1
  obtain ⟨x1, hx1y, hx1⟩ := hex
  set l := x1 - y with hldef
  have hl0 : 0 < l := sub_pos.2 hx1y
  have hl1 : F (realPt (l + y)) = realPt 1 := by
    rw [show l + y = x1 by simp [hldef]]
    exact hx1
  -- the left ray
  set σ := fun t : ℝ => -(value (F (realPt (-t)))).re with hσ
  have hσc : ContinuousOn σ (Ici 0) :=
    ((continuousOn_re T.cont (S := univ) fun x _ => hFr x).comp continuous_neg.continuousOn
      (mapsTo_univ _ _)).neg
  have hleft : ∀ t, 0 < t → F (realPt (-t)) = realPt (-(σ t)) ∧ 0 < σ t := fun t ht => by
    obtain ⟨u, hu, hue⟩ := T.left (-t) (by linarith)
    have hσt : σ t = -u := by
      show -(value (F (realPt (-t)))).re = -u
      rw [← hue]
      rfl
    refine ⟨by rw [hσt, neg_neg, hue], ?_⟩
    rw [hσt]
    exact neg_pos.2 (mem_ray_left.1 hu)
  have h0lim : Tendsto σ (𝓝[>] 0) (𝓝 (σ 0)) :=
    (hσc 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hσ00 : 0 ≤ σ 0 := by
    refine ge_of_tendsto h0lim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hleft t ht).2.le
  have hσ0le : ∀ t, 0 < t → σ 0 ≤ σ t := fun t ht => by
    refine le_of_tendsto h0lim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact (T.mono hs.1 ht hs.2).le
  have hσmono : StrictMonoOn σ (Ici 0) := by
    intro a ha b _ hab
    have hb0 : 0 < b := lt_of_le_of_lt ha hab
    rcases (show (0 : ℝ) ≤ a from ha).lt_or_eq with h | h
    · exact T.mono h hb0 hab
    · rw [← h]
      have h2 : (0 : ℝ) < b / 2 := by linarith
      exact lt_of_le_of_lt (hσ0le _ h2) (T.mono h2 hb0 (by linarith))
  have hσreal : ∀ t, 0 ≤ t → F (realPt (-t)) = realPt (-(σ t)) := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact (hleft t h).1
    · rw [← h, neg_zero]
      have hcl : IsClosed {p : ℂ | p.im = 0} := isClosed_eq Complex.continuous_im continuous_const
      have himc : Tendsto (fun s : ℝ => value (F (realPt (-s)))) (𝓝[>] 0)
          (𝓝 (value (F (realPt (-0))))) := by
        have hr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
        have hFc : Continuous fun s : ℝ => F (realPt (-s)) :=
          T.cont.comp_continuous (hr.comp continuous_neg)
            fun s => N4_5J.realPt_mem_closure _
        have hv : ContinuousAt value (F (realPt (-0))) := by
          rw [← N17_2Chart.pt_value (hFr (-0))]
          exact continuousAt_value _
        exact (hv.tendsto.comp hFc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have him : (value (F (realPt (-0)))).im = 0 := by
        refine hcl.mem_of_tendsto himc ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        show (value (F (realPt (-s)))).im = 0
        rw [(hleft s hs).1]
        exact Complex.ofReal_im _
      have hp := N17_2Chart.pt_value (hFr (-0))
      rw [pt_eq_realPt him, neg_zero] at hp
      rw [neg_zero] at *
      rw [← hp]
      show realPt (value (F (realPt 0))).re = realPt (-(σ 0))
      simp [hσ]
  have hσtop : Tendsto σ atTop atTop := by
    have htend : Tendsto (fun t => F (realPt (-t))) atTop (𝓝 pole) := by
      have h1 : Tendsto (fun t : ℝ => realPt (-t)) atTop (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_realPt_pole (f := Neg.neg) ?_,
          Eventually.of_forall fun t => N4_5J.realPt_mem_closure _⟩
        simpa only [abs_neg] using tendsto_abs_atTop_atTop
      have h2 := (T.cont pole N17_2Chart.pole_mem).tendsto
      rw [T.pole_eq] at h2
      exact h2.comp h1
    refine (value_tendsto htend (Eventually.of_forall fun t => hFr _)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have e : value (F (realPt (-t))) = ((-(σ t) : ℝ) : ℂ) := by
      rw [(hleft t ht).1]
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (hleft t ht).2]
  -- the finished arc with the straight chord
  have hcon := N7_3Geometry.cursorGeom_connect hk hgeom hnd (by rw [hcw]; exact hl.2.1)
  have hcc : c.connect k .left = c.complete (alongRay .left) := by
    have hE : c.w.sites .left ∩ Side.left.ray = ∅ := by rw [hcw]; exact hl.2.2
    unfold Cursor.connect
    exact if_pos hE
  rw [hcc] at hcon
  have hmapQ : ∀ Q : Curve, Q.trace ⊆ closure half → mapCurve z.1 Q = Q.map F := fun Q hQ =>
    N42_1RecordOperations.mapCurve_eq T.cont (fun a => (hch a).symm) hQ
  set J := past.join ((alongRay .left).map F) with hJ
  have hJc : (c.complete (alongRay .left)).past = J := by
    show c.past.join ((alongRay .left).map c.chart) = J
    rw [hpast]
  have hJpiece : PieceSpec .left w J := hJc ▸ hcon.piece
  have hJfin : J.finish = pole := by
    have h := hcon.finish_eq
    have hd : (c.complete (alongRay .left)).done = true := rfl
    rw [hd, hJc] at h
    simpa using h
  set p : TermArc := ⟨k, .left, w, h0, J⟩ with hp
  have hgood : p.good := N7_3Geometry.termArc_good_of_pieceSpec hk hJfin hJpiece
  obtain ⟨-, -, hJs, hJd, hJof, -, hJdesc, -⟩ := hgood
  -- the chart of the finished arc
  obtain ⟨m, b, hm, hb, hbe, hce, hchart⟩ := pocket_chart T leftChord_alongRay hl0 hl1
  have hid := alongRay_chart
  have hby : b = y := by
    rw [hid (N4_5J.realPt_mem_closure b)] at hbe
    have h1 : (b : ℂ) = (y : ℂ) := OnePoint.coe_injective hbe
    exact_mod_cast h1
  have hml : m = l := by
    rw [hid (N4_5J.realPt_mem_closure _)] at hce
    have h1 : ((m + b : ℝ) : ℂ) = ((l + y : ℝ) : ℂ) := OnePoint.coe_injective hce
    have h2 : m + b = l + y := by exact_mod_cast h1
    linarith
  have haffmem : ∀ a ∈ closure half, affSph l y a ∈ closure half := fun a ha => by
    rw [affSph_eq_aff]
    exact N17_2Chart.mapsTo_aff hl0 y ha
  have hwall : ∀ x : K, N7_3Pocket.wallChartAt .right 1 J x = F (affSph l y x) := fun x => by
    have h := hchart x
    rw [hby, hml] at h
    rw [h, hid (haffmem _ x.2)]
    rfl
  have hret : ∀ x : ℝ, p.retained.chart (realPt x) = F (realPt (l * x + y)) := fun x => by
    have hx := N4_5J.realPt_mem_closure x
    have hP : p.retained.chart = (incident J 1).chart := rfl
    have hspec := (N7_3Pocket.wallChartAt_spec (mem_ray_right.2 one_pos)
      (chord_pocket (map_leftChord T leftChord_alongRay)).1) hx
    rw [N7_3Pocket.fill_at _ hx] at hspec
    rw [hP, ← hspec]
    refine (hwall ⟨realPt x, hx⟩).trans ?_
    show F (affSph l y (realPt x)) = _
    rw [affSph, if_neg (chart_realPt_ne_pole x)]
    show F (pt ((l : ℂ) * (x : ℂ) + y)) = F (pt ((l * x + y : ℝ) : ℂ))
    push_cast
    rfl
  -- the remaining wall of the finished arc
  have hbank : bank p.retained.chart p.side = p.arc.openTrace :=
    N7_3Geometry.retained_bank hJs ⟨hJpiece.start_eq, hJfin, hJpiece.in_cl⟩ hJpiece.disj_opp
  have hfp := N7_3ActiveStep.full_ray_pocket_ext hJs
    ⟨hJpiece.start_eq, hJfin, hJpiece.in_cl⟩ hJpiece.disj_opp
  obtain ⟨n, bb, v, hbm, hbpos, hv0, hvm⟩ :=
    N7_3Geometry.exposed_piecewise_const_of_pieces_termArc (p := p) hJof hJs hbank
      (by
        have h0' : (incident p.arc p.side.opp.sign).first = 0 := hfp.2.2.2.2.1
        have := hJof.2.2.2.2.1.1.2.1
        rwa [show p.retained.first = 0 from h0'] at this)
      (by
        have h1' : (incident p.arc p.side.opp.sign).last = 1 := hfp.2.2.2.2.2.1
        have := hJof.2.2.2.2.1.1.2.2
        rwa [show p.retained.last = 1 from h1'] at this)
      hJpiece.finite_pieces
  have hloc : ∀ r, 0 < r → r ∉ range bb → ∀ᶠ r' in 𝓝 r, p.exposed r' = p.exposed r := by
    intro r hr hrb
    have hne : ∀ i, r ≠ bb i := fun i h => hrb ⟨i, h.symm⟩
    have hside : ∀ᶠ r' in 𝓝 r, 0 < r' ∧ ∀ i, (bb i < r → bb i < r') ∧ (r < bb i → r' < bb i) := by
      refine (eventually_gt_nhds hr).and (eventually_all.2 fun i => ?_)
      rcases lt_or_gt_of_ne (hne i) with h | h
      · filter_upwards [eventually_lt_nhds h] with r' hr'
        exact ⟨fun h' => absurd h' (not_lt.2 h.le), fun _ => hr'⟩
      · filter_upwards [eventually_gt_nhds h] with r' hr'
        exact ⟨fun _ => hr', fun h' => absurd h' (not_lt.2 h.le)⟩
    filter_upwards [hside] with r' ⟨hr', hs⟩
    set I := Finset.univ.filter fun i => bb i < r with hI
    rcases I.eq_empty_or_nonempty with hIe | hIn
    · have habove : ∀ i, r < bb i := fun i => by
        rcases lt_or_gt_of_ne (hne i) with h | h
        · exact h
        · have : i ∈ I := by simp [hI, h]
          rw [hIe] at this
          exact absurd this (Finset.notMem_empty i)
      have key : ∀ t, 0 < t → (∀ i, t < bb i) → p.exposed t = v 0 := fun t ht htb => by
        refine hv0 t ⟨ht, ?_⟩
        split_ifs with hn
        · exact htb _
        · linarith
      rw [key r' hr' fun i => (hs i).2 (habove i), key r hr habove]
    · set i := I.max' hIn with hi
      have hir : bb i < r := (Finset.mem_filter.1 (I.max'_mem hIn)).2
      have habove : ∀ j, i < j → r < bb j := fun j hj => by
        rcases lt_or_gt_of_ne (hne j) with h | h
        · exact h
        · have : j ∈ I := by simp [hI, h]
          exact absurd (I.le_max' j this) (not_le.2 hj)
      rw [hvm i r' ((hs i).1 hir) fun j hj => (hs j).2 (habove j hj), hvm i r hir habove]
  set v0 := p.remaining with hv0def
  set S : Finset ℝ := Finset.univ.image bb ∪ (v0.steps.map Prod.fst).toFinset with hS
  have hrem : ∀ r, 0 < r → r ∉ S → p.exposed r = v0.val r := by
    intro r hr hrS
    have hrb : r ∉ range bb := by
      rintro ⟨i, hi⟩
      exact hrS (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩))
    have hrv : r ∉ v0.steps.map Prod.fst := fun h =>
      hrS (Finset.mem_union_right _ (List.mem_toFinset.2 h))
    have hnear := ((hloc r hr hrb).and (N7_3Geometry.wall_val_eventually_eq v0 hrv)).and
      (eventually_gt_nhds hr)
    obtain ⟨a, b', hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnear
    have hpos : volume (Ioo a b') ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (by linarith [hab.1, hab.2])).ne'
    have hpos' : (volume.restrict (Ioi (0 : ℝ))) (Ioo a b') ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left (show Ioo a b' ⊆ Ioi (0 : ℝ) from fun t ht => (hsub ht).2)]
      exact hpos
    obtain ⟨t, ht, hte⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos'
      (ae_restrict_of_ae (s := Ioo a b') hJdesc.2.2)
    obtain ⟨⟨h1, h2⟩, -⟩ := hsub ht
    rw [← h1, ← h2.2, hte]
  have hsgn : Side.left.sign = -1 := rfl
  refine ⟨l, y, σ, hl0, T.y0, (hevalr y).trans T.zero, (hevalr _).trans hl1,
    (heval _ N17_2Chart.pole_mem).trans T.pole_eq, ?_, ?_, hσmono, hσc, hσtop, hσ00,
    fun t ht => (hevalr _).trans (hσreal t ht), ?_, ?_,
    ⟨v0, hJdesc.1, hJdesc.2.1, S, ?_⟩, ?_⟩
  · intro a ha hap
    rw [heval a ha]
    rcases closure_half_cases ha with h | ⟨u, rfl, hu⟩
    · exact absurd h hap
    · exact T.finite u hu
  · intro a ha hr
    rw [heval a ha] at hr
    rcases closure_half_cases ha with h | ⟨u, rfl, hu⟩
    · rw [h, T.pole_eq] at hr
      obtain ⟨x, hx⟩ := hr
      exact absurd hx (chart_realPt_ne_pole x)
    · rcases hu.lt_or_eq with h | h
      · obtain ⟨x, hx⟩ := hr
        exact absurd hx.symm (T.half_ne_realPt h x)
      · exact ⟨u.re, (pt_eq_realPt h.symm).symm⟩
  · intro u hu hmem
    rw [hevalr] at hmem ⊢
    obtain ⟨s, hs, hse⟩ := hmem
    have hs0 := mem_ray_left.1 hs
    have hx0 : 0 < -u := by linarith
    have hval : |(value (F (realPt (-u)))).re| = -s := by
      rw [← hse]
      show |s| = -s
      exact abs_of_neg hs0
    rw [hval]
    rcases lt_trichotomy (-u) y with h | h | h
    · by_contra hcon'
      have hlt : σ 0 < -s := not_le.1 hcon'
      obtain ⟨X, hX1, hX0⟩ := ((hσtop.eventually_ge_atTop (-s)).and (eventually_gt_atTop 0)).exists
      obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hX0.le (hσc.mono Icc_subset_Ici_self)
        (show -s ∈ Icc (σ 0) (σ X) from ⟨hlt.le, hX1⟩)
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun e => by
        rw [← e] at hts
        exact hlt.ne hts
      have e1 : F (realPt (-t)) = F (realPt (-u)) := by
        rw [(hleft t ht0).1, hts, neg_neg, hse]
      refine Set.disjoint_left.1 T.disj
        ⟨_, ⟨-t, mem_ray_left.2 (by linarith), rfl⟩, rfl⟩ ?_
      rw [e1]
      exact T.mid _ hx0 h
    · rw [h, T.zero, ← realPt_zero] at hse
      have h1 : (s : ℂ) = ((0 : ℝ) : ℂ) := OnePoint.coe_injective hse
      have h2 : s = 0 := by exact_mod_cast h1
      exact absurd h2 hs0.ne
    · obtain ⟨s', hs', hse'⟩ := T.right _ h
      rw [← hse'] at hse
      have h1 : (s : ℂ) = (s' : ℂ) := OnePoint.coe_injective hse
      have h2 : s = s' := by exact_mod_cast h1
      have := mem_ray_right.1 hs'
      linarith
  · intro x
    have hx := x.2
    rw [hmapQ _ leftChord_alongRay.in_cl, heval _ (haffmem _ hx)]
    exact hwall x
  · intro r hr hrS
    have h := hrem r hr hrS
    have hiff : p.original r ↔
        ∀ᶠ a in 𝓝 r, N42_1ChartRead.eval z.1 (realPt (-(l * a - y))) ∈
          Side.left.physicalRay := by
      refine eventually_congr (Eventually.of_forall fun a => ?_)
      show p.retained.chart (realPt (Side.left.sign * a)) ∈ Side.left.physicalRay ↔ _
      rw [hsgn, hret, hevalr, show l * (-1 * a) + y = -(l * a - y) by ring]
    have hat : p.retained.atReal (Side.left.sign * r) =
        (value (N42_1ChartRead.eval z.1 (realPt (-(l * r - y))))).re := by
      unfold Pocket.atReal
      rw [hsgn, hret, hevalr, show l * (-1 * r) + y = -(l * r - y) by ring]
    classical
    rw [← h]
    unfold TermArc.exposed
    show _ = if p.original r then w.val |p.retained.atReal (Side.left.sign * r)| else 0
    rw [hat]
    by_cases ho : p.original r
    · rw [if_pos ho, if_pos (hiff.1 ho)]
    · rw [if_neg ho, if_neg (fun h' => ho (hiff.2 h'))]
  · intro R ξ q hR hq
    have hQq : LeftChord q := by
      obtain ⟨hξR, q', hqp, hps, hpf, hpsimple, hpH, -, hpray, -⟩ := hq
      have hξ0 : ξ < 0 := by linarith
      have hξne : (0 : ℝ) ≠ ξ := hξ0.ne'
      set a := linePiece 0 ξ with hadef
      have has : a.Simple := N7_4.linePiece_simple hξne
      have haf : a.finish = q'.start := by rw [hadef, N7_4.linePiece_finish, hps]
      have htr_a : a.trace = realPt '' uIcc 0 ξ := by
        rw [hadef]; exact N42_1RawRecords.line_trace ξ
      have hcross : ∀ z ∈ a.trace ∩ q'.trace, z = a.finish := by
        rintro z ⟨hza, hzp⟩
        rw [htr_a] at hza
        obtain ⟨x, hx, rfl⟩ := hza
        rw [uIcc_of_ge hξ0.le] at hx
        rcases eq_or_lt_of_le hx.1 with h | h
        · rw [hadef, N7_4.linePiece_finish, h]
        · exact (Set.disjoint_left.1 hpray hzp ⟨x, h, rfl⟩).elim
      have htr : q.trace = a.trace ∪ q'.trace := by
        rw [hqp]; exact N42_1JoinGeometry.trace_join haf
      have hacl : a.trace ⊆ closure half := by
        rw [hadef]; exact N7_4.linePiece_trace_sub_closure_half 0 ξ
      refine
        { simple := by rw [hqp]; exact N42_1JoinGeometry.simple_join has hpsimple haf hcross
          start := by
            rw [hqp, N31_6.start_join haf, hadef, N7_4.linePiece_start]
            simp [realPt]
          finish := by rw [hqp, N31_6.finish_join haf, hpf]
          in_cl := by rw [htr]; exact union_subset hacl hpH
          disj := ?_ }
      rw [htr, disjoint_union_left]
      constructor
      · rw [htr_a, Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨u, hu, hxu⟩
        rw [uIcc_of_ge hξ0.le] at hx
        have hux : u = x := by
          have := congrArg value hxu
          exact Complex.ofReal_injective this
        have := mem_ray_right.1 hu
        linarith [hx.2]
      · refine hpray.mono_right ?_
        rintro _ ⟨u, hu, rfl⟩
        have := mem_ray_right.1 hu
        exact ⟨u, by simp only [mem_Ioi]; linarith, rfl⟩
    obtain ⟨m', b', hm', hb', hbe', hce', hchart'⟩ := pocket_chart T hQq hl0 hl1
    refine ⟨m', b', hm', hb', hbe', hce', fun x => ?_⟩
    have hG := (chord_pocket hQq).2.2.1
    have hGcl : MapsTo (incident q 1).chart (closure half) (closure half) := by
      have hsub : onSphere (incident q 1).dom ⊆ half := by
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨v0', -, e⟩ := (chord_pocket hQq).2.1
        rw [e] at hv
        exact N17_2Chart.mem_half.2 (connectedComponentIn_subset _ _ hv).1
      exact MapsTo.closure_of_continuousOn
        (fun a ha => hsub (hG.1.1.1.2.2.1.mapsTo ha)) hG.1.1.2
    have hmem : affSph m' b' (x : Sph) ∈ closure half := by
      rw [affSph_eq_aff]
      exact N17_2Chart.mapsTo_aff hm' b' x.2
    rw [hmapQ _ hQq.in_cl, heval _ (hGcl hmem)]
    exact hchart' x

end IGBlueprint.Lib.N8_2Arc
