import IGBlueprint.Lib.N15_8FinVisit
import IGBlueprint.Lib.N15_8FinGlue
import IGBlueprint.Lib.N15_5FinJoin
import IGBlueprint.Arms

/-!
# Node 15.8: the outgoing arm in the pocket of the first line

`x` is a path from `0`, the chart `out x` sends the half plane to the pocket of `x` over `1`, with
`0` to `1`. A landed path `r` in this chart ends on the arc of the pocket, and its image followed by `x`
is the physical second line (`First x r y`, where `y` is the second line read from its root).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- The translations by `1` and `-1`. -/
def up : SphereMap := translate ((1 : ℝ) : ℂ)
def down : SphereMap := translate (-((1 : ℝ) : ℂ))

theorem cont_up : Continuous up := N5_2.continuous_translate _
theorem cont_down : Continuous down := N5_2.continuous_translate _

theorem down_up (q : Sph) : down (up q) = q := congrFun (N15_4Fin.translate_back ((1 : ℝ) : ℂ)) q
theorem up_down (q : Sph) : up (down q) = q := by
  have := congrFun (N15_4Fin.translate_back (-((1 : ℝ) : ℂ))) q
  rwa [neg_neg] at this

theorem up_real (x : ℝ) : up (realPt x) = realPt (x + 1) := by
  show pt ((x : ℂ) + ((1 : ℝ) : ℂ)) = pt ((x + 1 : ℝ) : ℂ)
  rw [Complex.ofReal_add]
theorem down_real (x : ℝ) : down (realPt x) = realPt (x - 1) := by
  show pt ((x : ℂ) + -((1 : ℝ) : ℂ)) = pt ((x - 1 : ℝ) : ℂ)
  rw [Complex.ofReal_sub]; rfl
theorem up_pole : up pole = pole := rfl
theorem down_pole : down pole = pole := rfl
theorem up_zero : up (pt 0) = realPt 1 := by
  have := up_real 0
  rwa [zero_add] at this

theorem up_half {q : Sph} (h : q ∈ half) : up q ∈ half := N5_2L.translate_half (Complex.ofReal_im _) h
theorem up_closure {q : Sph} (h : q ∈ closure half) : up q ∈ closure half :=
  N5_2L.translate_closure (Complex.ofReal_im _) h
theorem down_closure {q : Sph} (h : q ∈ closure half) : down q ∈ closure half :=
  N5_2L.translate_closure (by simp) h

theorem inj_up : Function.Injective up := Function.LeftInverse.injective down_up
theorem inj_down : Function.Injective down := Function.LeftInverse.injective up_down

theorem map_comp {c : Curve} {f g : SphereMap} (hf : Continuous f) (hg : Continuous g) :
    (c.map f).map g = c.map (g ∘ f) :=
  N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hf.continuousOn (mapsTo_univ _ _)
    hg.continuousOn

theorem map_ident (c : Curve) {f : SphereMap} (h : ∀ q, f q = q) : c.map f = c := by
  have : f = id := funext h
  subst this
  exact N1_2.ofFun_run (N4_3Rep.hasRep c)

theorem map_up_down (c : Curve) : (c.map up).map down = c := by
  rw [map_comp cont_up cont_down]; exact map_ident _ down_up
theorem map_down_up (c : Curve) : (c.map down).map up = c := by
  rw [map_comp cont_down cont_up]; exact map_ident _ up_down

theorem trace_up {c : Curve} (hc : c.trace ⊆ closure half) : (c.map up).trace ⊆ closure half := by
  rw [N6_3Fin.map_trace_of cont_up]
  rintro _ ⟨q, hq, rfl⟩
  exact up_closure (hc hq)

theorem simple_up {c : Curve} (hc : c.Simple) (h : c.trace ⊆ closure half) : (c.map up).Simple :=
  N6_4Fin.simple_map_on hc h cont_up.continuousOn inj_up.injOn

theorem simple_down {c : Curve} (hc : c.Simple) (h : c.trace ⊆ closure half) : (c.map down).Simple :=
  N6_4Fin.simple_map_on hc h cont_down.continuousOn inj_down.injOn

/-- The chart of the pocket of `x` over `1`, read from the point `1`. -/
def out (x : Curve) : SphereMap := fillChart (wallChart .right x) ∘ up

/-- What the chart does. -/
structure Out (x : Curve) (p : Pocket) : Prop where
  good : Good x
  spec : N9_8.ispec x 1 p
  eq : out x = p.chart ∘ up
  side : p.side = .right

theorem exists_out {x : Curve} (hx : Good x) (h1 : realPt 1 ∉ x.trace) : Out x (incident x 1) := by
  have hp := good_ispec hx h1
  have hp' : N9_8.ispec x (Side.right).sign (incident x 1) := by rwa [sign_right]
  exact ⟨hx, hp, by unfold out; rw [wall_eq hp'], N15_5Fin.spec_side hp'⟩
where
  sign_right : Side.right.sign = 1 := by simp [Side.sign]

namespace Out

variable {x : Curve} {p : Pocket} (h : Out x p)
include h

theorem cont : ContinuousOn (out x) (closure half) := by
  rw [h.eq]
  exact h.spec.1.2.2.2.2.1.1.1.2.comp cont_up.continuousOn fun _ => up_closure

theorem inj : InjOn (out x) (closure half) := by
  rw [h.eq]
  exact fun a ha b hb e => inj_up (h.spec.1.2.2.2.2.1.2 (up_closure ha) (up_closure hb) e)

theorem sign : p.side.sign = 1 := by rw [h.side]; simp [Side.sign]

theorem zero : out x (pt 0) = realPt 1 := by
  rw [h.eq]
  show p.chart (up (pt 0)) = _
  rw [up_zero]
  have := h.spec.2.2.1
  rwa [h.sign] at this

theorem off {z : Sph} (hz : z ∈ half ∪ realPt '' Ioi (-1)) : out x z ∉ x.trace := by
  rw [h.eq]
  refine near_off h.spec.1 ?_
  rcases hz with hz | ⟨t, ht, rfl⟩
  · exact Or.inl (up_half hz)
  · refine Or.inr ⟨t + 1, ?_, (up_real t).symm⟩
    show 0 < p.side.sign * (t + 1)
    rw [h.sign, one_mul]
    linarith [show (-1 : ℝ) < t from ht]

theorem on {t : ℝ} (ht : t < -1) : ∃ s ∈ Ioo p.first p.last, out x (realPt t) = x.run s := by
  rw [h.eq]
  show ∃ s ∈ _, p.chart (up (realPt t)) = _
  rw [up_real]
  refine far_point h.good h.spec.1 ?_
  show 0 < p.side.opp.sign * (t + 1)
  rw [h.side]
  show 0 < (-1 : ℝ) * (t + 1)
  linarith

theorem maps {z : Sph} (hz : z ∈ closure half) : out x z ∈ closure half := by
  have h1 : MapsTo (out x) (closure half) (closure (out x '' half)) := by
    intro q hq
    exact h.cont.image_closure ⟨q, hq, rfl⟩
  refine closure_mono ?_ (h1 hz)
  rintro _ ⟨q, hq, rfl⟩
  rw [h.eq]
  exact (N6_6Region.dom_in h.spec.1 (h.spec.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo (up_half hq))).1

end Out

/-- **The outgoing arm `r` in the pocket of `x` is the first part of the second line `y`.** -/
def First (x r y : Curve) : Prop :=
  ∃ σ τ, Joined x (y.map up) σ τ ∧ r.map (out x) = (y.map up).part 0 τ

/-- A landed path. -/
structure Lands (r : Curve) : Prop where
  simple : r.Simple
  start : r.start = pt 0
  finish : r.finish ∈ realPt '' Iio (-1)
  before : r.run '' Ico 0 1 ⊆ half ∪ realPt '' Ici 0

theorem lands_of {r : Curve} (h : landed r) : Lands r := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem real_closure (x : ℝ) : realPt x ∈ closure half := N9_8.realPt_mem_closure_half x

namespace Lands

variable {r : Curve} (h : Lands r)
include h

theorem sub : r.trace ⊆ closure half := by
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.lt_or_eq with h1 | h1
  · rcases h.before ⟨t, ⟨ht.1, h1⟩, rfl⟩ with hh | ⟨x, -, he⟩
    · exact subset_closure hh
    · rw [← he]; exact real_closure x
  · obtain ⟨y, -, hy⟩ := h.finish
    rw [h1, show r.run 1 = realPt y from hy.symm]
    exact real_closure y

theorem cases {q : Sph} (hq : q ∈ r.trace) : q = r.finish ∨ q ∈ half ∪ realPt '' Ici 0 := by
  obtain ⟨t, ht, rfl⟩ := hq
  rcases ht.2.lt_or_eq with h1 | h1
  · exact Or.inr (h.before ⟨t, ⟨ht.1, h1⟩, rfl⟩)
  · exact Or.inl (by rw [h1]; rfl)

end Lands

theorem ici_ioi {q : Sph} (h : q ∈ half ∪ realPt '' Ici 0) : q ∈ half ∪ realPt '' Ioi (-1) :=
  h.imp id fun ⟨x, hx, e⟩ => ⟨x, lt_of_lt_of_le (by norm_num) (show (0 : ℝ) ≤ x from hx), e⟩

/-- The second line, read from its root, from the first line and the outgoing arm. -/
def second (q : Curve × Curve) : Curve :=
  (glue (N15_5Fin.join .right (q.1, q.2.map up), q.1)).map down

theorem measurable_second : Measurable second :=
  (N61_1.measurable_cmap cont_down).comp (measurable_glue.comp (((N15_5Fin.measurable_join .right).comp
    (measurable_fst.prodMk ((N61_1.measurable_cmap cont_up).comp measurable_snd))).prodMk
      measurable_fst))

theorem join_out {x r : Curve} (hr : r.trace ⊆ closure half) :
    N15_5Fin.join .right (x, r.map up) = r.map (out x) := by
  rw [N15_5Fin.join, ite_eq_left (show (r.map up).trace ⊆ closure half from trace_up hr)]
  exact N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hr
    cont_up.continuousOn (fun _ => up_closure) (fill_cont _)

theorem First.eq {x r y : Curve} (hf : First x r y) (hx : x.Simple) (hr : r.trace ⊆ closure half)
    (hy : Good y) : y = second (x, r) := by
  obtain ⟨σ, τ, h1, h2⟩ := hf
  have h3 := h1.eq_glue hx (simple_up hy.1 hy.2.2.2)
  show y = (glue (N15_5Fin.join .right (x, r.map up), x)).map down
  rw [join_out hr, h2, ← h3, map_up_down]

/-- **Every landed path gives a second line.** -/
theorem first_second {x r : Curve} {p : Pocket} (h : Out x p) (hr : Lands r) :
    First x r (second (x, r)) ∧ Good (second (x, r)) := by
  have hzs : (r.map (out x)).Simple := N6_4Fin.simple_map_on hr.simple hr.sub h.cont h.inj
  have hzt : (r.map (out x)).trace = out x '' r.trace :=
    N6_4Fin.trace_map_on isClosed_closure.isCompact hr.sub h.cont
  have hz1 : (r.map (out x)).finish = out x r.finish := N6_4Fin.finish_map_on hr.sub h.cont
  have hz0 : (r.map (out x)).start = realPt 1 := by
    rw [N6_4Fin.start_map_on hr.sub h.cont, hr.start, h.zero]
  obtain ⟨y, hy, hye⟩ := hr.finish
  obtain ⟨σ, hσ, hσe⟩ := h.on hy
  have hσI : σ ∈ Ioo (0 : ℝ) 1 := ⟨h.spec.1.1.trans_lt hσ.1, hσ.2.trans_le h.spec.1.2.2.1⟩
  obtain ⟨h1, τ, h2, h3⟩ := glue_joined h.good.1 hzs hσI (by rw [hz1, ← hye, hσe]) (by
    rw [hzt]
    rintro _ ⟨q, hq, rfl⟩ hqx
    rcases hr.cases hq with rfl | h4
    · exact hz1.symm
    · exact absurd hqx (h.off (ici_ioi h4)))
  have e : (second (x, r)).map up = glue (r.map (out x), x) := by
    show ((glue (N15_5Fin.join .right (x, r.map up), x)).map down).map up = _
    rw [map_down_up, join_out hr.sub]
  have hgt : (glue (r.map (out x), x)).trace ⊆ closure half := by
    rw [h2.symm.trace]
    rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · have h4 := N15_1.trace_part (glue (r.map (out x), x)) le_rfl h2.t.1.le h2.t.2.le
      rw [h3, hzt] at h4
      obtain ⟨q, hq, hqe⟩ : (glue (r.map (out x), x)).run u ∈ out x '' r.trace := h4 ▸ ⟨u, hu, rfl⟩
      rw [← hqe]
      exact h.maps (hr.sub hq)
    · exact h.good.2.2.2 ⟨u, ⟨hσI.1.le.trans hu.1, hu.2⟩, rfl⟩
  refine ⟨⟨σ, τ, by rw [e]; exact h2, by rw [e]; exact h3.symm⟩, ?_⟩
  have e2 : second (x, r) = (glue (r.map (out x), x)).map down := by rw [← e, map_up_down]
  rw [e2]
  refine ⟨simple_down h1 hgt, ?_, ?_, ?_⟩
  · rw [N6_3Fin.map_start_of cont_down]
    have h5 := congrArg Curve.start h3
    rw [N31_6.start_part, hz0] at h5
    rw [show (glue (r.map (out x), x)).start = realPt 1 from h5, down_real, sub_self]
    rfl
  · rw [N6_3Fin.map_finish_of cont_down, ← h2.finish, h.good.2.2.1]
    rfl
  · rw [N6_3Fin.map_trace_of cont_down]
    rintro _ ⟨q, hq, rfl⟩
    exact down_closure (hgt hq)

end IGBlueprint.Lib.N15_8Fin
