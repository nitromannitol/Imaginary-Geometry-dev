import IGBlueprint.Lib.N15_8FinOut
import IGBlueprint.Lib.DefectA03Arc
import IGBlueprint.Lib.N2_9Base

/-!
# Node 15.8: the first line in the left pocket of the second one

`y` is the second line read from its root. The chart `inn y` sends the half plane to the pocket of `y`
over `-1`, with `0` to `-1` and `-1` to the end of the pocket. A path `v` which visits `(-∞,-1)` before
`{-1, ∞}` ends on the arc of the pocket; its image, followed by `y`, is the first line (`Second y v x`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- The coordinate of the pocket chart. -/
def turn : SphereMap := exchange ∘ up

theorem cont_turn : Continuous turn := N17_2Rev.continuous_exchange.comp cont_up
theorem inj_turn : Function.Injective turn := N7_1C.exchange_injective.comp inj_up
theorem turn_half {q : Sph} (h : q ∈ half) : turn q ∈ half := N17_2Raw.mapsTo_exchange_half (up_half h)
theorem turn_closure {q : Sph} (h : q ∈ closure half) : turn q ∈ closure half :=
  N3_2.mapsTo_exchange (up_closure h)
theorem turn_real {t : ℝ} (ht : t ≠ -1) : turn (realPt t) = realPt (-(t + 1)⁻¹) := by
  show exchange (up (realPt t)) = _
  rw [up_real, DefectA03.exchange_realPt fun h => ht (by linarith)]
theorem turn_mark : turn (realPt (-1)) = pole := by
  show exchange (up (realPt (-1))) = _
  rw [up_real, show (-1 : ℝ) + 1 = 0 by norm_num]
  exact N6_3.exchange_zero
theorem turn_zero : turn (pt 0) = realPt (-1) := by
  have := turn_real (t := 0) (by norm_num)
  rw [show -(((0 : ℝ) + 1)⁻¹) = -1 by norm_num] at this
  exact this
theorem turn_pole : turn pole = pt 0 := by
  show exchange (up pole) = _
  rw [up_pole]; exact N6_3.exchange_pole

/-- The chart of the pocket of `y` over `-1`, from the root of `x` to the root of `y`. -/
def inn (y : Curve) : SphereMap := fillChart (wallChart .left y) ∘ turn

/-- What the chart does. -/
structure Inn (y : Curve) (p : Pocket) : Prop where
  good : Good y
  spec : N9_8.ispec y (-1) p
  eq : inn y = p.chart ∘ turn
  side : p.side = .left

theorem exists_inn {y : Curve} (hy : Good y) (h1 : realPt (-1) ∉ y.trace) :
    Inn y (incident y (-1)) := by
  have hp := good_ispec hy h1
  have hp' : N9_8.ispec y (Side.left).sign (incident y (-1)) := by
    rwa [show Side.left.sign = -1 from rfl]
  exact ⟨hy, hp, by unfold inn; rw [wall_eq hp'], N15_5Fin.spec_side hp'⟩

namespace Inn

variable {y : Curve} {p : Pocket} (h : Inn y p)
include h

theorem cont : ContinuousOn (inn y) (closure half) := by
  rw [h.eq]
  exact h.spec.1.2.2.2.2.1.1.1.2.comp cont_turn.continuousOn fun _ => turn_closure

theorem inj : InjOn (inn y) (closure half) := by
  rw [h.eq]
  exact fun a ha b hb e => inj_turn (h.spec.1.2.2.2.2.1.2 (turn_closure ha) (turn_closure hb) e)

theorem sign : p.side.sign = -1 := by rw [h.side]; simp [Side.sign]

theorem zero : inn y (pt 0) = realPt (-1) := by
  rw [h.eq]
  show p.chart (turn (pt 0)) = _
  rw [turn_zero]
  have := h.spec.2.2.1
  rwa [h.sign] at this

theorem off {z : Sph} (hz : z ∈ half ∪ realPt '' Ioi (-1)) : inn y z ∉ y.trace := by
  rw [h.eq]
  refine near_off h.spec.1 ?_
  rcases hz with hz | ⟨t, ht, rfl⟩
  · exact Or.inl (turn_half hz)
  · have ht' : 0 < t + 1 := by linarith [show (-1 : ℝ) < t from ht]
    refine Or.inr ⟨-(t + 1)⁻¹, ?_, (turn_real (by linarith)).symm⟩
    show 0 < p.side.sign * _
    rw [h.sign]
    have := inv_pos.2 ht'
    linarith

theorem on {t : ℝ} (ht : t < -1) : ∃ s ∈ Ioo p.first p.last, inn y (realPt t) = y.run s := by
  rw [h.eq]
  show ∃ s ∈ _, p.chart (turn (realPt t)) = _
  rw [turn_real ht.ne]
  refine far_point h.good h.spec.1 ?_
  show 0 < p.side.opp.sign * _
  rw [h.side]
  show 0 < (1 : ℝ) * (-(t + 1)⁻¹)
  have := inv_lt_zero.2 (show t + 1 < 0 by linarith)
  linarith

theorem maps {z : Sph} (hz : z ∈ closure half) : inn y z ∈ closure half := by
  have h1 : MapsTo (inn y) (closure half) (closure (inn y '' half)) := by
    intro q hq
    exact h.cont.image_closure ⟨q, hq, rfl⟩
  refine closure_mono ?_ (h1 hz)
  rintro _ ⟨q, hq, rfl⟩
  rw [h.eq]
  exact (N6_6Region.dom_in h.spec.1 (h.spec.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo (turn_half hq))).1

/-- The chart in the physical coordinate. -/
theorem pcont : ContinuousOn (up ∘ inn y) (closure half) := cont_up.comp_continuousOn h.cont
theorem pinj : InjOn (up ∘ inn y) (closure half) := inj_up.comp_injOn h.inj
theorem pzero : (up ∘ inn y) (pt 0) = pt 0 := by
  show up (inn y (pt 0)) = _
  rw [h.zero, up_real, show (-1 : ℝ) + 1 = 0 by norm_num]
  rfl
theorem pmaps {z : Sph} (hz : z ∈ closure half) : (up ∘ inn y) z ∈ closure half :=
  up_closure (h.maps hz)

end Inn

/-- The path visits `(-∞,-1)` before `{-1,∞}`. -/
structure Cut (v : Curve) (υ : ℝ) : Prop where
  mem : υ ∈ Ioo (0 : ℝ) 1
  hit : v.run υ ∈ realPt '' Iio (-1)
  before : v.run '' Ico 0 υ ⊆ half ∪ realPt '' Ioi (-1)

/-- **The first line is the image of `v` to its visit, followed by the second line.** -/
def Second (y v x : Curve) : Prop :=
  ∃ υ σ τ, Cut v υ ∧ Joined x (y.map up) σ τ ∧ (v.part 0 υ).map (up ∘ inn y) = x.part 0 σ

/-- The closed far side. -/
def wall : Set Sph := N5_2Fin.flk .left 1

theorem mem_wall {q : Sph} : q ∈ wall ↔ q = pole ∨ q ∈ realPt '' Iic (-1) := by
  have e : {x : ℝ | (1 : ℝ) ≤ Side.left.sign * x} = Iic (-1) := by
    ext x
    show (1 : ℝ) ≤ -1 * x ↔ x ≤ -1
    constructor <;> intro h <;> linarith
  show q ∈ insert pole (realPt '' {x : ℝ | (1 : ℝ) ≤ Side.left.sign * x}) ↔ _
  rw [e]
  rfl

theorem closed_wall : IsClosed wall := N5_2Fin.isClosed_flk _ _

theorem off_wall {q : Sph} (h : q ∈ half ∪ realPt '' Ioi (-1)) : q ∉ wall := by
  rw [mem_wall]
  rintro (rfl | ⟨x, hx, rfl⟩)
  · rcases h with h | ⟨x, -, h⟩
    · exact N17_2Comp.pole_not_mem_half h
    · exact OnePoint.coe_ne_infty _ h
  · rcases h with ⟨z, hz, h⟩ | ⟨x', hx', h⟩
    · have h1 : z = (x : ℂ) := OnePoint.coe_injective h
      have h2 : 0 < z.im := hz
      rw [h1, Complex.ofReal_im] at h2
      exact lt_irrefl _ h2
    · have := N9_8.realPt_injective h
      have h1 : (-1 : ℝ) < x' := hx'
      have h2 : x ≤ -1 := hx
      linarith

theorem Cut.time {v : Curve} {υ : ℝ} (h : Cut v υ) : v.firstTime wall = υ := by
  have hw : v.run υ ∈ wall := by
    obtain ⟨x, hx, he⟩ := h.hit
    exact mem_wall.2 (Or.inr ⟨x, le_of_lt (show x < -1 from hx), he⟩)
  have hI : υ ∈ I := ⟨h.mem.1.le, h.mem.2.le⟩
  refine le_antisymm (N4_1.firstTime_le hI hw) (le_csInf ⟨1, mem_insert _ _⟩ fun t ht => ?_)
  rcases ht with rfl | ⟨ht, hw'⟩
  · exact hI.2
  · by_contra hlt
    exact off_wall (h.before ⟨t, ⟨ht.1, not_le.1 hlt⟩, rfl⟩) hw'

theorem Cut.through {v : Curve} {υ : ℝ} (h : Cut v υ) : v.through wall = v.part 0 υ := by
  show v.part 0 (v.firstTime wall) = _
  rw [h.time]

/-- The first line from the second one and the path in its pocket. -/
def back (q : Curve × Curve) : Curve :=
  glue ((N15_5Fin.join .left (q.1, (q.2.through wall).map turn)).map up, q.1.map up)

theorem measurable_back : Measurable back :=
  measurable_glue.comp (((N61_1.measurable_cmap cont_up).comp ((N15_5Fin.measurable_join .left).comp
    (measurable_fst.prodMk ((N61_1.measurable_cmap cont_turn).comp
      ((N2_9.measurable_through closed_wall).comp measurable_snd))))).prodMk
        ((N61_1.measurable_cmap cont_up).comp measurable_fst))

theorem part_sub {c : Curve} (hc : c.trace ⊆ closure half) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : (c.part a b).trace ⊆ closure half := (N6_4Fin.trace_part_sub ha hab hb).trans hc

theorem join_inn {y e : Curve} {p : Pocket} (h : Inn y p) (he : e.trace ⊆ closure half) :
    (N15_5Fin.join .left (y, e.map turn)).map up = e.map (up ∘ inn y) := by
  have ht : (e.map turn).trace ⊆ closure half := by
    rw [N6_3Fin.map_trace_of cont_turn]
    rintro _ ⟨q, hq, rfl⟩
    exact turn_closure (he hq)
  rw [N15_5Fin.join, ite_eq_left (show (e.map turn).trace ⊆ closure half from ht)]
  have h1 : (e.map turn).map (fillChart (wallChart .left y)) = e.map (inn y) :=
    N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact he
      cont_turn.continuousOn (fun _ => turn_closure) (fill_cont _)
  rw [show (e.map turn).map (fillChart (wallChart .left (y, e.map turn).1)) = e.map (inn y) from h1]
  exact N17_2Chart.map_map isClosed_closure.isCompact isCompact_univ he h.cont (mapsTo_univ _ _)
    cont_up.continuousOn

theorem Second.eq {y v x : Curve} {p : Pocket} (hf : Second y v x) (h : Inn y p)
    (hv : v.trace ⊆ closure half) (hx : Good x) : x = back (y, v) := by
  obtain ⟨υ, σ, τ, h1, h2, h3⟩ := hf
  have h4 := h2.symm.eq_glue (simple_up h.good.1 h.good.2.2.2) hx.1
  show x = glue ((N15_5Fin.join .left (y, (v.through wall).map turn)).map up, y.map up)
  rw [h1.through, join_inn h (part_sub hv le_rfl h1.mem.1.le h1.mem.2.le), h3]
  exact h4

theorem Cut.cases {v : Curve} {υ : ℝ} (h : Cut v υ) {q : Sph} (hq : q ∈ v.run '' Icc 0 υ) :
    q = v.run υ ∨ q ∈ half ∪ realPt '' Ioi (-1) := by
  obtain ⟨t, ht, rfl⟩ := hq
  rcases ht.2.lt_or_eq with h1 | h1
  · exact Or.inr (h.before ⟨t, ⟨ht.1, h1⟩, rfl⟩)
  · exact Or.inl (by rw [h1])

/-- **Every path with a visit gives a first line.** -/
theorem second_back {y v : Curve} {p : Pocket} {υ : ℝ} (h : Inn y p) (hv : Good v) (hc : Cut v υ) :
    Second y v (back (y, v)) ∧ Good (back (y, v)) := by
  have hυ := hc.mem
  have hes := part_sub hv.2.2.2 le_rfl hυ.1.le hυ.2.le
  have hvs : (v.part 0 υ).Simple := N4_5B.simple_part hv.1 le_rfl hυ.1 hυ.2.le
  have hvt : (v.part 0 υ).trace = v.run '' Icc 0 υ := N15_1.trace_part v le_rfl hυ.1.le hυ.2.le
  set z := (v.part 0 υ).map (up ∘ inn y) with hz
  have hzs : z.Simple := N6_4Fin.simple_map_on hvs hes h.pcont h.pinj
  have hzt : z.trace = (up ∘ inn y) '' (v.part 0 υ).trace :=
    N6_4Fin.trace_map_on isClosed_closure.isCompact hes h.pcont
  have hz1 : z.finish = up (inn y (v.run υ)) := by
    rw [hz, N6_4Fin.finish_map_on hes h.pcont, N31_6.finish_part]; rfl
  have hz0 : z.start = pt 0 := by
    rw [hz, N6_4Fin.start_map_on hes h.pcont, N31_6.start_part, show v.run 0 = pt 0 from hv.2.1, h.pzero]
  have hYs := simple_up h.good.1 h.good.2.2.2
  have hYt : (y.map up).trace = up '' y.trace := N6_3Fin.map_trace_of cont_up _
  obtain ⟨t, ht, hte⟩ := hc.hit
  obtain ⟨s, hs, hse⟩ := h.on ht
  rw [hte] at hse
  have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨h.spec.1.1.trans_lt hs.1, hs.2.trans_le h.spec.1.2.2.1⟩
  -- the time of the meeting on the physical second line
  obtain ⟨τ, hτ, hτe⟩ : z.finish ∈ (y.map up).run '' I := by
    show z.finish ∈ (y.map up).trace
    rw [hYt, hz1, hse]
    exact ⟨_, ⟨s, ⟨hsI.1.le, hsI.2.le⟩, rfl⟩, rfl⟩
  have hY0 : (y.map up).run 0 = up (y.run 0) := N6_3Fin.map_start_of cont_up _
  have hY1 : (y.map up).run 1 = up (y.run 1) := N6_3Fin.map_finish_of cont_up _
  have hτe' : (y.map up).run τ = up (y.run s) := hτe.trans (by rw [hz1, hse])
  have hτI : τ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hτ.1 fun h0 => ?_, lt_of_le_of_ne hτ.2 fun h0 => ?_⟩
    · rw [← h0, hY0] at hτe'
      exact hsI.1.ne (h.good.1 ⟨le_rfl, zero_le_one⟩ ⟨hsI.1.le, hsI.2.le⟩ (inj_up hτe'))
    · rw [h0, hY1] at hτe'
      exact hsI.2.ne' (h.good.1 ⟨zero_le_one, le_rfl⟩ ⟨hsI.1.le, hsI.2.le⟩ (inj_up hτe'))
  obtain ⟨h1, σ, h2, h3⟩ := glue_joined hYs hzs hτI hτe (by
    rw [hzt, hvt, hYt]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    rcases hc.cases hq with rfl | h4
    · exact hz1.symm
    · exact absurd (inj_up he ▸ hq') (h.off h4))
  have e : back (y, v) = glue (z, y.map up) := by
    show glue ((N15_5Fin.join .left (y, (v.through wall).map turn)).map up, y.map up) = _
    rw [hc.through, join_inn h hes]
  rw [e]
  refine ⟨⟨υ, σ, τ, hc, h2.symm, h3.symm⟩, h1, ?_, ?_, ?_⟩
  · have h5 := congrArg Curve.start h3
    rwa [N31_6.start_part, hz0] at h5
  · rw [← h2.finish]
    show (y.map up).run 1 = _
    rw [hY1, show y.run 1 = pole from h.good.2.2.1]; rfl
  · rw [h2.symm.trace]
    rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · have h4 := N15_1.trace_part (glue (z, y.map up)) le_rfl h2.t.1.le h2.t.2.le
      rw [h3, hzt] at h4
      obtain ⟨q, hq, hqe⟩ : (glue (z, y.map up)).run u ∈ (up ∘ inn y) '' (v.part 0 υ).trace :=
        h4 ▸ ⟨u, hu, rfl⟩
      rw [← hqe]
      exact h.pmaps (hes hq)
    · exact trace_up h.good.2.2.2 ⟨u, ⟨hτI.1.le.trans hu.1, hu.2⟩, rfl⟩

end IGBlueprint.Lib.N15_8Fin
