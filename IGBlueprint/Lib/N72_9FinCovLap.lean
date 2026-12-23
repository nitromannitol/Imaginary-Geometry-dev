import IGBlueprint.Lib.N72_9FinCovLft
import IGBlueprint.S72Collision
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N78_MemberStraight
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N60_4Fin

/-!
# Node 72.9, `CoverStep`: the lap

`Lap`: what is used of one collision record. `Lap.inner`: a point of the open lap is not over the circle, up to the ends: the record has almost no boundary point over the circle.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinCov
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.ConeCollision (collisionTime raw harmonicNullIn)

variable {p : ConeProfile} {x : DiskPair} {d : ConeCollision} {TT : WalkTests}

theorem raw_real (v : ℝ) : raw (realPt v) = cpt (fullTurn * v) := by
  unfold raw
  rw [ite_eq_right (show realPt v ≠ pole from OnePoint.coe_ne_infty _)]
  show pt (Complex.exp (fullTurn * Complex.I * (v : ℂ))) = pt (Complex.exp _)
  congr 2; push_cast; ring

theorem cpt_add (y : ℝ) (n : ℤ) : cpt (y + n * (2 * π)) = cpt y := congrArg pt (cis_eq_iff.2 ⟨n, rfl⟩)

theorem raw_shift (v : ℝ) (j : ℤ) : raw (realPt (v + j)) = raw (realPt v) := by
  rw [raw_real, raw_real, ← cpt_add (fullTurn * v) j]
  congr 1; unfold fullTurn; ring

theorem front_circle {z : Sph} (h : z ∈ frontier disc) : ∃ θ : ℝ, z = cpt θ := by
  have ho : IsOpen disc := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  rw [ho.frontier_eq, N78Ray.closure_disc] at h
  obtain ⟨⟨w, hw, rfl⟩, h2⟩ := h
  have h3 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h => h2 ⟨w, mem_ball_zero_iff.2 h, rfl⟩)
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h3
  exact ⟨θ, congrArg pt hθ.symm⟩

/-- **A boundary interval of the chart is not mapped to the circle.** -/
theorem null_off {f : SphereMap} (h : harmonicNullIn f (frontier disc)) {u v : ℝ} (hu : -1 ≤ u) (huv : u < v) (hv : v ≤ 0) :
    ∃ s ∈ Icc u v, f (raw (realPt s)) ∉ frontier disc := by
  by_contra! hno
  have hp : 0 < fullTurn := by unfold fullTurn; positivity
  have hsub : Ioo (fullTurn * (u + 1)) (fullTurn * (v + 1)) ⊆ {a : ℝ | a ∈ Ico (0 : ℝ) fullTurn ∧ f (cpt a) ∈ frontier disc} := fun a ha => by
    refine ⟨⟨(mul_nonneg hp.le (by linarith)).trans ha.1.le, ha.2.trans_le (by nlinarith)⟩, ?_⟩
    have h1 : u + 1 < a / fullTurn := by rw [lt_div_iff₀ hp]; linarith [ha.1]
    have h2 : a / fullTurn < v + 1 := by rw [div_lt_iff₀ hp]; linarith [ha.2]
    have h3 := hno (a / fullTurn - 1) ⟨by linarith, by linarith⟩
    have h4 := raw_shift (a / fullTurn - 1) 1
    push_cast at h4
    rw [sub_add_cancel] at h4
    rw [← h4, raw_real, mul_div_cancel₀ _ hp.ne'] at h3
    exact h3
  have h1 := measure_mono_null hsub h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  nlinarith

/-- What is used of the record. -/
structure Lap (d : ConeCollision) (p : ConeProfile) (x : DiskPair) : Prop where
  cut : d.cut = collisionTime p x
  time : ∃ t ∈ unitInterval, (p.lift x).run t = d.lap.start ∧ (p.lift x).part 0 t = (p.lift x).through {d.lap.start}
  arc : ((p.lift x).through {d.lap.start}).map coneProjection = x.1.arc d.cut
  chart : Extended d.chart disc (pt '' x.1.dom d.cut)
  proj : ∀ z ∈ closure half, coneProjection (d.embed z) = d.chart (raw z)
  cont : ContinuousOn d.embed (closure half)
  source : d.embed pole = pt 0
  upper : d.embed '' half ⊆ IGBlueprint.half
  lap : d.lap = (linePiece 0 (-1)).map d.embed
  ne : d.lap.start ≠ d.lap.finish
  right : d.old .right = d.lap.join d.remainder
  rem : d.remainder.start = d.lap.finish
  old : d.old.encloses ((p.lift x).through {d.lap.start})
  simple : (d.old .right).Simple
  null : harmonicNullIn d.chart (frontier disc)
  crit : coneProjection d.lap.finish ∈ frontier disc \ {pt 1}

theorem lap_of (hr : d.record p x) (ho : d.OldLap TT p x) (hc : p.c = crit p.K) : Lap d p x := by
  obtain ⟨⟨h1, -, ⟨t, ht, e1, e2, -⟩, h2, -, h3, -, -, -, -, h4, h5, h6, h7, h8, -, -, -, h9, h10, h11, h12, h13, -⟩, -⟩ := hr
  obtain ⟨-, k1, -, -, -, -, -, -, k2, -, -, -, k3⟩ := ho
  refine ⟨?_, ⟨t, ⟨(N15_3G1Cut.firstTime_mem _ _).1.trans ht.1.le, ht.2.le.trans (N15_3G1Cut.firstTime_mem _ _).2⟩, e1, e2⟩, h2, h3, fun z hz => (h8 hz).trans (by rw [h4]; rfl), h5.2, h6, h7, h9, h10, h11, h12, h13, k1, k2, k3 hc⟩
  show d.cut = (p.fusionTime x.1).toNNReal
  rw [← h1, ENNReal.toNNReal_coe]

namespace Lap
variable (h : Lap d p x)
include h

theorem ends : d.lap.start = d.embed (realPt 0) ∧ d.lap.finish = d.embed (realPt (-1)) ∧ d.lap.trace = d.embed '' (realPt '' Icc (-1) 0) := by
  have h1 : (linePiece 0 (-1)).trace ⊆ closure half := by
    rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨v, -, rfl⟩; exact N6_4Fin.realPt_mem v
  obtain ⟨a, b, c⟩ := N9_3Fin.map_facts' isClosed_closure.isCompact h1 h.cont
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun t => realPt (0 + t * (-1 - 0))) (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
  have e0 : (linePiece 0 (-1)).start = realPt 0 := by
    have := N4_3Rep.start_ofFun (f := fun t => realPt (0 + t * (-1 - 0))) (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
    refine this.trans ?_; norm_num
  have e1 : (linePiece 0 (-1)).finish = realPt (-1) := by
    have := N37_4Fin.finish_ofFun (F := fun t => realPt (0 + t * (-1 - 0))) (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
    refine this.trans ?_; norm_num
  rw [h.lap, a, b, c, e0, e1, N62_7Fin.Slit.line_trace, uIcc_of_ge (by norm_num)]
  exact ⟨rfl, rfl, rfl⟩

theorem proj_real (v : ℝ) : coneProjection (d.embed (realPt v)) = d.chart (raw (realPt v)) := h.proj _ (N6_4Fin.realPt_mem v)

theorem proj_ends : coneProjection d.lap.start = coneProjection d.lap.finish := by
  rw [h.ends.1, h.ends.2.1, h.proj_real, h.proj_real]
  have := raw_shift (-1) 1
  push_cast at this
  rw [neg_add_cancel] at this
  rw [this]

/-- The boundary of the chart lies over the closure of the free domain. -/
theorem near {v y : ℝ} (hv : coneProjection (d.embed (realPt v)) = cpt y) : cis y ∈ closure (x.1.dom d.cut) := by
  have h1 : raw (realPt v) ∈ closure disc := by
    rw [raw_real, N78Ray.closure_disc]
    exact ⟨_, mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le, rfl⟩
  have h2 : MapsTo d.chart disc (pt '' x.1.dom d.cut) := h.chart.1.2.2.1.mapsTo
  have h3 := h2.closure_of_continuousOn h.chart.2 h1
  rw [← h.proj_real, hv] at h3
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  exact h3

/-- **An inner point of the lap is not one of its ends.** -/
theorem inner {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 0) : d.embed (realPt v) ≠ d.lap.start ∧ d.embed (realPt v) ≠ d.lap.finish := by
  obtain ⟨e0, e1, -⟩ := h.ends
  -- the clock of the lap in the old right bank
  obtain ⟨φ, a1, a2, -, -, a5, -⟩ := N77_3Fin.Sup.map_clock (c := linePiece 0 (-1)) (F := d.embed) (h.cont.mono (by
    rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨v, -, rfl⟩; exact N6_4Fin.realPt_mem v))
  obtain ⟨ψ, b⟩ := N62_7Fin.exists_clocked (F := fun t => realPt (0 + t * (-1 - 0))) (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
  obtain ⟨κ, c⟩ := N62_7Fin.exists_clocked (N1_1J.continuous_joinF h.rem.symm).continuousOn
  set χ : ℝ → ℝ := fun u => κ (φ (ψ u) / 2) with hχ
  have mφ : ∀ u ∈ Icc (0 : ℝ) 1, φ (ψ u) ∈ Icc (0 : ℝ) 1 := fun u hu => a2 (b.maps hu)
  have mh : ∀ u ∈ Icc (0 : ℝ) 1, φ (ψ u) / 2 ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨by linarith [(mφ u hu).1], by linarith [(mφ u hu).2]⟩
  have mono : MonotoneOn χ (Icc 0 1) := fun u hu w hw huw =>
    c.mono (mh u hu) (mh w hw) (by have := a1 (b.maps hu) (b.maps hw) (b.mono hu hw huw); linarith)
  have maps : ∀ u ∈ Icc (0 : ℝ) 1, χ u ∈ unitInterval := fun u hu => c.maps (mh u hu)
  have run : ∀ u ∈ Icc (0 : ℝ) 1, (d.old .right).run (χ u) = d.embed (realPt (-u)) := fun u hu => by
    have k1 : (d.lap.join d.remainder).run (χ u) = N1_1J.joinF d.lap d.remainder (φ (ψ u) / 2) := c.run _ (mh u hu)
    rw [h.right, k1, N15_6P.joinF_lo (by linarith [(mφ u hu).2]), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), h.lap, a5 _ (b.maps hu)]
    have k2 : (linePiece 0 (-1)).run (ψ u) = realPt (0 + u * (-1 - 0)) := b.run u hu
    rw [k2]; congr 2; ring
  -- a constant piece of the lap over the circle does not exist
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → d.embed (realPt (-a)) = d.embed (realPt (-b)) → coneProjection (d.embed (realPt (-a))) ∉ frontier disc := by
    intro a b ha hab hb e hfr
    have ma : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
    have mb : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
    have k1 := h.simple (maps a ma) (maps b mb) (by rw [run a ma, run b mb, e])
    obtain ⟨s, hs, k2⟩ := null_off h.null (u := -b) (v := -a) (by linarith) (by linarith) (by linarith)
    have ms : -s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have k3 : χ (-s) = χ a := le_antisymm (k1 ▸ mono ms mb (by linarith [hs.1])) (mono ma ms (by linarith [hs.2]))
    have k4 := run (-s) ms
    rw [k3, run a ma, neg_neg] at k4
    rw [← h.proj_real, ← k4] at k2
    exact k2 hfr
  have f1 := h.crit.1
  constructor
  · intro e
    refine key 0 (-v) le_rfl (by linarith [hv.2]) (by linarith [hv.1]) (by rw [neg_zero, neg_neg, ← e0, e]) ?_
    rw [neg_zero, ← e0, h.proj_ends]; exact f1
  · intro e
    refine key (-v) 1 (by linarith [hv.2]) (by linarith [hv.1]) le_rfl (by rw [neg_neg, ← e1, e]) ?_
    rw [neg_neg, e]; exact f1

end Lap

end IGBlueprint.Lib.N72_9FinCov
