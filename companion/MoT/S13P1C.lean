import MoT.S13P1B
import MoT.S13XB
import MoT.S13OA

/-!
# 13.P1, part C: the pieces on one side of one chord

The domains of the pieces which end before a time `T < 1` lie in one ball (`dom_ball`); the outer images of different pieces are disjoint
(`outer_disjoint`), lie in the same ball (`outer_ball`), and cover the outer ray without the contacts (`outer_cover`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S12G
open scoped ENNReal

namespace MoT.S13P1

open IGBlueprint.Lib.N5_3Fin (Good shore contacts contact_order)
open IGBlueprint.Lib.N3_2 (heightOf)
open MoT.S15B2 (On on_runs on_time on_apart on_same)
open MoT.S12E1 (wall_in wall_out ray_height ray_mem_shore)

variable {W : Curve} {s : Side} {p p' : Piece} {k : ℝ} {ws : Side → ℝ}

theorem good_of_geom (hg : ChordGeom k ws W) : Good W := ⟨hg.simple, hg.chord⟩

/-! ## Times on the outer ray -/

theorem mem_a (hp : On W s p) (t : Side) : p.a t ∈ Icc (0 : ℝ) 1 := ⟨(on_runs hp t).1, (on_runs hp t).2.1.le.trans (on_runs hp t).2.2.1⟩

theorem mem_b (hp : On W s p) (t : Side) : p.b t ∈ Icc (0 : ℝ) 1 := ⟨(on_runs hp t).1.trans (on_runs hp t).2.1.le, (on_runs hp t).2.2.1⟩

theorem meet_a (hp : On W s p) : W.run (p.a s.opp) = (rayCurve s).run (p.a s) := by
  have h1 := (hp.2 s.opp).1.2.1
  have h2 := (hp.2 s).1.2.1
  rw [wall_in] at h1; rw [wall_out] at h2
  exact h1.symm.trans h2

theorem meet_b (hp : On W s p) : W.run (p.b s.opp) = (rayCurve s).run (p.b s) := by
  have h1 := (hp.2 s.opp).1.2.2
  have h2 := (hp.2 s).1.2.2
  rw [wall_in] at h1; rw [wall_out] at h2
  exact h1.symm.trans h2

theorem le_iff (hc : Good W) {t t' v v' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hv' : v' ∈ Icc (0 : ℝ) 1) (e : W.run t = (rayCurve s).run v) (e' : W.run t' = (rayCurve s).run v') : t ≤ t' ↔ v ≤ v' := by
  have h1 : t ∈ contacts s W := ⟨ht, by show _ ∈ shore s; rw [e]; exact ray_mem_shore s hv⟩
  have h2 : t' ∈ contacts s W := ⟨ht', by show _ ∈ shore s; rw [e']; exact ray_mem_shore s hv'⟩
  rw [← (contact_order hc).le_iff_le h1 h2, ← (ray_height s).le_iff_le hv hv']
  simp only [Function.comp_apply, e, e']

/-- The same domain has the same times on both walls. -/
theorem same_times (hc : Good W) (hp : On W s p) (hp' : On W s p') (hU : p.U = p'.U) : p.a s = p'.a s ∧ p.b s = p'.b s := by
  obtain ⟨e1, e2⟩ := on_same hc hp hp' hU
  exact ⟨S13C0.ray_simple s (mem_a hp _) (mem_a hp' _) (by rw [← meet_a hp, ← meet_a hp', e1]),
    S13C0.ray_simple s (mem_b hp _) (mem_b hp' _) (by rw [← meet_b hp, ← meet_b hp', e2])⟩

/-! ## The outer images -/

/-- The outer image of a piece depends on its two times only. -/
theorem outer_eq (hp : On W s p) : outerImage p.F s (Ioi 0) = {v | ∃ t ∈ Ioo (p.a s) (p.b s), (rayCurve s).run t = realPt v} := by
  have hr : ∀ x > 0, p.F (realPt (s.sign * x)) = (rayCurve s).run (p.u s x) := fun x hx => by
    have := (hp.2 s).2.2.2.2.2.2.2 x hx
    rwa [wall_out] at this
  ext v
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, on_time hp s hx, by rw [← hr x hx, e]⟩
  · rintro ⟨t, ht, e⟩
    rw [← (on_runs hp s).2.2.2.2.2] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact ⟨x, hx, (hr x hx).trans e⟩

theorem outer_same (hc : Good W) (hp : On W s p) (hp' : On W s p') (hU : p.U = p'.U) :
    outerImage p.F s (Ioi 0) = outerImage p'.F s (Ioi 0) := by
  rw [outer_eq hp, outer_eq hp', (same_times hc hp hp' hU).1, (same_times hc hp hp' hU).2]

theorem outer_disjoint (hc : Good W) (hp : On W s p) (hp' : On W s p') (hU : p.U ≠ p'.U) :
    Disjoint (outerImage p.F s (Ioi 0)) (outerImage p'.F s (Ioi 0)) := by
  rw [outer_eq hp, outer_eq hp', disjoint_left]
  rintro v ⟨t, ht, e⟩ ⟨t', ht', e'⟩
  have h1 : t = t' := S13C0.ray_simple s ⟨(mem_a hp s).1.trans ht.1.le, ht.2.le.trans (mem_b hp s).2⟩
    ⟨(mem_a hp' s).1.trans ht'.1.le, ht'.2.le.trans (mem_b hp' s).2⟩ (e.trans e'.symm)
  subst h1
  rcases on_apart hc hp hp' hU with h | h
  · have := (le_iff hc (mem_b hp _) (mem_a hp' _) (mem_b hp _) (mem_a hp' _) (meet_b hp) (meet_a hp')).1 h
    linarith [ht.2, ht'.1]
  · have := (le_iff hc (mem_b hp' _) (mem_a hp _) (mem_b hp' _) (mem_a hp _) (meet_b hp') (meet_a hp)).1 h
    linarith [ht.1, ht'.2]

theorem outer_measurable (hp : On W s p) : MeasurableSet (outerImage p.F s (Ioi 0)) := by
  obtain ⟨G, hG, mG, cG, e⟩ := S13O.outer_ray (c := fun _ => W) hp
  have h1 : outerImage p.F s (Ioi 0) = (fun x => s.sign * x) '' (G '' Ioi 0) := by
    ext v; constructor
    · rintro ⟨x, hx, e'⟩
      exact ⟨_, ⟨x, hx, rfl⟩, S13O.realPt_inj (by rw [← e x hx, e'])⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, e x hx⟩
  rw [h1, S13O.image_sign]
  exact measurable_const_mul _ ((isPreconnected_Ioi.image G cG).ordConnected.measurableSet)

theorem outer_ray_sub (hp : On W s p) : outerImage p.F s (Ioi 0) ⊆ s.ray := by
  obtain ⟨G, hG, -, -, e⟩ := S13O.outer_ray (c := fun _ => W) hp
  rintro v ⟨x, hx, e'⟩
  rw [← S13O.realPt_inj ((e x hx).symm.trans e')]
  show 0 < s.sign * (s.sign * G x)
  rw [S13O.sign_mul_self]; exact hG x hx

/-! ## The domains -/

/-- The finite points of the domain. -/
theorem image_dom (hp : On W s p) : localCoord p.F '' points hWin = pt ⁻¹' p.U := by
  have hU : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  exact (S13C0.chart_fin (hp.2 s).1 fun h => S13C1.pole_notMem_half (hU h)).2.2.image_eq

theorem dom_disjoint (hp : On W s p) (hp' : On W s p') (hU : p.U ≠ p'.U) : Disjoint p.U p'.U := by
  obtain ⟨z, hz, e⟩ := hp.1
  obtain ⟨z', hz', e'⟩ := hp'.1
  rw [e, e'] at hU ⊢
  refine disjoint_left.2 fun x hx hx' => hU ?_
  rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']

theorem dom_open (hp : On W s p) : IsOpen (pt ⁻¹' p.U) := by
  rw [← image_dom hp]
  exact S03A4.conf_opn (S13O.piece_fin (c := fun _ => W) hp).1 _ Subset.rfl isOpen_pts

/-- A bounded open set lies in every ball which contains its boundary. -/
theorem ball_of_frontier {D : Set ℂ} (hD : Bornology.IsBounded D) {R : ℝ} (h : frontier D ⊆ Metric.closedBall 0 R) :
    closure D ⊆ Metric.closedBall 0 R := fun z hz => by
  rw [mem_closedBall_zero_iff]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hD (f := id) differentiable_id.diffContOnCl (fun w hw => mem_closedBall_zero_iff.1 (h hw)) hz

theorem closure_pre (U : Set Sph) : pt ⁻¹' closure U = closure (pt ⁻¹' U) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe U

/-- **The pieces which end before `T < 1` lie in one ball.** -/
theorem dom_ball (hg : ChordGeom k ws W) {T : ℝ} (hT : T < 1) :
    ∃ R, ∀ p, On W s p → p.b s.opp ≤ T → closure (pt ⁻¹' p.U) ⊆ Metric.closedBall 0 R := by
  have hc := good_of_geom hg
  have h1 : IsClosed (W.run '' Icc 0 T) :=
    (isCompact_Icc.image (Lib.N17_2Window.continuous_run W)).isClosed
  have h2 : pole ∉ W.run '' Icc 0 T := by
    rintro ⟨t, ht, e⟩
    exact (ht.2.trans_lt hT).ne (hc.1 ⟨ht.1, ht.2.trans hT.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hc.2.2.1.symm))
  obtain ⟨R, hR⟩ := (bounded_preimage h1 h2).subset_closedBall 0
  refine ⟨R, fun p hp hb => ?_⟩
  obtain ⟨q, hq, hs, hU, e1, e2⟩ := S13C1.piece_pocket_times hc hp
  have hsh := hg.shape q hq
  rw [← hU]
  have hlast : q.last < 1 := e2 ▸ hb.trans_lt hT
  have hsub : W.run '' Icc q.first q.last ⊆ W.run '' Icc 0 T :=
    image_mono (Icc_subset_Icc (e1 ▸ (mem_a hp _).1) (e2 ▸ hb))
  have hbd : Bornology.IsBounded (pt ⁻¹' onSphere q.dom) := by
    refine (bounded_preimage isClosed_closure (S := closure (onSphere q.dom)) fun h => ?_).subset (preimage_mono subset_closure)
    rw [← hc.2.2.1] at h
    exact hlast.not_ge ((hsh.times 1 ⟨zero_le_one, le_rfl⟩).1 h).2
  refine ball_of_frontier hbd fun z hz => ?_
  have hz' : pt z ∈ frontier (onSphere q.dom) := by
    have ho : IsOpen (pt ⁻¹' onSphere q.dom) := by rw [hU]; exact dom_open hp
    rw [ho.frontier_eq, ← closure_pre] at hz
    exact ⟨hz.1, fun h => hz.2 (show pt z ∈ onSphere q.dom from interior_subset h)⟩
  rw [hsh.front] at hz'
  rcases hz' with h | h
  · exact hR (hsub h)
  · obtain ⟨x, hx, ex, h3 | ⟨-, y, hxy, ey, -, h4⟩⟩ := hsh.interval
    · exact absurd h3.1 hlast.ne
    rw [h4] at h
    obtain ⟨v, ⟨hv1, hv2⟩, ev⟩ := h
    have ev' : ((v : ℝ) : ℂ) = z := OnePoint.coe_injective ev
    have hy : (y : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (hsub ⟨q.last, ⟨hq.2.1.le, le_rfl⟩, ey⟩)
    rw [← ev']
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hy ⊢
    refine le_trans ?_ hy
    have ha : ∀ u : ℝ, |u| = |q.side.sign * u| := fun u => by rw [abs_mul, Lib.N14_1.abs_sign, one_mul]
    rw [ha v, ha y, abs_of_nonneg (hx.trans hv1), abs_of_nonneg (hx.trans hxy.le)]
    exact hv2

theorem outer_closure (hp : On W s p) {v : ℝ} (hv : v ∈ outerImage p.F s (Ioi 0)) : (v : ℂ) ∈ closure (pt ⁻¹' p.U) := by
  rw [← closure_pre]
  obtain ⟨x, -, e⟩ := hv
  show realPt v ∈ closure p.U
  rw [← e]
  have h1 := (hp.2 s).1.1
  exact closure_mono h1.1.2.2.1.mapsTo.image_subset (h1.2.image_closure ⟨_, Lib.N9_8.realPt_mem_closure_half _, rfl⟩)

/-! ## The outer images cover the ray -/

/-- **Every point of the outer ray which the chord does not visit is an outer point of a piece.** -/
theorem outer_cover (hg : ChordGeom k ws W) {v : ℝ} (hv : v ∈ s.ray) (hn : v ∉ W.realTrace) :
    ∃ p, On W s p ∧ v ∈ outerImage p.F s (Ioi 0) := by
  have hc := good_of_geom hg
  have h1 : realPt v ∈ s.physicalRay \ W.trace := ⟨⟨v, hv, rfl⟩, hn⟩
  rw [← hg.cover s] at h1
  simp only [mem_iUnion] at h1
  obtain ⟨q, ⟨hq, rfl⟩, hb⟩ := h1
  obtain ⟨p, hp, hU, ea, eb⟩ := S13C1.pocket_piece_times hc hq
  have hp : On W q.side p := hp
  refine ⟨p, hp, ?_⟩
  rw [outer_eq hp]
  have hpole : ∀ x : ℝ, realPt x ≠ pole := fun x => OnePoint.coe_ne_infty _
  obtain ⟨y, my, hy⟩ := S13X.ray_dist q.side
  obtain ⟨t, ht, et⟩ := S12E1.ray_time (s := q.side) (z := realPt v) (subset_closure ⟨v, hv, rfl⟩)
  have one : ∀ {t x : ℝ}, t ∈ Icc (0 : ℝ) 1 → (rayCurve q.side).run t = realPt x → t ∈ Ico (0 : ℝ) 1 ∧ y t = q.side.sign * x := by
    intro t x ht e
    have h1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 fun h => hpole x (by rw [← e, h]; exact S12E1.ray_one _)⟩
    refine ⟨h1, ?_⟩
    rw [← S13O.realPt_inj ((hy t h1).2.symm.trans e), S13O.sign_mul_self]
  obtain ⟨ht1, et1⟩ := one ht et
  obtain ⟨x, -, ex, h3⟩ := (hg.shape q hq).interval
  have ha := one (mem_a hp q.side) (by rw [← meet_a hp, ea, ex])
  refine ⟨t, ⟨(my.lt_iff_lt ha.1 ht1).1 ?_, ?_⟩, et⟩
  · rw [ha.2, et1]
    rcases h3 with ⟨-, h4, -⟩ | ⟨-, y', -, -, h4, -⟩ <;> rw [h4] at hb <;> obtain ⟨v', hv', e⟩ := hb <;> rw [← S13O.realPt_inj e]
    exacts [hv', hv'.1]
  · rcases h3 with ⟨h5, -⟩ | ⟨-, y', -, ey, h4, -⟩
    · have : p.b q.side = 1 := S13C0.ray_simple q.side (mem_b hp _) ⟨zero_le_one, le_rfl⟩
        (by rw [← meet_b hp, eb, h5, S12E1.ray_one]; exact hc.2.2.1)
      rw [this]; exact ht1.2
    · have hb' := one (mem_b hp q.side) (by rw [← meet_b hp, eb, ey])
      refine (my.lt_iff_lt ht1 hb'.1).1 ?_
      rw [hb'.2, et1]
      rw [h4] at hb; obtain ⟨v', hv', e⟩ := hb; rw [← S13O.realPt_inj e]; exact hv'.2

end MoT.S13P1
