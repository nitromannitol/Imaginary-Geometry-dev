import IGBlueprint.Lib.N11_4TfaHul
import IGBlueprint.Lib.N11_4RflSet
import IGBlueprint.Lib.N11_4AcoJor
import IGBlueprint.Lib.N10_9FinRev

/-! # Node 11.4, the third gate: the fixed sets are apart

`midM J`: the middle arcs in the coordinates of the shields. `mid_core`, `mid_arcQ`: they miss what lies behind the cuts and the central arcs of the flanks.
`arcQ_disj`: the central arcs of the two flanks do not meet. From `Central` (`mixed`, `shields`, `edgeCompact`). -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-! ### Logarithms on the closed half plane -/

theorem cl_log {p : Sph} (hp : p ∈ closure half) (h0 : p ≠ pt 0) (h1 : p ≠ pole) : ∃ z : ℂ, z.im ∈ Icc 0 π ∧ p = logPoint z := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe w =>
    have hw : 0 ≤ w.im := N11_4.im_nonneg_of_mem_closure_half hp
    have w0 : w ≠ 0 := fun h => h0 (congrArg pt h)
    refine ⟨Complex.log w, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 hw
    · rw [Complex.log_im]; exact Complex.arg_le_pi w
    · show pt w = pt (Complex.exp (Complex.log w)); rw [Complex.exp_log w0]

theorem rad_log (J : Junction) (z : ℂ) : |Real.log (rad J (logPoint z))| = |z.re| := by
  have h : ∀ w : ℂ, ‖value (logPoint w)‖ = Real.exp w.re := fun w => Complex.norm_exp w
  unfold rad
  cases J.e
  · show |Real.log ‖value (logPoint z)‖| = _
    rw [h, Real.log_exp]
  · show |Real.log ‖value (exchange (logPoint z))‖| = _
    rw [N10_9Fin.exch_log, h, Real.log_exp]
    simp

theorem two_ends (J : Junction) {p : Sph} (h0 : p ≠ endPt J) (h1 : p ≠ farPt J) : p ≠ pt 0 ∧ p ≠ pole := by
  unfold endPt at h0
  unfold farPt at h1
  cases h : J.e <;> rw [h] at h0 h1
  · exact ⟨h0, h1⟩
  · have e0 : End.top.turn (pt 0) = pole := N17_2Ends.exchange_pt_zero
    have e1 : End.top.turn pole = pt 0 := by rw [← e0, turn_turn]
    rw [e0] at h0; rw [e1] at h1
    exact ⟨h1, h0⟩

variable {J : Junction}

/-- A point of the closed half plane between the levels `-5L` and `20L` in the logarithmic strip. -/
theorem band_pt (hL : 0 < J.L) {p : Sph} (hp : p ∈ closure half) (h20 : p ∈ cap J 20) (h5 : p ∉ closure (J.e.near (5 * J.L))) :
    ∃ z : ℂ, z.im ∈ Icc 0 π ∧ |z.re| ≤ 20 * J.L ∧ p = logPoint z := by
  have h5' : p ∉ J.e.near (5 * J.L) := fun h => h5 (subset_closure h)
  have e0 : p ≠ endPt J := fun h => h5' (h ▸ N11_4Rfl.end_near _ _)
  obtain ⟨z, hz, rfl⟩ := cl_log hp (two_ends J e0 h20.1).1 (two_ends J e0 h20.1).2
  refine ⟨z, hz, ?_, rfl⟩
  have h1 : Real.exp (-(5 * J.L)) ≤ rad J (logPoint z) := not_lt.1 fun k => h5' ((mem_near J).2 ⟨h20.1, k⟩)
  have h2 := h20.2
  have h0 : 0 < rad J (logPoint z) := (Real.exp_pos _).trans_le h1
  rw [← rad_log J, abs_le]
  constructor
  · have := (Real.le_log_iff_exp_le h0).2 h1
    linarith
  · exact (Real.log_le_iff_le_exp h0).2 h2

theorem apart_pt (hL : 0 < J.L) {p : Sph} (hp : p ∈ closure half) (h20 : p ∈ cap J 20) (h5 : p ∉ closure (J.e.near (5 * J.L))) {x y : Curve} {σ : ℝ}
    (hσ : 0 < σ) (h : separation (inBand (20 * J.L) x) (inBand (20 * J.L) y) σ) (hx : p ∈ x.trace) (hy : p ∈ y.trace) : False := by
  obtain ⟨z, hz, hr, rfl⟩ := band_pt hL hp h20 h5
  have := h z ⟨⟨hz, hx⟩, hr⟩ z ⟨⟨hz, hy⟩, hr⟩
  rw [sub_self, norm_zero] at this
  exact absurd this (not_le.2 hσ)

/-! ### The middle arcs -/

variable (J)

/-- The middle arcs in the coordinates of the shields. -/
def midM : Set Sph := {p | N11_4Rdg.shiftH J p ∈ {q | ∃ x ∈ J.midK J.i, q ∈ x.trace}}

variable {J}

theorem mem_moved {x : Curve} {p : Sph} (h : N11_4Rdg.shiftH J p ∈ x.trace) :
    p ∈ (movedTo J.e ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L) x).trace := by
  unfold movedTo
  rw [N7_1C.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))]
  exact ⟨_, h, N11_4Rfl.back_shift J p⟩

theorem midM_closed (hJ : J.OK) : IsClosed (midM J) :=
  (N11_4Rfl.isClosed_traces (hJ.central.midCompact J.i).1).preimage (N11_4Rdg.shiftH J).continuous

theorem midM_half (hJ : J.OK) : midM J ⊆ half := fun p ⟨x, hx, hp⟩ => (N11_4Rfl.shift_half J p).1 (((hJ.central.midCompact J.i).2 x hx).2.1 hp)

theorem midM_low (hJ : J.OK) {p : Sph} (hp : p ∈ midM J) {r : ℝ} (hr : 5 * J.L < r) : p ∉ closure (J.e.near r) := fun k => by
  obtain ⟨x, hx, hp⟩ := hp
  obtain ⟨l0, l1⟩ := N11_4Rfl.lag_mem hJ
  have h1 := (N11_4Rfl.shift_near J p (5 * J.L)).2 (N11_4Rfl.closure_near_sub (by linarith) k)
  exact disjoint_left.1 ((hJ.central.midCompact J.i).2 x hx).2.2.2.2.1.1 hp (subset_closure h1)

theorem max_le_one (hJ : J.OK) : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1

theorem patch_zero (e : End) (T : Tube) (k : ℕ) : patchAt e 0 T k = T.patch k := by
  unfold patchAt
  rw [image_congr fun q _ => N11_4Rfl.dil_zero e q, image_id']

/-- The ways run in the closed patches before the last one, or deep. -/
theorem ways_sub (hJ : J.OK) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) : closure (⋃ r ∈ {r | Way (J.A.edge J.h t) J.e r}, r.trace) ⊆
    (⋃ k ∈ {k : ℕ | k + 1 < (J.A.edge J.h t).broad.n}, closure ((J.A.edge J.h t).broad.patch k)) ∪ closure (J.e.near (11 * J.L)) := by
  have hT := hJ.models.edgeThrough J.h t h
  refine closure_minimal (iUnion₂_subset fun r hr p hp => ?_) (IsClosed.union ?_ isClosed_closure)
  · obtain ⟨i, hi, h2⟩ := N11_4Rfl.follows_mem hr.2.2.2.1 hp
    by_cases h3 : i + 1 < (J.A.edge J.h t).broad.n
    · exact Or.inl (mem_biUnion h3 (subset_closure h2))
    · have h4 : i = (J.A.edge J.h t).broad.n - 1 := by omega
      have h5 := hT.ends.2.2.1 ⟨h4 ▸ h2, hr.1 hp⟩
      rw [show ((12 : ℝ) - 1) * J.L = 11 * J.L by ring] at h5
      exact Or.inr (subset_closure h5)
  · exact ((finite_Iio (J.A.edge J.h t).broad.n).subset fun k (hk : k + 1 < _) => (Nat.lt_succ_self k).trans hk).isClosed_biUnion
      fun _ _ => isClosed_closure

theorem half_no_ray {t : Side} {p : Sph} (h : p ∈ half) : p ∉ closure t.physicalRay := fun k => by
  have h1 := closure_minimal (N11_4.ray_in_bdry t) (isClosed_closure.sdiff N11_4Aco.isOpen_half') k
  exact h1.2 h

/-- **The middle arcs miss what lies behind the cuts.** -/
theorem mid_core (hJ : J.OK) (hK : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → (J.edgeK J.h t).Nonempty) : Disjoint (midM J) (core0 J) := by
  have hL := hJ.pos
  rw [disjoint_left]
  rintro p hp (h | h)
  · exact midM_low hJ hp (by nlinarith [max_le_one hJ]) h.1
  · obtain ⟨t, h⟩ := mem_iUnion.1 h
    unfold hid at h
    split_ifs at h with hw
    · exact half_no_ray (midM_half hJ hp) h.1
    · obtain ⟨y, hy⟩ := hK t hw
      obtain ⟨x, hx, hpx⟩ := id hp
      have mx := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t hw x hx y hy
      rcases h with ⟨z, hz, rfl⟩ | h
      · refine disjoint_left.1 mx.2.2.2.2.1 (mem_moved hpx) ⟨_, ⟨z, hz.1, rfl⟩, N11_4Rfl.dil_zero _ _⟩
      · rcases ways_sub hJ hw h with h | h
        · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
          have := mx.2.1 k (Nat.zero_le _) hk
          rw [patch_zero] at this
          exact disjoint_left.1 this h (mem_moved hpx)
        · exact midM_low hJ hp (by linarith) h

/-- **The middle arcs miss the central arcs of the flanks.** -/
theorem mid_arcQ (hJ : J.OK) (t : Side) : Disjoint (midM J) (arcQ J t) := by
  have hL := hJ.pos
  rw [disjoint_left]
  rintro p hp h
  unfold arcQ at h
  split_ifs at h with hw
  · exact half_no_ray (midM_half hJ hp) h.1
  · obtain ⟨h1, ⟨y, hy, h2⟩, h20⟩ := h
    obtain ⟨x, hx, hpx⟩ := id hp
    exact apart_pt hL h1 h20 (((disjoint_left.1 ((hJ.central.edgeCompact J.h t hw).2 y hy).2.2.2.1.1) h2)) hJ.central.pos
      (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t hw x hx y hy).1 (mem_moved hpx) h2

/-! ### The central arcs of the flanks -/

theorem arcQ_closed (hJ : J.OK) (t : Side) : IsClosed (arcQ J t) := by
  unfold arcQ
  split_ifs with hw
  · exact isClosed_closure.inter ((cap_closed J 20).sdiff (lev_open J 0))
  · exact isClosed_closure.inter ((N11_4Rfl.isClosed_traces (hJ.central.edgeCompact J.h t hw).1).inter (cap_closed J 20))

theorem arcQ_sub (J : Junction) (t : Side) : arcQ J t ⊆ closure half ∩ cap J 20 := by
  unfold arcQ
  split_ifs with hw
  · exact fun p hp => ⟨N5_2Fin.ray_closure_half t hp.1, hp.2.1⟩
  · exact fun p hp => ⟨hp.1, hp.2.2⟩

theorem ray_opp {t t' : Side} (h : t ≠ t') : t' = t.opp := by cases t <;> cases t' <;> first | rfl | exact absurd rfl h

/-- A point of a wall part lies on the open ray. -/
theorem wall_ray {t : Side} {p : Sph} (h : p ∈ closure t.physicalRay ∩ (cap J 20 \ lev J 0)) : p ∈ t.physicalRay := by
  have h0 : p ≠ endPt J := fun e => h.2.2 (e ▸ N11_4Rfl.end_near _ _)
  exact N11_4Aco.ray_re h.1 (two_ends J h0 h.2.1.1).1 (two_ends J h0 h.2.1.1).2

theorem rays_apart {t t' : Side} (h : t ≠ t') {p : Sph} (hp : p ∈ t.physicalRay) (hq : p ∈ t'.physicalRay) : False := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, e⟩ := hq
  have : y = x := Complex.ofReal_injective (OnePoint.coe_injective e)
  subst this
  have h1 : 0 < t.sign * y := hx
  have h2 : 0 < t'.sign * y := hy
  cases t <;> cases t' <;> simp [Side.sign] at h1 h2 h <;> linarith

/-- **The central arcs of the two flanks do not meet.** -/
theorem arcQ_disj (hJ : J.OK) {t t' : Side} (ht : t ≠ t') : Disjoint (arcQ J t) (arcQ J t') := by
  have hL := hJ.pos
  have key : ∀ {t t' : Side}, t ≠ t' → J.e.wallValue (J.p.wall t) ≠ 0 → ∀ y ∈ J.edgeK J.h t, ∀ p ∈ y.trace, p ∉ t'.physicalRay := by
    intro t t' ht hw y hy p hp k
    have h1 := ((hJ.central.edgeCompact J.h t hw).2 y hy).2.1
    unfold WallShape at h1
    rw [ite_eq_right] at h1
    · exact disjoint_left.1 h1.1 hp (ray_opp ht ▸ k)
    · unfold End.displacement
      unfold End.wallValue at hw
      split_ifs at hw ⊢ with he
      · exact hw
      · exact neg_ne_zero.2 hw
  rw [disjoint_left]
  intro p hp hq
  unfold arcQ at hp hq
  split_ifs at hp hq with h1 h2 h2
  · exact rays_apart ht (wall_ray hp) (wall_ray hq)
  · obtain ⟨-, ⟨y, hy, hq⟩, -⟩ := hq
    exact key ht.symm h2 y hy p hq (wall_ray hp)
  · obtain ⟨-, ⟨y, hy, hp⟩, -⟩ := hp
    exact key ht h1 y hy p hp (wall_ray hq)
  · obtain ⟨a1, ⟨y, hy, a2⟩, a3⟩ := hp
    obtain ⟨-, ⟨y', hy', b2⟩, -⟩ := hq
    exact apart_pt hL a1 a3 (((disjoint_left.1 ((hJ.central.edgeCompact J.h t h1).2 y hy).2.2.2.1.1) a2)) hJ.central.pos
      (hJ.central.shields J.i J.h J.j J.a J.b hJ.fits t t' ht h1 h2 y hy y' hy').1 a2 b2

end IGBlueprint.Lib.N11_4Tfa
