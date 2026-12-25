import IGBlueprint.Lib.N14_2Slit
import MoT.S13C1
import MoT.S12E1B

/-!
# 13.V, part A: the times of one chord which are not on a given ray

`Off s c`: the times at which the chord `c` is not on the closed ray `s`. It is the union of the open time intervals of the pieces on the side `s`,
it is dense, and every time in `(0, 1)` is off the left ray or off the right ray: "a point of the chord can be at a contact with at most one exterior ray".
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good shore contacts contact_order gap_left interval_exists dom_of_overlap shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)

namespace MoT.S13V

variable {c : Curve} {s : Side} {p p' : Piece}

/-- `p` is a piece on the side `s` of the chord `c`. -/
abbrev PieceOn (c : Curve) (s : Side) (p : Piece) : Prop := IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) p

/-- The times in `(0, 1)` at which `c` is not on the ray `s`. -/
def Off (s : Side) (c : Curve) : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ c.run t ∉ shore s}

theorem isOpen_off (s : Side) (c : Curve) : IsOpen (Off s c) :=
  isOpen_Ioo.inter ((isClosed_closure.preimage (Lib.N17_2Window.continuous_run c)).isOpen_compl)

theorem times (hp : PieceOn c s p) (t : Side) : 0 ≤ p.a t ∧ p.a t < p.b t ∧ p.b t ≤ 1 :=
  ⟨(hp.2 t).2.1, (hp.2 t).2.2.1, (hp.2 t).2.2.2.1⟩

theorem runs_in (hp : PieceOn c s p) : RunsAlong p.F s.opp c (p.a s.opp) (p.b s.opp) (p.u s.opp) := by
  have := (hp.2 s.opp).2; rwa [wall_in] at this

theorem piece_off (hc : Good c) (hp : PieceOn c s p) {t : ℝ} (ht : t ∈ Ioo (p.a s.opp) (p.b s.opp)) : t ∈ Off s c := by
  obtain ⟨q, hq, hs, -, h1, h2⟩ := S13C1.piece_pocket_times hc hp
  obtain ⟨i0, -, i2⟩ := times hp s.opp
  have h3 : t ∈ Ioo (0 : ℝ) 1 := ⟨i0.trans_lt ht.1, ht.2.trans_le i2⟩
  exact ⟨h3, fun h => disjoint_left.1 (gap_left hc hq hs) (by rwa [h1, h2]) ⟨Ioo_subset_Icc_self h3, h⟩⟩

theorem off_piece (hc : Good c) {t : ℝ} (ht : t ∈ Off s c) : ∃ p, PieceOn c s p ∧ t ∈ Ioo (p.a s.opp) (p.b s.opp) := by
  obtain ⟨q, hq, rfl, hu⟩ := interval_exists (σ := s) hc (Ioo_subset_Icc_self ht.1) fun h => ht.2 h.2
  obtain ⟨p, hp, -, h1, h2⟩ := S13C1.pocket_piece_times hc hq
  exact ⟨p, hp, by rwa [h1, h2]⟩

theorem overlap (hc : Good c) (hp : PieceOn c s p) (hp' : PieceOn c s p') {t : ℝ} (ht : t ∈ Ioo (p.a s.opp) (p.b s.opp))
    (ht' : t ∈ Ioo (p'.a s.opp) (p'.b s.opp)) : p.U = p'.U := by
  obtain ⟨q, hq, hs, hU, h1, h2⟩ := S13C1.piece_pocket_times hc hp
  obtain ⟨q', hq', hs', hU', h1', h2'⟩ := S13C1.piece_pocket_times hc hp'
  rw [← hU, ← hU', dom_of_overlap hc hq hs hq' hs' (by rwa [h1, h2]) (by rwa [h1', h2'])]

/-- The first times of the pieces have the same order on the ray and on the chord. -/
theorem piece_order (hc : Good c) (hp : PieceOn c s p) (hp' : PieceOn c s p') (t : Side) : p.a t < p'.a t ↔ p.a s.opp < p'.a s.opp := by
  have hm : ∀ {p : Piece}, PieceOn c s p → ∀ t, p.a t ∈ Icc (0 : ℝ) 1 := fun h t => ⟨(times h t).1, (times h t).2.1.le.trans (times h t).2.2⟩
  have he : ∀ {p : Piece}, PieceOn c s p → c.run (p.a s.opp) = (rayCurve s).run (p.a s) := fun {p} h => by
    have h1 := (h.2 s.opp).1.2.1
    have h2 := (h.2 s).1.2.1
    rw [wall_in] at h1; rw [wall_out] at h2
    exact h1.symm.trans h2
  have hk : ∀ {p : Piece}, PieceOn c s p → p.a s.opp ∈ contacts s c := fun h =>
    ⟨hm h _, by show _ ∈ shore s; rw [he h]; exact ray_mem_shore s (hm h _)⟩
  have h : p.a s < p'.a s ↔ p.a s.opp < p'.a s.opp := by
    rw [← (contact_order hc).lt_iff_lt (hk hp) (hk hp'), ← (ray_height s).lt_iff_lt (hm hp s) (hm hp' s)]
    simp only [Function.comp_apply, he hp, he hp']
  have : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]
  rcases this with rfl | rfl
  exacts [h, Iff.rfl]

/-- Two pieces on one side: one is before the other. -/
theorem before (hc : Good c) (hp : PieceOn c s p) (hp' : PieceOn c s p') (h : p.a s.opp < p'.a s.opp) : p.b s.opp ≤ p'.a s.opp := by
  by_contra! h1
  obtain ⟨-, h2, -⟩ := times hp' s.opp
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 (lt_min h1 h2)
  have hU := overlap hc hp hp' ⟨h.trans ht.1, ht.2.trans_le (min_le_left _ _)⟩ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  obtain ⟨q, hq, -, hU1, h3, -⟩ := S13C1.piece_pocket_times hc hp
  obtain ⟨q', hq', -, hU2, h4, -⟩ := S13C1.piece_pocket_times hc hp'
  have := (S12G.same_pocket hc hq hq' (dom_eq (hU1.trans (hU.trans hU2.symm)))).2.1
  rw [h3, h4] at this
  exact h.ne this

/-- Inside the half-plane the chord meets at most one of the two rays at a time. -/
theorem off_or (hc : Good c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ∈ Off .left c ∨ t ∈ Off .right c := by
  by_contra! h
  have h1 : c.run t ∈ shore .left := by by_contra h'; exact h.1 ⟨ht, h'⟩
  have h2 : c.run t ∈ shore .right := by by_contra h'; exact h.2 ⟨ht, h'⟩
  have hp : c.run t ≠ pole := fun e =>
    ht.2.ne (hc.1 (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ (e.trans (show c.run 1 = pole from hc.2.2.1).symm))
  obtain ⟨a, ha, ea⟩ := (shore_cases h1).resolve_left hp
  obtain ⟨b, hb, eb⟩ := (shore_cases h2).resolve_left hp
  have e := Lib.N4_5D.realPt_inj (ea.symm.trans eb)
  simp only [Side.sign] at ha hb
  have h0 : a = 0 := by linarith
  refine ht.1.ne' (hc.1 (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ ?_)
  rw [ea, h0, show c.run 0 = pt 0 from hc.2.1]; simp [realPt]

/-- The contacts with one ray contain no interval of times. -/
theorem off_dense (hc : Good c) (h0 : volume c.realTrace = 0) (s : Side) {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ 1) :
    ∃ v ∈ Ioo t u, v ∈ Off s c := by
  by_contra! h
  have hI : ∀ v ∈ Ioo t u, v ∈ Ioo (0 : ℝ) 1 := fun v hv => ⟨ht.trans_lt hv.1, hv.2.trans_le hu⟩
  have h1 : ∀ v ∈ Ioo t u, ∃ x : ℝ, 0 ≤ s.sign * x ∧ c.run v = realPt x := fun v hv => by
    have h2 : c.run v ∈ shore s := by by_contra h'; exact h v hv ⟨hI v hv, h'⟩
    refine (shore_cases h2).resolve_left fun e => ?_
    exact (hI v hv).2.ne (hc.1 (Ioo_subset_Icc_self (hI v hv)) ⟨zero_le_one, le_rfl⟩ (e.trans (show c.run 1 = pole from hc.2.2.1).symm))
  obtain ⟨v, hv⟩ := nonempty_Ioo.2 htu
  obtain ⟨w, hw⟩ := nonempty_Ioo.2 hv.2
  have hw' : w ∈ Ioo t u := ⟨hv.1.trans hw.1, hw.2⟩
  obtain ⟨x, hx, ex⟩ := h1 v hv
  obtain ⟨y, hy, ey⟩ := h1 w hw'
  -- the heights of the points between are all taken
  have hxy : heightOf (realPt x) < heightOf (realPt y) := by
    have := contact_order (σ := s) hc ⟨Ioo_subset_Icc_self (hI v hv), by
      show _ ∈ shore s; by_contra h'; exact h v hv ⟨hI v hv, h'⟩⟩ ⟨Ioo_subset_Icc_self (hI w hw'), by
      show _ ∈ shore s; by_contra h'; exact h w hw' ⟨hI w hw', h'⟩⟩ hw.1
    simpa only [Function.comp_apply, ex, ey] using this
  have hne : x ≠ y := fun e => hxy.ne (by rw [e])
  -- a connected set of real points
  have hpre : IsPreconnected (c.run '' Icc v w) := isPreconnected_Icc.image _ (Lib.N17_2Window.continuous_run c).continuousOn
  have hsub : c.run '' Icc v w ⊆ range pt := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨z, -, e⟩ := h1 r ⟨hv.1.trans_le hr.1, hr.2.trans_lt hw'.2⟩
    exact ⟨z, e.symm⟩
  have hpre' : IsPreconnected (pt ⁻¹' (c.run '' Icc v w)) :=
    hpre.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap hsub
  have hre := hpre'.image Complex.re Complex.continuous_re.continuousOn
  have hseg : uIcc x y ⊆ c.realTrace := by
    intro z hz
    have hx' : x ∈ Complex.re '' (pt ⁻¹' (c.run '' Icc v w)) := ⟨(x : ℂ), ⟨v, ⟨le_rfl, hw.1.le⟩, ex⟩, Complex.ofReal_re x⟩
    have hy' : y ∈ Complex.re '' (pt ⁻¹' (c.run '' Icc v w)) := ⟨(y : ℂ), ⟨w, ⟨hw.1.le, le_rfl⟩, ey⟩, Complex.ofReal_re y⟩
    obtain ⟨ζ, ⟨r, hr, er⟩, rfl⟩ := hre.ordConnected.uIcc_subset hx' hy' hz
    obtain ⟨z', -, e⟩ := h1 r ⟨hv.1.trans_le hr.1, hr.2.trans_lt hw'.2⟩
    have : ζ = (z' : ℂ) := OnePoint.coe_injective (er.symm.trans e)
    subst this
    show realPt z' ∈ c.trace
    rw [← e]; exact Lib.N9_8.run_mem_trace c r
  have := measure_mono_null hseg h0
  rw [uIcc, Real.volume_Icc, ENNReal.ofReal_eq_zero] at this
  exact hne (by have := max_sub_min_eq_abs x y; have h3 := abs_nonneg (x - y); rw [← sub_eq_zero, ← abs_eq_zero]; linarith [abs_sub_comm x y])

/-- Times which are off both rays are dense. -/
theorem off_both (hc : Good c) (h0 : volume c.realTrace = 0) {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ 1) :
    ∃ v ∈ Ioo t u, ∀ s, v ∈ Off s c := by
  obtain ⟨v, hv, h1⟩ := off_dense hc h0 .left ht htu hu
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (((isOpen_off .left c).inter isOpen_Ioo).mem_nhds ⟨h1, hv⟩)
  have e : Ioo (max a t) (min b u) ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  obtain ⟨w, hw, h2⟩ := off_dense hc h0 .right (t := max a t) (u := min b u) (ht.trans (le_max_right _ _))
    ((max_lt hab.1 hv.1).trans (lt_min hab.2 hv.2)) ((min_le_right _ _).trans hu)
  refine ⟨w, (hs (e hw)).2, fun s => ?_⟩
  cases s
  exacts [(hs (e hw)).1, h2]

end MoT.S13V
