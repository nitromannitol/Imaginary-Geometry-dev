import MoT.S12E1A
import MoT.S12E1Def
import MoT.S12GB

/-!
# 12-E1, part B: the times of a piece on the chord are a gap of the contacts, on the ray the interval between them
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (shore contacts contact_order height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)

namespace MoT.S12E1

variable {γ : ℝ} {R : Measure ℂ → HField} {x : Weld} {s : Side} {p p' : Piece}

theorem piece_out (hp : PieceOf x s p) :
    ChordChart p.F p.U ((rayCurve s).run (p.a s)) ((rayCurve s).run (p.b s)) ∧
      RunsAlong p.F s (rayCurve s) (p.a s) (p.b s) (p.u s) := by
  have := hp.2 s; rwa [wall_out] at this

theorem piece_in (hp : PieceOf x s p) :
    ChordChart p.F p.U (x.c.run (p.a s.opp)) (x.c.run (p.b s.opp)) ∧
      RunsAlong p.F s.opp x.c (p.a s.opp) (p.b s.opp) (p.u s.opp) := by
  have := hp.2 s.opp; rwa [wall_in] at this

/-- The two marks are contacts of the chord with the ray. -/
theorem piece_marks (hp : PieceOf x s p) : x.c.run (p.a s.opp) = (rayCurve s).run (p.a s) ∧
    x.c.run (p.b s.opp) = (rayCurve s).run (p.b s) :=
  ⟨(piece_in hp).1.2.1.symm.trans (piece_out hp).1.2.1, (piece_in hp).1.2.2.symm.trans (piece_out hp).1.2.2⟩

theorem mem_times {t : Side} (hp : PieceOf x s p) : 0 ≤ p.a t ∧ p.a t < p.b t ∧ p.b t ≤ 1 :=
  ⟨(hp.2 t).2.1, (hp.2 t).2.2.1, (hp.2 t).2.2.2.1⟩

theorem closure_chart {F : SphereMap} {U : Region} {a b : Sph} (h : ChordChart F U a b) {z : Sph}
    (hz : z ∈ closure half) : F z ∈ closure U := by
  have h1 := h.1.2.image_closure (mem_image_of_mem F hz)
  exact closure_mono h.1.1.2.2.1.mapsTo.image_subset h1

/-- A part of the ray, between two times: an open set of real points. -/
theorem ray_part (s : Side) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    IsOpen (realPt ⁻¹' ((rayCurve s).run '' Ioo u v)) ∧ (realPt ⁻¹' ((rayCurve s).run '' Ioo u v)).Nonempty ∧
      realPt ⁻¹' ((rayCurve s).run '' Ioo u v) ⊆ s.ray := by
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.le.trans hv⟩
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv.le, hv⟩
  have hsub : ∀ {w : ℝ}, w ∈ Ioo u v → w ∈ Ioo (0 : ℝ) 1 := fun hw => ⟨hu.trans_lt hw.1, hw.2.trans_le hv⟩
  have h1 : ∀ {w : ℝ}, w ∈ Ioo u v → ∃ a ∈ s.ray, realPt a = (rayCurve s).run w := fun hw => by
    have : (rayCurve s).run _ ∈ s.physicalRay := ray_open s ▸ mem_image_of_mem _ (hsub hw)
    exact this
  have h3 : realPt ⁻¹' ((rayCurve s).run '' Ioo u v) ⊆ s.ray := by
    rintro a ⟨w, hw, e⟩
    obtain ⟨b, hb, e'⟩ := h1 hw
    exact Lib.N4_5D.realPt_inj (e'.trans e) ▸ hb
  have hcont : Continuous fun a : ℝ => heightOf (realPt a) := by
    have : (fun a : ℝ => heightOf (realPt a)) = fun a => 1 - 1 / (1 + a ^ 2) := by
      funext a; rw [Lib.N3_2.height_real]; ring_nf
    rw [this]
    exact continuous_const.sub (continuous_const.div (by fun_prop) fun a => by positivity)
  have h2 : realPt ⁻¹' ((rayCurve s).run '' Ioo u v) = s.ray ∩ {a | heightOf (realPt a) ∈
      Ioo (heightOf ((rayCurve s).run u)) (heightOf ((rayCurve s).run v))} := by
    refine Subset.antisymm (fun a ha => ⟨h3 ha, ?_⟩) ?_
    · obtain ⟨w, hw, e⟩ := ha
      show heightOf (realPt a) ∈ Ioo (heightOf ((rayCurve s).run u)) (heightOf ((rayCurve s).run v))
      rw [← e]
      have hw' := Ioo_subset_Icc_self (hsub hw)
      exact ⟨ray_height s hu' hw' hw.1, ray_height s hw' hv' hw.2⟩
    · rintro a ⟨ha, hh⟩
      obtain ⟨w, hw, e⟩ : realPt a ∈ (rayCurve s).run '' Ioo 0 1 := by rw [ray_open]; exact ⟨a, ha, rfl⟩
      have hw' := Ioo_subset_Icc_self hw
      replace hh : heightOf (realPt a) ∈ Ioo (heightOf ((rayCurve s).run u)) (heightOf ((rayCurve s).run v)) := hh
      rw [← e] at hh
      exact ⟨w, ⟨((ray_height s).lt_iff_lt hu' hw').1 hh.1, ((ray_height s).lt_iff_lt hw' hv').1 hh.2⟩, e⟩
  refine ⟨h2 ▸ (Lib.N3_2.ray_open s).inter (isOpen_Ioo.preimage hcont), ?_, h3⟩
  obtain ⟨w, hw⟩ := nonempty_Ioo.2 huv
  obtain ⟨a, -, e⟩ := h1 hw
  exact ⟨a, w, hw, e.symm⟩

theorem ray_part_pos (hx : Weldable γ R x) (s : Side) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    0 < x.ray (realPt ⁻¹' ((rayCurve s).run '' Ioo u v)) := by
  obtain ⟨h1, h2, h3⟩ := ray_part s hu huv hv
  refine hx.ray_diffuse.2 _ (fun a ha h0 => ?_) h1 h2
  have h4 : 0 < s.sign * a := h3 ha
  rw [mem_singleton_iff.1 h0, mul_zero] at h4; exact lt_irrefl _ h4

/-- **A piece on the side `s` is a pocket on that side, with the same times on the chord.** -/
theorem piece_pocket (hx : Weldable γ R x) (hp : PieceOf x s p) : ∃ q : Pocket, q.ofChord x.c ∧ q.side = s ∧
    onSphere q.dom = p.U ∧ q.first = p.a s.opp ∧ q.last = p.b s.opp := by
  have hc := good hx
  have h0 := hp.1
  rw [half_walls] at h0
  obtain ⟨q, hq, hU⟩ := exists_pocket hx h0
  have hside : q.side = s := by
    by_contra hne
    obtain ⟨l0, l1, l2, -, -, li, lf⟩ := (piece_out hp).2
    refine (ray_part_pos hx s l0 l1 l2).ne' (measure_mono_null ?_ hx.contact_ray)
    rintro a ⟨u, hu, e⟩
    show realPt a ∈ x.c.trace
    obtain ⟨r, hr, rfl⟩ : u ∈ p.u s '' Ioi 0 := li ▸ hu
    have h1 : realPt a ∈ closure (onSphere q.dom) := by
      rw [hU, ← e, ← lf r hr]
      exact closure_chart (piece_out hp).1 (Lib.N9_8.realPt_mem_closure_half _)
    have ha : a ∈ s.ray := (ray_part s l0 l1 l2).2.2 ⟨_, hu, e⟩
    rcases Lib.N6_6Region.closed_cases hq h1 with h | h | ⟨t, -, h⟩
    · exact absurd (Lib.N6_6Region.dom_in hq h).1 (S12G.shore_not_half (s := s) (subset_closure ⟨a, ha, rfl⟩))
    · obtain ⟨b, hb, e'⟩ := hq.2.2.2.2.2.1 h
      exact absurd (Lib.N14_1.side_eq_of_ray (Lib.N4_5D.realPt_inj e' ▸ hb) ha) hne
    · exact h ▸ Lib.N9_8.run_mem_trace x.c t
  have key : ∀ t ∈ Icc (0 : ℝ) 1, x.c.run t ∈ closure p.U → x.c.run t ∈ shore s → t = q.first ∨ t = q.last := by
    intro t ht h1 h2
    have h3 := (Lib.N6_6Region.run_mem hq hc.1 ht).1 (hU ▸ h1)
    by_contra! hn
    exact disjoint_left.1 (Lib.N5_3Fin.gap_left hc hq hside)
      ⟨lt_of_le_of_ne h3.1 hn.1.symm, lt_of_le_of_ne h3.2 hn.2⟩ ⟨ht, h2⟩
  obtain ⟨i0, i1, i2⟩ := mem_times (t := s.opp) hp
  obtain ⟨o0, o1, o2⟩ := mem_times (t := s) hp
  obtain ⟨m1, m2⟩ := piece_marks hp
  have ha := key (p.a s.opp) ⟨i0, i1.le.trans i2⟩
    ((piece_in hp).1.2.1 ▸ closure_chart (piece_in hp).1 Lib.N17_2Chart.pt_zero_mem)
    (m1 ▸ ray_mem_shore s ⟨o0, o1.le.trans o2⟩)
  have hb := key (p.b s.opp) ⟨i0.trans i1.le, i2⟩
    ((piece_in hp).1.2.2 ▸ closure_chart (piece_in hp).1 Lib.N17_2Chart.pole_mem)
    (m2 ▸ ray_mem_shore s ⟨o0.trans o1.le, o2⟩)
  have hfl := hq.2.1
  refine ⟨q, hq, hside, hU, ?_⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) i1.ne
  · exact ⟨ha.symm, hb.symm⟩
  · rw [ha, hb] at i1; exact absurd i1 hfl.not_gt
  · exact absurd (ha.trans hb.symm) i1.ne

theorem dom_eq {q q' : Pocket} (h : onSphere q.dom = onSphere q'.dom) : q.dom = q'.dom :=
  SetLike.coe_injective (OnePoint.coe_injective.image_injective h)

/-- The piece in a pocket. -/
theorem pocket_piece (hx : Weldable γ R x) {q : Pocket} (hq : q.ofChord x.c) : ∃ p : Piece, PieceOf x q.side p ∧
    onSphere q.dom = p.U ∧ q.first = p.a q.side.opp ∧ q.last = p.b q.side.opp := by
  obtain ⟨s, p, hp, hU⟩ := hx.pieces _ (pocket_comp hq)
  obtain ⟨q', hq', hs, hU', h1, h2⟩ := piece_pocket hx hp
  obtain ⟨e1, e2, e3⟩ := S12G.same_pocket (good hx) hq hq' (dom_eq (hU.symm.trans hU'.symm))
  obtain rfl : s = q.side := hs.symm.trans e1.symm
  exact ⟨p, hp, hU.symm, e2.trans h1, e3.trans h2⟩

/-- Every component is on one side only. -/
theorem side_unique (hx : Weldable γ R x) {s' : Side} (hp : PieceOf x s p) (hp' : PieceOf x s' p')
    (h : p.U = p'.U) : s = s' := by
  obtain ⟨q, hq, hs, hU, -⟩ := piece_pocket hx hp
  obtain ⟨q', hq', hs', hU', -⟩ := piece_pocket hx hp'
  rw [← hs, ← hs']
  exact (S12G.same_pocket (good hx) hq hq' (dom_eq (hU.trans (h.trans hU'.symm)))).1

/-- Inside the chord interval of a piece there is no contact with its ray. -/
theorem chord_gap (hx : Weldable γ R x) (hp : PieceOf x s p) {t : ℝ} (ht : t ∈ Ioo (p.a s.opp) (p.b s.opp)) :
    x.c.run t ∉ shore s := by
  obtain ⟨q, hq, hs, -, h1, h2⟩ := piece_pocket hx hp
  obtain ⟨i0, -, i2⟩ := mem_times (t := s.opp) hp
  exact fun h => disjoint_left.1 (Lib.N5_3Fin.gap_left (good hx) hq hs) (h1 ▸ h2 ▸ ht)
    ⟨⟨i0.trans ht.1.le, ht.2.le.trans i2⟩, h⟩

/-- Every time at which the chord is not on the ray is in the interval of a piece. -/
theorem chord_cover (hx : Weldable γ R x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : x.c.run t ∉ shore s) :
    ∃ p, PieceOf x s p ∧ t ∈ Ioo (p.a s.opp) (p.b s.opp) := by
  obtain ⟨q, hq, rfl, hu⟩ := Lib.N5_3Fin.interval_exists (good hx) ht (fun h' => h h'.2)
  obtain ⟨p, hp, -, h1, h2⟩ := pocket_piece hx hq
  exact ⟨p, hp, h1 ▸ h2 ▸ hu⟩

/-- Every time at which the ray is not on the chord is in the interval of a piece. -/
theorem ray_cover (hx : Weldable γ R x) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (h : (rayCurve s).run v ∉ x.c.trace) :
    ∃ p, PieceOf x s p ∧ v ∈ Ioo (p.a s) (p.b s) := by
  have hc := good hx
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact h (by rw [ray_zero, ← show x.c.run 0 = pt 0 from hc.2.1]; exact Lib.N9_8.run_mem_trace x.c 0)
  have hv1 : v ≠ 1 := by
    rintro rfl
    exact h (by rw [ray_one, ← show x.c.run 1 = pole from hc.2.2.1]; exact Lib.N9_8.run_mem_trace x.c 1)
  obtain ⟨a, ha, e⟩ : (rayCurve s).run v ∈ s.physicalRay :=
    ray_open s ▸ mem_image_of_mem _ ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hv1⟩
  have hG : Lib.N4_5I.Good x.c := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    Lib.N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
  obtain ⟨q, hq, rfl, hb⟩ := S12G.exists_base hG ha (e ▸ h)
  obtain ⟨p, hp, -, h1, h2⟩ := pocket_piece hx hq
  refine ⟨p, hp, ?_⟩
  have h3 := mem_image_of_mem heightOf hb
  rw [Lib.N5_3Fin.height_base hc hq rfl, h1, h2, (piece_marks hp).1, (piece_marks hp).2, e] at h3
  obtain ⟨o0, o1, o2⟩ := mem_times (t := q.side) hp
  exact ⟨((ray_height _).lt_iff_lt ⟨o0, o1.le.trans o2⟩ hv).1 h3.1,
    ((ray_height _).lt_iff_lt hv ⟨o0.trans o1.le, o2⟩).1 h3.2⟩

/-- Pieces on one side with overlapping chord intervals have one domain. -/
theorem piece_overlap (hx : Weldable γ R x) (hp : PieceOf x s p) (hp' : PieceOf x s p') {t : ℝ}
    (ht : t ∈ Ioo (p.a s.opp) (p.b s.opp)) (ht' : t ∈ Ioo (p'.a s.opp) (p'.b s.opp)) : p.U = p'.U := by
  obtain ⟨q, hq, hs, hU, h1, h2⟩ := piece_pocket hx hp
  obtain ⟨q', hq', hs', hU', h1', h2'⟩ := piece_pocket hx hp'
  rw [← hU, ← hU', Lib.N5_3Fin.dom_of_overlap (good hx) hq hs hq' hs' (h1 ▸ h2 ▸ ht) (h1' ▸ h2' ▸ ht')]

end MoT.S12E1
