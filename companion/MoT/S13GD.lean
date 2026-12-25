import MoT.S13C1

/-!
# 13.G, part D: the pieces on one side of a simple chord

`Pc W s p`: `p` is a piece between the ray `s` and the simple chord `W`. The pieces have disjoint time intervals on both walls (`disj`), in the same order
(`order`); a time is in one of them if and only if the wall is there off the other wall (`chord_iff`, `ray_iff`). The proofs are those of `S12E1B`, which
are written for a whole configuration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1
open IGBlueprint.Lib.N5_3Fin (Good shore contacts contact_order height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)

namespace MoT.S13G

variable {W : Curve} {s : Side} {p p' : Piece}

/-- A piece between the ray `s` and the chord `W`. -/
abbrev Pc (W : Curve) (s : Side) (p : Piece) : Prop := IsPiece half (walls (sideOf s) fun _ : Fin 1 => W) p

theorem out (hp : Pc W s p) : ChordChart p.F p.U ((rayCurve s).run (p.a s)) ((rayCurve s).run (p.b s)) ∧
    RunsAlong p.F s (rayCurve s) (p.a s) (p.b s) (p.u s) := by
  have := hp.2 s; rwa [wall_out] at this

theorem inn (hp : Pc W s p) : ChordChart p.F p.U (W.run (p.a s.opp)) (W.run (p.b s.opp)) ∧
    RunsAlong p.F s.opp W (p.a s.opp) (p.b s.opp) (p.u s.opp) := by
  have := hp.2 s.opp; rwa [wall_in] at this

theorem marks (hp : Pc W s p) : W.run (p.a s.opp) = (rayCurve s).run (p.a s) ∧ W.run (p.b s.opp) = (rayCurve s).run (p.b s) :=
  ⟨(inn hp).1.2.1.symm.trans (out hp).1.2.1, (inn hp).1.2.2.symm.trans (out hp).1.2.2⟩

theorem times (hp : Pc W s p) (t : Side) : 0 ≤ p.a t ∧ p.a t < p.b t ∧ p.b t ≤ 1 := ⟨(hp.2 t).2.1, (hp.2 t).2.2.1, (hp.2 t).2.2.2.1⟩

theorem time_a (hp : Pc W s p) (t : Side) : p.a t ∈ Icc (0 : ℝ) 1 := ⟨(times hp t).1, (times hp t).2.1.le.trans (times hp t).2.2⟩
theorem time_b (hp : Pc W s p) (t : Side) : p.b t ∈ Icc (0 : ℝ) 1 := ⟨(times hp t).1.trans (times hp t).2.1.le, (times hp t).2.2⟩

/-- Contacts have the same order on the chord and on the ray. -/
theorem contact (hc : Good W) {t t' v v' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1)
    (e : W.run t = (rayCurve s).run v) (e' : W.run t' = (rayCurve s).run v') : t < t' ↔ v < v' := by
  have h1 : t ∈ contacts s W := ⟨ht, by show _ ∈ shore s; rw [e]; exact ray_mem_shore s hv⟩
  have h2 : t' ∈ contacts s W := ⟨ht', by show _ ∈ shore s; rw [e']; exact ray_mem_shore s hv'⟩
  rw [← (contact_order hc).lt_iff_lt h1 h2, ← (ray_height s).lt_iff_lt hv hv']
  simp only [Function.comp_apply, e, e']

theorem side_cases (s t : Side) : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]

/-- The order of the pieces is the same on both walls. -/
theorem order (hc : Good W) (hp : Pc W s p) (hp' : Pc W s p') (t t' : Side) : p.a t < p'.a t ↔ p.a t' < p'.a t' := by
  have h : ∀ t, p.a t < p'.a t ↔ p.a s < p'.a s := fun t => by
    rcases side_cases s t with rfl | rfl
    · exact Iff.rfl
    · exact contact hc (time_a hp _) (time_a hp' _) (time_a hp _) (time_a hp' _) (marks hp).1 (marks hp').1
  rw [h t, h t']

theorem gap (hc : Good W) (hp : Pc W s p) {t : ℝ} (ht : t ∈ Ioo (p.a s.opp) (p.b s.opp)) : W.run t ∉ shore s := by
  obtain ⟨q, hq, hs, -, h1, h2⟩ := piece_pocket_times hc hp
  obtain ⟨i0, -, i2⟩ := times hp s.opp
  exact fun h => disjoint_left.1 (N5_3Fin.gap_left hc hq hs) (h1 ▸ h2 ▸ ht) ⟨⟨i0.trans ht.1.le, ht.2.le.trans i2⟩, h⟩

/-- The times of the pieces on the chord: the chord is not on the ray. -/
theorem chord_iff (hc : Good W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : W.run t ∉ shore s ↔ ∃ p, Pc W s p ∧ t ∈ Ioo (p.a s.opp) (p.b s.opp) := by
  refine ⟨fun h => ?_, fun ⟨p, hp, h⟩ => gap hc hp h⟩
  obtain ⟨q, hq, rfl, hu⟩ := N5_3Fin.interval_exists hc ht (fun h' => h h'.2)
  obtain ⟨p, hp, -, h1, h2⟩ := pocket_piece_times hc hq
  exact ⟨p, hp, h1.symm ▸ h2.symm ▸ hu⟩

/-- The times of the pieces on the ray: the ray is not on the chord. -/
theorem ray_iff (hc : Good W) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (rayCurve s).run v ∉ W.trace ↔ ∃ p, Pc W s p ∧ v ∈ Ioo (p.a s) (p.b s) := by
  constructor
  · intro h
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact h (by rw [ray_zero, ← show W.run 0 = pt 0 from hc.2.1]; exact N9_8.run_mem_trace W 0)
    have hv1 : v ≠ 1 := by
      rintro rfl
      exact h (by rw [ray_one, ← show W.run 1 = pole from hc.2.2.1]; exact N9_8.run_mem_trace W 1)
    obtain ⟨a, ha, e⟩ : (rayCurve s).run v ∈ s.physicalRay :=
      ray_open s ▸ mem_image_of_mem _ ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hv1⟩
    have hG : N4_5I.Good W := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
    obtain ⟨q, hq, rfl, hb⟩ := S12G.exists_base hG ha (e ▸ h)
    obtain ⟨p, hp, -, h1, h2⟩ := pocket_piece_times hc hq
    refine ⟨p, hp, ?_⟩
    have h3 := mem_image_of_mem heightOf hb
    rw [N5_3Fin.height_base hc hq rfl, ← h1, ← h2, (marks hp).1, (marks hp).2, e] at h3
    exact ⟨((ray_height _).lt_iff_lt (time_a hp _) hv).1 h3.1, ((ray_height _).lt_iff_lt hv (time_b hp _)).1 h3.2⟩
  · rintro ⟨p, hp, h⟩ ⟨t, ht, e⟩
    have h1 := (contact hc (time_a hp _) ht (time_a hp _) hv (marks hp).1 e).2 h.1
    have h2 := (contact hc ht (time_b hp _) hv (time_b hp _) e (marks hp).2).2 h.2
    exact gap hc hp ⟨h1, h2⟩ (e ▸ ray_mem_shore s hv)

/-- Two pieces with a common time, on either wall, are the same component. -/
theorem overlap (hc : Good W) (hp : Pc W s p) (hp' : Pc W s p') (t : Side) {r : ℝ} (h : r ∈ Ioo (p.a t) (p.b t)) (h' : r ∈ Ioo (p'.a t) (p'.b t)) :
    p.U = p'.U := by
  have h1 : p.a t < p'.b t := h.1.trans h'.2
  have h2 : p'.a t < p.b t := h'.1.trans h.2
  have key : p.a s.opp < p'.b s.opp ∧ p'.a s.opp < p.b s.opp := by
    rcases side_cases s t with rfl | rfl
    · exact ⟨(contact hc (time_a hp _) (time_b hp' _) (time_a hp _) (time_b hp' _) (marks hp).1 (marks hp').2).2 h1,
        (contact hc (time_a hp' _) (time_b hp _) (time_a hp' _) (time_b hp _) (marks hp').1 (marks hp).2).2 h2⟩
    · exact ⟨h1, h2⟩
  obtain ⟨x, h3, h4⟩ := exists_between (max_lt (lt_min (times hp s.opp).2.1 key.1) (lt_min key.2 (times hp' s.opp).2.1))
  obtain ⟨q, hq, hs, hU, e1, e2⟩ := piece_pocket_times hc hp
  obtain ⟨q', hq', hs', hU', e1', e2'⟩ := piece_pocket_times hc hp'
  have m1 : x ∈ Ioo q.first q.last := by rw [e1, e2]; exact ⟨(le_max_left _ _).trans_lt h3, h4.trans_le (min_le_left _ _)⟩
  have m2 : x ∈ Ioo q'.first q'.last := by rw [e1', e2']; exact ⟨(le_max_right _ _).trans_lt h3, h4.trans_le (min_le_right _ _)⟩
  rw [← hU, ← hU', N5_3Fin.dom_of_overlap hc hq hs hq' hs' m1 m2]

/-- The wall of the bank `t`. -/
theorem wall_simple (hc : Good W) (t : Side) : (walls (sideOf s) (fun _ : Fin 1 => W) t).Simple := by
  rcases side_cases s t with rfl | rfl
  · rw [wall_out]; exact ray_simple _
  · rw [wall_in]; exact hc.1

theorem half_chart (hp : Pc W s p) : Conf (localCoord p.F) hWin hWin ∧ pole ∉ p.U := by
  have hsub : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hU : pole ∉ p.U := fun hx => pole_notMem_half (hsub hx)
  obtain ⟨-, d1, b1⟩ := chart_fin (hp.2 .left).1 hU
  exact ⟨⟨d1, b1.injOn, fun z hz => by
    obtain ⟨w, hw, e⟩ := hsub (b1.mapsTo hz)
    exact OnePoint.coe_injective e ▸ hw⟩, hU⟩

end MoT.S13G
