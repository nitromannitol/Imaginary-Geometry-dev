import MoT.S13C1

/-!
# 13.M, part A: the pieces of one chord, along both walls

`W` is a simple chord from `0` to `∞`; the pieces on the side `σ` are those between the ray `σ` and `W`. Deterministic. For a wall `τ` the piece `p` has the
open interval of times `(p.a τ, p.b τ)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

namespace MoT.S13M

open MoT.S13C0 MoT.S12E1 MoT.S28C1 MoT.S28C3 MoT.S13C1
open IGBlueprint.Lib.N5_3Fin (Good shore contacts contact_order shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)

variable {W : Curve} {σ : Side} {p p' : Piece}

/-- `p` is a piece of the chord `W` on the side `σ`. -/
abbrev PieceIn (W : Curve) (σ : Side) (p : Piece) : Prop := IsPiece half (walls (sideOf σ) fun _ : Fin 1 => W) p

theorem side_cases (σ τ : Side) : τ = σ ∨ τ = σ.opp := by cases σ <;> cases τ <;> simp [Side.opp]

theorem piece_times (hp : PieceIn W σ p) (τ : Side) : 0 ≤ p.a τ ∧ p.a τ < p.b τ ∧ p.b τ ≤ 1 :=
  ⟨(hp.2 τ).2.1, (hp.2 τ).2.2.1, (hp.2 τ).2.2.2.1⟩

/-- Contacts have the same order on the chord and on the ray. -/
theorem contact_lt (hc : Good W) {t t' v v' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) (e : W.run t = (rayCurve σ).run v)
    (e' : W.run t' = (rayCurve σ).run v') : t < t' ↔ v < v' := by
  have h1 : t ∈ contacts σ W := ⟨ht, by show _ ∈ shore σ; rw [e]; exact ray_mem_shore σ hv⟩
  have h2 : t' ∈ contacts σ W := ⟨ht', by show _ ∈ shore σ; rw [e']; exact ray_mem_shore σ hv'⟩
  rw [← (contact_order hc).lt_iff_lt h1 h2, ← (ray_height σ).lt_iff_lt hv hv']
  simp only [Function.comp_apply, e, e']

/-- The two marks are contacts. -/
theorem piece_marks (hp : PieceIn W σ p) : W.run (p.a σ.opp) = (rayCurve σ).run (p.a σ) ∧
    W.run (p.b σ.opp) = (rayCurve σ).run (p.b σ) := by
  have h1 := (hp.2 σ).1
  have h2 := (hp.2 σ.opp).1
  rw [wall_out] at h1
  rw [wall_in] at h2
  exact ⟨h2.2.1.symm.trans h1.2.1, h2.2.2.symm.trans h1.2.2⟩

/-- Different pieces on one side follow each other, on both walls in the same order. -/
theorem piece_apart (hc : Good W) (hp : PieceIn W σ p) (hp' : PieceIn W σ p') (hU : p.U ≠ p'.U) :
    (∀ τ, p.b τ ≤ p'.a τ) ∨ ∀ τ, p'.b τ ≤ p.a τ := by
  have key : ∀ {p p' : Piece}, PieceIn W σ p → PieceIn W σ p' → p.b σ.opp ≤ p'.a σ.opp → ∀ τ, p.b τ ≤ p'.a τ := by
    intro p p' hp hp' h τ
    obtain ⟨a0, a1, a2⟩ := piece_times hp σ
    obtain ⟨b0, b1, b2⟩ := piece_times hp' σ
    obtain ⟨c0, c1, c2⟩ := piece_times hp σ.opp
    obtain ⟨d0, d1, d2⟩ := piece_times hp' σ.opp
    rcases side_cases σ τ with rfl | rfl
    · refine not_lt.1 fun h' => not_lt.2 h ?_
      exact (contact_lt hc ⟨d0, d1.le.trans d2⟩ ⟨c0.trans c1.le, c2⟩ ⟨b0, b1.le.trans b2⟩ ⟨a0.trans a1.le, a2⟩
        (piece_marks hp').1 (piece_marks hp).2).2 h'
    · exact h
  obtain ⟨q, hq, hs, e, h1, h2⟩ := piece_pocket_times hc hp
  obtain ⟨q', hq', hs', e', h1', h2'⟩ := piece_pocket_times hc hp'
  have hne : q.dom ≠ q'.dom := fun h => hU (e.symm.trans ((congrArg onSphere h).trans e'))
  rcases S12G.apart_pockets hc hq hq' (hs.trans hs'.symm) hne with h | h
  · exact .inl (key hp hp' (h1' ▸ h2 ▸ h))
  · exact .inr (key hp' hp (h1 ▸ h2' ▸ h))

/-- Every time at which the chord is not on the ray is in the interval of a piece. -/
theorem chord_cover (hc : Good W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : W.run t ∉ shore σ) :
    ∃ p, PieceIn W σ p ∧ t ∈ Ioo (p.a σ.opp) (p.b σ.opp) := by
  obtain ⟨q, hq, rfl, hu⟩ := N5_3Fin.interval_exists hc ht (fun h' => h h'.2)
  obtain ⟨p, hp, -, h1, h2⟩ := pocket_piece_times hc hq
  exact ⟨p, hp, by rwa [h1, h2]⟩

/-- Every time at which the ray is not on the chord is in the interval of a piece. -/
theorem ray_cover (hc : Good W) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (h : (rayCurve σ).run v ∉ W.trace) :
    ∃ p, PieceIn W σ p ∧ v ∈ Ioo (p.a σ) (p.b σ) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact h (by rw [ray_zero, ← show W.run 0 = pt 0 from hc.2.1]; exact N9_8.run_mem_trace W 0)
  have hv1 : v ≠ 1 := by
    rintro rfl
    exact h (by rw [ray_one, ← show W.run 1 = pole from hc.2.2.1]; exact N9_8.run_mem_trace W 1)
  obtain ⟨a, ha, e⟩ : (rayCurve σ).run v ∈ σ.physicalRay :=
    ray_open σ ▸ mem_image_of_mem _ ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hv1⟩
  have hG : N4_5I.Good W := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
  obtain ⟨q, hq, rfl, hb⟩ := S12G.exists_base hG ha (e ▸ h)
  obtain ⟨p, hp, -, h1, h2⟩ := pocket_piece_times hc hq
  refine ⟨p, hp, ?_⟩
  have h3 := mem_image_of_mem heightOf hb
  rw [N5_3Fin.height_base hc hq rfl, ← h1, ← h2, (piece_marks hp).1, (piece_marks hp).2, e] at h3
  obtain ⟨o0, o1, o2⟩ := piece_times hp q.side
  exact ⟨((ray_height _).lt_iff_lt ⟨o0, o1.le.trans o2⟩ hv).1 h3.1,
    ((ray_height _).lt_iff_lt hv ⟨o0.trans o1.le, o2⟩).1 h3.2⟩

/-- A point in the closure of two different pieces of one side is a mark of the first. -/
theorem piece_pinch (hc : Good W) (hp : PieceIn W σ p) (hp' : PieceIn W σ p') (hU : p.U ≠ p'.U) {z : Sph}
    (hz : z ∈ closure p.U) (hz' : z ∈ closure p'.U) : z = p.F (pt 0) ∨ z = p.F pole := by
  obtain ⟨q, hq, hs, e, h1, h2⟩ := piece_pocket_times hc hp
  obtain ⟨q', hq', hs', e', h1', h2'⟩ := piece_pocket_times hc hp'
  have hne : q.dom ≠ q'.dom := fun h => hU (e.symm.trans ((congrArg onSphere h).trans e'))
  have hch := (hp.2 σ.opp).1
  rw [wall_in] at hch
  rw [← e] at hz
  rw [← e'] at hz'
  have hcl : ∀ {q : Pocket}, q.ofChord W → closure (onSphere q.dom) ∩ (half \ W.trace) ⊆ onSphere q.dom := N6_6Region.dom_closed
  have heq : onSphere q.dom ≠ onSphere q'.dom := fun h => hne (SetLike.coe_injective (OnePoint.coe_injective.image_injective h))
  rcases N6_6Region.closed_cases hq hz with h | h | ⟨t, ht, rfl⟩
  · exact (heq (N6_6Region.region_eq (N6_6Region.dom_region hq) (N6_6Region.dom_region hq') (N6_6Region.dom_in hq) (N6_6Region.dom_in hq')
      (hcl hq) (hcl hq') ⟨z, h, hcl hq' ⟨hz', N6_6Region.dom_in hq h⟩⟩)).elim
  · obtain ⟨x, -, rfl⟩ := hq.2.2.2.2.2.1 h
    exact (heq (N6_6Region.region_at (N6_6Region.dom_region hq) (N6_6Region.dom_region hq') (N6_6Region.dom_in hq) (N6_6Region.dom_in hq')
      (hcl hq) (hcl hq') (disjoint_left.1 hq.2.2.2.2.2.2.1 h) hz hz')).elim
  · have ht1 : t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc hq.1 hq.2.2.1 ht
    have ht' := (N6_6Region.run_mem hq' hc.1 ht1).1 hz'
    rcases S12G.apart_pockets hc hq hq' (hs.trans hs'.symm) hne with h | h
    · exact .inr (by rw [hch.2.2, ← h2, le_antisymm ht.2 (h.trans ht'.1)])
    · exact .inl (by rw [hch.2.1, ← h1, le_antisymm (ht'.2.trans h) ht.1])

/-- The chord does not run along a ray, if its contacts are a null set. -/
theorem off_ray (hc : Good W) (h0 : interior (W.realTrace ∩ σ.ray) = ∅) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t ∈ Ioo a b, W.run t ∉ shore σ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  obtain ⟨t', ht'⟩ := nonempty_Ioo.2 ht.2
  have hI : ∀ {u}, u ∈ Ioo a b → u ∈ Icc (0 : ℝ) 1 := fun hu => ⟨ha.trans hu.1.le, hu.2.le.trans hb⟩
  have htb : t' ∈ Ioo a b := ⟨ht.1.trans ht'.1, ht'.2⟩
  have hreal : ∀ u ∈ Ioo a b, ∃ x : ℝ, 0 < σ.sign * x ∧ W.run u = realPt x := fun u hu => by
    have h1 : W.run u ≠ pole := fun e => by
      have := hc.1 (hI hu) ⟨zero_le_one, le_rfl⟩ (e.trans (show W.run 1 = pole from hc.2.2.1).symm)
      linarith [hu.2]
    rcases shore_cases (hcon u hu) with e | ⟨x, hx, e⟩
    · exact (h1 e).elim
    · refine ⟨x, lt_of_le_of_ne hx fun e0 => ?_, e⟩
      have hx0 : x = 0 := (mul_eq_zero.1 e0.symm).resolve_left (N4_5G.sign_ne σ)
      have := (S12G.run_eq_zero hc (hI hu) e).2 hx0
      linarith [hu.1]
  obtain ⟨x, hx, ex⟩ := hreal t ht
  obtain ⟨x', hx', ex'⟩ := hreal t' htb
  have hlt : heightOf (realPt x) < heightOf (realPt x') := by
    have := contact_order (σ := σ) hc ⟨hI ht, hcon t ht⟩ ⟨hI htb, hcon t' htb⟩ ht'.1
    simpa only [Function.comp_apply, ex, ex'] using this
  rw [S12G.height_side hx.le hx'.le] at hlt
  have hsub : {y | σ.sign * x < σ.sign * y ∧ σ.sign * y < σ.sign * x'} ⊆ W.realTrace ∩ σ.ray := by
    rintro y ⟨h1, h2⟩
    have hy : 0 < σ.sign * y := hx.trans h1
    have hcont : ContinuousOn (heightOf ∘ W.run) (Icc t t') :=
      N3_2.height_cont.comp (N17_2Window.continuous_run W).continuousOn fun u hu =>
        N5_3Fin.shore_subset (hcon u ⟨ht.1.trans_le hu.1, hu.2.trans_lt ht'.2⟩)
    obtain ⟨u, hu, e⟩ := intermediate_value_Ioo ht'.1.le hcont
      (show heightOf (realPt y) ∈ Ioo _ _ by
        simp only [Function.comp_apply, ex, ex']
        exact ⟨(S12G.height_side hx.le hy.le).2 h1, (S12G.height_side hy.le hx'.le).2 h2⟩)
    have hu' : u ∈ Ioo a b := ⟨ht.1.trans hu.1, hu.2.trans ht'.2⟩
    have := N5_3Fin.height_inj (hcon u hu') (S12G.ray_shore hy.le) e
    refine ⟨?_, hy⟩
    show realPt y ∈ W.trace
    rw [← this]; exact N9_8.run_mem_trace W u
  have ho : IsOpen {y | σ.sign * x < σ.sign * y ∧ σ.sign * y < σ.sign * x'} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const)
  obtain ⟨m, h1, h2⟩ := exists_between hlt
  have hm : σ.sign * (σ.sign * m) = m := by cases σ <;> simp [Side.sign]
  have : σ.sign * m ∈ interior (W.realTrace ∩ σ.ray) := interior_maximal hsub ho ⟨by rwa [hm], by rwa [hm]⟩
  rw [h0] at this
  exact this

end MoT.S13M
