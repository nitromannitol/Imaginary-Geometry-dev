import IGBlueprint.Lib.N11_4TffGat
import IGBlueprint.Lib.N11_4RflPath
import IGBlueprint.Lib.S2_N11_4ArrStage
import IGBlueprint.Lib.S2_N11_4Check

/-! # Node 11.4, the middle comparison: levels

The path drawn so far stays near the first end (`front_level`), so it misses the window of the other end (`path_off`). The hull is closed
(`hull_closed`) and contains the end (`end_hull`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tff
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable {J J₀ J₁ : Junction} {κ : Shape} {x : MidChord}

theorem box_banks (hJ : J.OK) (hκ : J.allows κ) {i : ℕ} (hi : i < (J.box κ).F.outer.n) :
    (J.box κ).F.outer.patch i ∩ closure half ⊆ J.e.near (-(4 * J.L)) := by
  have h := (box_data hJ hκ).1.outer
  rw [h] at hi ⊢
  cases κ with
  | walk s => exact (hJ.models.edgeThrough J.h s hκ).banks i hi
  | redraw => exact (hJ.models.midThrough J.i).1.banks i hi
  | free => exact (hJ.models.midThrough J.i).1.banks i hi

theorem box_area (hJ : J.OK) (hκ : J.allows κ) : (J.box κ).F.box.area ⊆ band 0 (J.L / 2) := by
  rw [(box_data hJ hκ).1.box]
  cases κ with
  | walk s => exact (hJ.valid.2.1 J.h s hκ).2.1
  | redraw => exact (hJ.valid.1 J.i).2.1
  | free => exact (hJ.valid.1 J.i).2.1

/-- **What a front has drawn stays near the end of its box.** -/
theorem front_level (hJ : J.OK) (hκ : J.allows κ) {z : Curve} (hz : (J.box κ).F.front z) {q : Sph} (hq : q ∈ z.trace) (hh : q ∈ closure half) :
    q ∈ J.e.near (-(4 * J.L)) := by
  have L0 := hJ.pos
  have hV := (box_data hJ hκ).1.valid
  obtain ⟨h1, -, h3, h4, -⟩ := hz
  have hK := (hV.2.2.2.2.2.2.2.1 _ h3).2.2.2
  have zr := N11_3Fin.run_cont z
  obtain ⟨T, σ, C, -⟩ := N11_3Fin.exists_cut hV.1 z
  have hσ : σ ∈ unitInterval := ⟨C.σ_mem.1, C.σ_mem.2.trans C.T_mem.2⟩
  rw [h1, C.toW] at hq
  obtain ⟨u, hu, rfl⟩ := (N11_4Rdn.seg_mem zr N11_3Fin.I0 C.T_mem C.T_mem.1).1 hq
  rcases le_total u σ with h | h
  · have hm : z.run u ∈ ((J.box κ).F.box.toV z).rev.trace := by
      rw [N11_4Rdn.trace_rev', C.toV]
      exact (N11_4Rdn.seg_mem zr N11_3Fin.I0 hσ hσ.1).2 ⟨u, ⟨hu.1, h⟩, rfl⟩
    obtain ⟨i, hi, hp⟩ := N11_4Rfl.follows_mem h4 hm
    exact box_banks hJ hκ hi ⟨hp, hh⟩
  · have hm : z.run u ∈ ((J.box κ).F.box.crossing z).trace := by
      rw [C.cross]
      exact (N11_4Rdn.seg_mem zr hσ C.T_mem C.σ_mem.2).2 ⟨u, ⟨h, hu.2⟩, rfl⟩
    obtain ⟨w, hw, e⟩ := hK hm
    rw [← e]
    exact N11_4.band_near J.e (by linarith) (box_area hJ hκ ⟨w, hw.1.1, rfl⟩)

theorem dil_cl {r : ℝ} (hr : 0 < r) {q : Sph} (h : q ∈ closure half) : dilation r q ∈ closure half := by
  rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff hr 0 h

theorem ends_apart {e e' : End} (he : e ≠ e') {q : Sph} {r r' : ℝ} (h : 0 ≤ r + r') (h0 : q ∈ e.near r) (h1 : q ∈ e'.near r') : False := by
  cases e <;> cases e'
  · exact he rfl
  · exact N11_4Rdn.not_both h h0 h1
  · exact N11_4Rdn.not_both (by linarith) h1 h0
  · exact he rfl

theorem off_le (hJ : J.OK) (κ : Shape) : (J.box κ).off ≤ J.L := by
  have L0 := hJ.pos
  have ha : (J.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
  have hm : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  cases κ with
  | walk s => exact (mul_le_mul_of_nonneg_right hm L0.le).trans (one_mul _).le
  | redraw => exact (mul_le_mul_of_nonneg_right ha L0.le).trans (one_mul _).le
  | free => exact (mul_le_mul_of_nonneg_right ha L0.le).trans (one_mul _).le

variable {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- **The path misses the levels of the other end.** -/
theorem path_off (E : MidChord.Ends J₀ J₁) (hκ : J₀.allows κ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {q : Sph} (hq : q ∈ x.P.trace)
    (hh : q ∈ closure half) : q ∉ J₁.e.near (x.D₁ - 13 * J₁.L) := by
  intro k
  have hs := E.scale
  have hd : Continuous (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ)))) := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have h1 : dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) q ∈ (x.past J₀ κ).trace := by
    show _ ∈ (x.P.map (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))))).trace
    rw [N30_2Trace.trace_map _ hd]
    exact ⟨q, hq, rfl⟩
  have h2 := front_level E.ok₀ hκ ok.front h1 (dil_cl (Real.exp_pos _) hh)
  rw [N11_4F.near_dil] at h2
  refine ends_apart E.other ?_ h2 k
  have h3 := ok.apart
  have h4 : x.height₁ J₁ κ ≤ x.D₁ + J₁.L := add_le_add le_rfl (off_le E.ok₁ κ)
  have := E.ok₀.pos
  rw [← hs] at h4 ⊢
  linarith

theorem window_sub (x : MidChord) : window J₁ x.D₁ ⊆ J₁.e.near (x.D₁ - 12 * J₁.L) := Subset.rfl

theorem window_cl (hJ : J.OK) (D : ℝ) : closure (window J D) ⊆ J.e.near (D - 13 * J.L) := fun q hq => by
  by_contra k
  exact N11_4Rfl.closure_near hq (N10_8Fin.not_low_high (by have := hJ.pos; linarith) k)

theorem flank_valid (hJ : J.OK) {t : Side} {P : Piece} (h : J.flank κ t = some P) : P.X.B.valid := by
  cases κ with
  | redraw =>
    have h' : (if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none) = some P := h
    by_cases hw : J.e.wallValue (J.p.wall t) ≠ 0
    · rw [ite_eq_left hw] at h'
      obtain rfl := Option.some.inj h'
      exact (hJ.valid.2.1 J.h t hw).1
    · rw [ite_eq_right hw] at h'
      exact absurd h' (by simp)
  | walk s =>
    have h' : (if t = s then none else some J.midPiece) = some P := h
    by_cases hw : t = s
    · rw [ite_eq_left hw] at h'
      exact absurd h' (by simp)
    · rw [ite_eq_right hw] at h'
      obtain rfl := Option.some.inj h'
      exact (hJ.valid.1 J.i).1
  | free => exact absurd (show (none : Option Piece) = some P from h) (by simp)

theorem behind_closed (hJ : J.OK) (κ : Shape) (t : Side) (D : ℝ) : IsClosed (behind J κ t D) := by
  unfold behind
  split
  · next P h =>
    have hP := flank_valid hJ h
    have hd : Continuous (dilation (Real.exp (J.e.sign * (D + P.off)))) := N17_2Rev.continuous_dilation (Real.exp_pos _)
    have hF : IsCompact (P.X.B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1}) := by
      refine IsCompact.image_of_continuousOn ?_ (hP.1.mono fun _ h => h.1)
      exact N11_3Fin.frame_compact.inter_right ((isClosed_eq Complex.continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
    exact ((hF.union isClosed_closure.isCompact).image hd).isClosed
  · exact isClosed_closure.inter isClosed_closure

theorem hull_closed (hJ : J.OK) (κ : Shape) (D : ℝ) : IsClosed (hull J κ D) :=
  isClosed_closure.union (isClosed_iUnion_of_finite fun t => behind_closed hJ κ t D)

theorem end_hull (J : Junction) (κ : Shape) (D : ℝ) : J.e.turn (pt 0) ∈ hull J κ D := Or.inl (subset_closure (N11_4Rfl.end_near _ _))

theorem end_off (e : End) : e.turn (pt 0) ∉ half := by
  cases e
  · exact fun h => real_off 0 (by rw [show realPt 0 = pt 0 by simp [realPt]]; exact h)
  · intro h
    rw [show End.top.turn (pt 0) = exchange (pt 0) from rfl] at h
    refine N17_2Comp.pole_not_mem_half (?_ : pole ∈ half)
    have e : exchange (pt 0) = pole := by simp [exchange, invert, dilation, atInfinity, pole, pt]
    rwa [e] at h

end IGBlueprint.Lib.N11_4Tff
