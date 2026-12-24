import IGBlueprint.Lib.N11_4TgfTim
import IGBlueprint.Lib.N11_4TtpLbl

/-! # Node 11.4, `ExitStep`: the flanks

* `flank_end`: the arc `arcB` of a flank comes to the level `-20L` of the shields, `top J` in base coordinates, at its end only.
* `tip_flank`: the end of the path lies on neither flank. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga IGBlueprint.Lib.N11_4Tgf

local notation "I" => unitInterval

variable {J : Junction}

/-! ## The clock of a tail -/

/-- What follows the last visit of `Z` is a later piece. -/
theorem tail_piece {F : ℝ → Sph} (hF : ContinuousOn F I) {Z : Set Sph} (hZ : IsClosed Z) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    ∃ s ∈ Icc a b, tailOf Z (seg F a b) = seg F s b := by
  obtain ⟨x, hx, -, -, h⟩ := seg_through hF hb ha hZ
  have hs : b + (a - b) * x ∈ Icc a b := ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  refine ⟨_, hs, ?_⟩
  unfold tailOf
  rw [seg_rev hF ha hb, h, seg_rev hF hb ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩]

/-! ## Where the arc of a flank ends -/

/-- The near part of a flank: up to the first visit of the level `-20L` of the shields. -/
theorem flank_clock (hJ : J.OK) (t : Side) {D : ℝ} {c : Curve} (hc : halfChord c) (sc : c.Simple) (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) :
    ∃ τ ∈ I, J.nearArc (J.deep D) c = seg (path J D c) 0 τ ∧ ∀ u ∈ Ico 0 τ, path J D c u ∈ lev J 20 := by
  obtain ⟨s, τ, hs, hsτ, hτ, hr, ht, -⟩ := times_of hJ t hc sc hf
  exact ⟨τ, ⟨hs.trans hsτ.le, hτ⟩, near_eq ⟨hs.trans hsτ.le, hτ⟩ hr ht, hr⟩

/-- The level at which the arcs of the flanks end, in base coordinates. -/
def top (J : Junction) : ℝ := ((max J.a J.b : ℕ) : ℝ) * J.L - 20 * J.L

/-- **The arc of a flank comes to the level `top` at its end only.** -/
theorem flank_end (hJ : J.OK) {k : Key} (hk : Fits J .redraw k) (t : Side) {r : ℝ} (hr : r ∈ I) (h : (arcB J .redraw k t).run r ∉ J.e.near (top J)) :
    (arcB J .redraw k t).run r = (arcB J .redraw k t).run 1 := by
  obtain ⟨c, D, hc, sc, hf, e⟩ := hk.2 t
  obtain ⟨τ, hτ, e1, hl⟩ := flank_clock hJ t hc sc hf
  have hF := base_cont (J := J) D c
  obtain ⟨s, hs, e2⟩ := tail_piece hF (cutOf_closed hJ t 0) I0 hτ hτ.1
  obtain ⟨s', hs', e3⟩ := tail_piece hF (Z := backN J .redraw) isClosed_closure ⟨hs.1, hs.2.trans hτ.2⟩ hτ hs.2
  have e4 : arcB J .redraw k t = seg (base J D c) s' τ := by
    unfold arcB cutB
    rw [flankB_seg I0 hτ (e.trans e1), e2, e3]
  have h0 : 0 ≤ s' := hs.1.trans hs'.1
  have ef : (arcB J .redraw k t).run 1 = base J D c τ := by rw [e4]; exact (seg_ends hF ⟨h0, hs'.2.trans hτ.2⟩ hτ).2
  have hm : (arcB J .redraw k t).run r ∈ (seg (base J D c) s' τ).trace := e4 ▸ ⟨r, hr, rfl⟩
  obtain ⟨u, hu, eu⟩ := (seg_mem hF ⟨h0, hs'.2.trans hτ.2⟩ hτ hs'.2).1 hm
  rcases hu.2.lt_or_eq with h1 | rfl
  · refine absurd ?_ h
    rw [← eu]
    have k1 : c.run (dir J u) ∈ J.e.near (-(20 * J.L) + J.deep D) := (dn_near _ _ _ _).1 (hl u ⟨h0.trans hu.1, h1⟩)
    refine (zm_near _ _ _ _).2 (near_mono (le_of_eq ?_) k1)
    unfold top Junction.deep; ring
  · rw [ef, eu]

/-! ## The tip -/

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The central arcs of a shield miss the box of the middle. -/
theorem arcQ_box (hJ : J.OK) (hm : (J.midK J.i).Nonempty) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) {p : Sph}
    (hp : N11_4Rdg.shiftH J p ∈ (J.mid J.i).box.area) : p ∉ arcQ J t := by
  intro k
  unfold arcQ at k
  rw [ite_eq_right h] at k
  obtain ⟨-, ⟨y, hy, hpy⟩, -⟩ := k
  obtain ⟨m, hm⟩ := hm
  obtain ⟨-, -, -, -, -, h6⟩ := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t h m hm y hy
  rw [(hJ.models.midBox J.i).box] at hp
  refine disjoint_left.1 h6 hpy ⟨_, hp, ?_⟩
  rw [N11_4Rfl.dil_shift, show (J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L + N11_4Rfl.lag J = 0 by unfold N11_4Rfl.lag; ring, N11_4Rfl.dil_zero]

/-- **The end of the path lies on neither flank.** -/
theorem tip_flank (hJ : J₀.OK) (hm : (J₀.midK J₀.i).Nonempty) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (t : Side) : x.P.finish ∉ (x.c t).trace := by
  have hw := (N11_4Ttp.tip_path hJ (κ := .redraw) trivial ok.front).1
  obtain ⟨hh, hn⟩ := N11_4Ttp.tip_box hJ (κ := .redraw) trivial hw
  by_cases h : J₀.e.wallValue (J₀.p.wall t) = 0
  · exact N11_4Ttp.wall_off hJ (flank_none h ▸ ok.flanks₀ t) hh hn
  · intro hno
    have hG : ∀ t, J₀.e.wallValue (J₀.p.wall t) ≠ 0 → Go J₀ t ∧ (J₀.edgeK J₀.h t).Nonempty := fun t ht =>
      ⟨(use_go hJ ht (hx t).1 (hx t).2 (ok.flanks₀ t)).1, (use_go hJ ht (hx t).1 (hx t).2 (ok.flanks₀ t)).2.1⟩
    refine arcQ_box hJ hm h ?_ (N11_4Ttp.shield_arc hJ hG (hx t).1 (hx t).2 (ok.flanks₀ t) hw hno)
    rw [shift_dn]
    obtain ⟨w, hw, e⟩ := hw
    exact e ▸ ⟨w, hw.1, rfl⟩

end IGBlueprint.Lib.N11_4Tgi
