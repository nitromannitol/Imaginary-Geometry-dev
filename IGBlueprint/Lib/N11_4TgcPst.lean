import IGBlueprint.Lib.N11_4TgcOwn
import IGBlueprint.Lib.N11_4TgdLbl

/-! # The path and the slit miss the flanks after the cut (node 11.4)

`past_clear`: in the half plane the path `P` of a chord misses its flanks after their last visit of the cut, if there is a middle arc (`FarArc`). `slit_clear`: so does the slit of the
alternative chord. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tgm IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Tgd

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {x x₀ : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {t : Side} {s α β r τ σ : ℝ}

/-- **A central arc of a shield misses what comes before the crossing in the tube of the middle.** -/
theorem mid_other (hJ : J.OK) (hM : (J.midK J.i).Nonempty) (h : On J t) {y : Curve} (hy : y ∈ J.edgeK J.h t) {q : Sph} (hqy : q ∈ y.trace) (hc : q ∈ closure half)
    {w : Curve} (hw : (J.A.mid J.i).broad.follows w) : N11_4Rdg.shiftH J q ∉ w.trace := fun k => by
  have hL := hJ.pos
  have hK := (hJ.central.edgeCompact J.h t h).2 y hy
  obtain ⟨x, hx⟩ := hM
  obtain ⟨-, -, m1, -⟩ := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t h x hx y hy
  rcases (N11_4Tge.way_case (hJ.models.midThrough J.i).1 hw k (N11_4Rfl.shift_closure hc)).2 with h3 | ⟨k, hk, h3⟩
  · refine absurd (subset_closure ?_) (disjoint_left.1 hK.2.2.2.1.1 hqy)
    refine N11_4Rdn.near_mono ?_ ((N11_4Rfl.shift_near J q _).1 h3)
    have := (N11_4Rfl.lag_mem hJ).2
    linarith
  · refine absurd hqy (disjoint_left.1 (m1 k (Nat.zero_le _) hk) (subset_closure ?_))
    exact ⟨_, h3, N11_4Rfl.back_shift J q⟩

/-- **The path misses the flanks after the cut.** -/
theorem past_clear (E : MidChord.Ends J₀ J₁) (hfar : J₀.FarArc .redraw) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (T : Times J₀ J₁ x t s α β r τ σ)
    {u : ℝ} (hsu : s ≤ u) (hu : u ≤ 1) (hh : flk J₀ x t u ∈ half) (hP : flk J₀ x t u ∈ x.P.trace) (h15 : flk J₀ x t u ∈ N11_4Tgm.win J₀ x.D₀ 15) : False := by
  have hJ := E.ok₀
  have hM : (J₀.midK J₀.i).Nonempty := by obtain ⟨c, hc, -⟩ := hfar; exact ⟨c, hc⟩
  have hh' : dn J₀ x.D₀ (flk J₀ x t u) ∈ half := (dilP_half (Real.exp_pos _) _).2 hh
  rcases (path_split hJ ok).1 _ hP with k | ⟨p, hp, e⟩
  · exact cr_flank hJ hfar ok hx k t ⟨_, dir_mem J₀ ⟨T.s0.trans hsu, hu⟩, rfl⟩
  · have hq := T.low₀.arc u ⟨hsu, hu⟩ (mem_win.1 h15)
    have h : On J₀ t := fun h => by
      unfold arcQ at hq
      rw [ite_eq_left h] at hq
      exact ray_off t hq.1 hh'
    unfold arcQ at hq
    rw [ite_eq_right h] at hq
    obtain ⟨hc, ⟨y, hy, hqy⟩, -⟩ := hq
    have hf := ok.front.2.2.2.1
    rw [show (J₀.box .redraw).F.outer = (J₀.A.mid J₀.i).broad from (box_data hJ (κ := .redraw) trivial).1.outer] at hf
    refine mid_other hJ hM h hy hqy hc hf ?_
    have : N11_4Rdg.shiftH J₀ (path J₀ x.D₀ (x.c t) u) = p := by
      show N11_4Rdg.shiftH J₀ (dn J₀ x.D₀ (flk J₀ x t u)) = p
      rw [shift_dn, ← e]; exact zm_dil _ _ _
    rw [this, N11_4Rdn.trace_rev']
    exact hp

/-- **The slit misses the trimmed flanks.** -/
theorem slit_clear (E : MidChord.Ends J₀ J₁) (hfar : J₀.FarArc .redraw) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (T : Times J₀ J₁ x t s α β r τ σ)
    {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {R : MidRec → Curve} (C : TrimCompleted J₀ J₁ .redraw phys x₀ R x)
    {u : ℝ} (hu : u ∈ Icc s r) (hh : flk J₀ x t u ∈ half) : flk J₀ x t u ∉ N11_4Tgb.slitSet J₀ .redraw (R (trim J₀ J₁ .redraw x)) x := by
  rintro ⟨p, hp | hp, e⟩
  · refine disjoint_left.1 C.offFlanks ⟨⟨p, hp, e⟩, hh⟩ (mem_iUnion.2 ⟨t, ?_⟩)
    rw [(T.trimmed E hx).1]; exact ⟨u, hu, rfl⟩
  · exact cr_flank E.ok₀ hfar ok hx ⟨p, hp, e⟩ t ⟨_, dir_mem J₀ ⟨T.s0.trans hu.1, hu.2.trans T.r1⟩, rfl⟩

end IGBlueprint.Lib.N11_4Tgc
