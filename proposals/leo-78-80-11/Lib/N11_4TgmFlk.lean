import IGBlueprint.Lib.N11_4TgmClk
import IGBlueprint.Lib.N11_4TgmLan
import IGBlueprint.Lib.N11_4TgjPth

/-! # Node 11.4, `TrimLaneStep`: the two flanks of a chord between the two ends

`flk J₀ x t u`: the flank of the chord `x` on the side `t`, on the clock from the first end. `win J D a`: the window up to the level `a L` of the end of `J`, in the strip.
`Times`: the times `s < α < β < r` of a flank. `exists_times`, and what they give for the windows (`late`, `early`), for the two sides (`cross`) and for the trimmed flank. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa

local notation "I" => unitInterval

/-- The window up to the level `a L`. -/
def win (J : Junction) (D a : ℝ) : Set Sph := J.e.near (-(a * J.L) + J.deep D)

theorem mem_win {J : Junction} {D a : ℝ} {p : Sph} : p ∈ win J D a ↔ dn J D p ∈ lev J a := (dn_near J D _ p).symm

theorem win_mono {J : Junction} (hL : 0 < J.L) {D a b : ℝ} (h : a ≤ b) : win J D a ⊆ win J D b := fun _ hp => mem_win.2 (lev_mono hL h (mem_win.1 hp))

theorem win_open (J : Junction) (D a : ℝ) : IsOpen (win J D a) := N11_4F.isOpen_endNear _ _

/-- The flank on the clock from the end of `J₀`. -/
def flk (J₀ : Junction) (x : MidChord) (t : Side) (u : ℝ) : Sph := (x.c t).run (N11_4Tfa.dir J₀ u)

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem dir_flip (he : J₀.e ≠ J₁.e) (u : ℝ) : N11_4Tfa.dir J₁ (1 - u) = N11_4Tfa.dir J₀ u := by
  unfold N11_4Tfa.dir
  cases h : J₀.e <;> cases h' : J₁.e <;> simp_all

/-- The cuts of the trimmed flank. -/
def cutsOf (J₀ J₁ : Junction) (t : Side) (x : MidChord) : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ .redraw t x.D₀ else cutOf J₁ .redraw t x.D₁

/-- The times of one flank. -/
structure Times (J₀ J₁ : Junction) (x : MidChord) (t : Side) (s α β r τ σ : ℝ) : Prop where
  low₀ : Low J₀ t x.D₀ (x.c t) s α τ
  low₁ : Low J₁ t x.D₁ (x.c t) (1 - r) (1 - β) σ
  αβ : α < β

/-- The two windows do not meet. -/
theorem win_disj (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {a b : ℝ} (h : a + b ≤ 40) : Disjoint (win J₀ x.D₀ a) (win J₁ x.D₁ b) := by
  refine disjoint_left.2 fun p h0 h1 => N11_4Tff.ends_apart E.other ?_ h0 h1
  have a0 := height_le E.ok₀ x.D₀
  have a1 := height_le E.ok₁ x.D₁
  have ap : 40 * J₀.L ≤ (x.D₀ + (J₀.box .redraw).off) + (x.D₁ + (J₁.box .redraw).off) := ok.apart
  have hL := E.ok₀.pos
  rw [← E.scale]
  nlinarith

theorem level_next {J : Junction} (hL : 0 < J.L) {a b : ℝ} (h : a < b) {p : Sph} (hp : p ∈ extendedLevel J.e (-(a * J.L))) : p ∈ lev J b := by
  have h1 := (mem_level J).1 hp
  exact (mem_lev J).2 ⟨h1.1, h1.2 ▸ Real.exp_lt_exp.2 (by nlinarith)⟩

theorem Low.to_α {J : Junction} {t : Side} {D : ℝ} {c : Curve} {s α τ : ℝ} (h : Low J t D c s α τ) {u : ℝ} (hu : u ∈ Icc 0 α) : path J D c u ∈ lev J 11 := by
  rcases hu.2.eq_or_lt with k | k
  · rw [k]; exact level_next h.pos (by norm_num) h.top
  · exact lev_mono h.pos (by norm_num) (h.rise u ⟨hu.1, k⟩)

theorem exists_times (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (t : Side) :
    ∃ s α β r τ σ, Times J₀ J₁ x t s α β r τ σ := by
  obtain ⟨s, α, τ, h⟩ := exists_low E.ok₀ (hx t).1 (hx t).2 (ok.flanks₀ t)
  obtain ⟨s', α', τ', h'⟩ := exists_low E.ok₁ (hx t).1 (hx t).2 (ok.flanks₁ t)
  refine ⟨s, α, 1 - α', 1 - s', τ, τ', h, by rw [sub_sub_cancel, sub_sub_cancel]; exact h', ?_⟩
  by_contra k
  have h1 := h.to_α (u := 1 - α') ⟨by linarith [h'.αI.2], not_lt.1 k⟩
  have h2 := h'.to_α (u := α') ⟨h'.α0.le, le_rfl⟩
  refine disjoint_left.1 (win_disj E ok (by norm_num : (11 : ℝ) + 11 ≤ 40)) (mem_win.2 h1) (mem_win.2 ?_)
  have := dir_flip E.other (1 - α')
  rw [sub_sub_cancel] at this
  have h3 : (x.c t).run (N11_4Tfa.dir J₀ (1 - α')) = (x.c t).run (N11_4Tfa.dir J₁ α') := congrArg _ this.symm
  show dn J₁ x.D₁ ((x.c t).run (N11_4Tfa.dir J₀ (1 - α'))) ∈ lev J₁ 11
  rw [h3]; exact h2

namespace Times
variable {t t' : Side} {s α β r τ σ s' α' β' r' τ' σ' : ℝ} (T : Times J₀ J₁ x t s α β r τ σ)
include T

theorem s0 : 0 ≤ s := T.low₀.s0
theorem sα : s < α := T.low₀.sα
theorem βr : β < r := by linarith [T.low₁.sα]
theorem r1 : r ≤ 1 := by linarith [T.low₁.s0]
theorem rI : r ∈ I := ⟨by linarith [T.s0, T.sα, T.αβ, T.βr], T.r1⟩
theorem βI : β ∈ I := ⟨by linarith [T.s0, T.sα, T.αβ], by linarith [T.βr, T.r1]⟩

theorem late {u : ℝ} (hu : u ∈ Icc α 1) : flk J₀ x t u ∉ win J₀ x.D₀ 6 := fun k => T.low₀.late u hu (mem_win.1 k)

theorem flk₁ (E : MidChord.Ends J₀ J₁) (u : ℝ) : path J₁ x.D₁ (x.c t) (1 - u) = dn J₁ x.D₁ (flk J₀ x t u) := by
  have _ := T
  show dn J₁ x.D₁ ((x.c t).run (N11_4Tfa.dir J₁ (1 - u))) = _
  rw [dir_flip E.other]; rfl

theorem early (E : MidChord.Ends J₀ J₁) {u : ℝ} (hu : u ∈ Icc 0 β) : flk J₀ x t u ∉ win J₁ x.D₁ 6 := fun k =>
  T.low₁.late (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by rw [T.flk₁ E]; exact mem_win.1 k)

/-- The two sides do not meet near the first end. -/
theorem cross (hJ : J₀.OK) (T' : Times J₀ J₁ x t' s' α' β' r' τ' σ') (h : t ≠ t') {u v : ℝ} (hu : u ∈ Icc α 1) (hv : v ∈ Icc 0 α') : flk J₀ x t u ≠ flk J₀ x t' v := by
  intro e
  have hL := hJ.pos
  have e' : path J₀ x.D₀ (x.c t) u = path J₀ x.D₀ (x.c t') v := congrArg (dn J₀ x.D₀) e
  have h1 := T'.low₀.to_α hv
  have hs : s' ≤ v := le_of_not_gt fun k => T.low₀.late u hu (by rw [e']; exact lev_mono hL (by norm_num) (T'.low₀.near v ⟨hv.1, k.le⟩))
  have q1 := T'.low₀.arc v ⟨hs, hv.2.trans T'.low₀.αI.2⟩ (lev_mono hL (by norm_num) h1)
  have q2 := T.low₀.arc u ⟨T.sα.le.trans hu.1, hu.2⟩ (by rw [e']; exact lev_mono hL (by norm_num) h1)
  rw [e'] at q2
  exact disjoint_left.1 (arcQ_disj hJ h) q2 q1

/-- **The trimmed flank** is the piece between the last visit of the first cut and the first visit of the other. -/
theorem trimmed (E : MidChord.Ends J₀ J₁) (hx : HalfFlanks x) :
    ((trim J₀ J₁ .redraw x).2.1 t).trace = flk J₀ x t '' Icc s r ∧ cutPoint J₀.e ((trim J₀ J₁ .redraw x).2.1 t) = flk J₀ x t s ∧
      cutPoint J₁.e ((trim J₀ J₁ .redraw x).2.1 t) = flk J₀ x t r := by
  have hs := T.low₀.cut
  have hs' := T.low₀.after
  have hr := T.low₁.cut
  have hr' := T.low₁.after
  have sI := T.low₀.sI
  have rI := T.rI
  have sr : s ≤ r := by linarith [T.sα, T.αβ, T.βr]
  have c0 := cutOf_closed E.ok₀ t x.D₀
  have c1 := cutOf_closed E.ok₁ t x.D₁
  have sc := (hx t).2
  have hc := N11_3Fin.run_cont (x.c t)
  have ho := E.other
  rw [dir_flip ho] at hr
  have hr2 : ∀ u ∈ I, u < r → (x.c t).run (N11_4Tfa.dir J₀ u) ∉ cutOf J₁ .redraw t x.D₁ := fun u hu h => by
    rw [← dir_flip ho]; exact hr' (1 - u) (flip_mem hu) (by linarith)
  have hg : (trim J₀ J₁ .redraw x).2.1 t = (x.c t).betweenCuts (cutsOf J₀ J₁ t x) := rfl
  rw [hg]
  have g0 : cutsOf J₀ J₁ t x J₀.e = cutOf J₀ .redraw t x.D₀ := ite_eq_left rfl
  have g1 : cutsOf J₀ J₁ t x J₁.e = cutOf J₁ .redraw t x.D₁ := ite_eq_right ho.symm
  rw [← g0] at hs hs' c0
  rw [← g1] at hr hr2 c1
  generalize cutsOf J₀ J₁ t x = g at *
  unfold flk
  unfold N11_4Tfa.dir at *
  generalize J₀.e = e at *
  generalize J₁.e = e' at *
  cases e <;> cases e'
  · exact absurd rfl ho
  · simp only [ite_true] at hs hs' hr hr2 ⊢
    rw [between_times sc c0 c1 sI rI hs hs' hr hr2]
    refine ⟨Set.ext fun p => (seg_mem hc sI rI sr).trans Iff.rfl, ?_, ?_⟩
    · exact (seg_ends hc sI rI).1
    · exact (seg_ends hc sI rI).2
  · have hn : ¬ (End.top = End.bottom) := by decide
    simp only [hn, ite_false] at hs hs' hr hr2 ⊢
    rw [between_times sc c1 c0 (flip_mem rI) (flip_mem sI) hr (fun u hu hh => ?_) hs (fun u hu hh => ?_)]
    · refine ⟨Set.ext fun p => (seg_mem hc (flip_mem rI) (flip_mem sI) (by linarith)).trans ⟨?_, ?_⟩, ?_, ?_⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by show (x.c t).run (1 - (1 - u)) = _; rw [sub_sub_cancel]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
      · exact (seg_ends hc (flip_mem rI) (flip_mem sI)).2
      · exact (seg_ends hc (flip_mem rI) (flip_mem sI)).1
    · have := hr2 (1 - u) (flip_mem hu) (by linarith)
      rwa [sub_sub_cancel] at this
    · have := hs' (1 - u) (flip_mem hu) (by linarith)
      rwa [sub_sub_cancel] at this
  · exact absurd rfl ho

end Times

theorem flk_cont (J₀ : Junction) (x : MidChord) (t : Side) : ContinuousOn (flk J₀ x t) I :=
  (N11_3Fin.run_cont (x.c t)).comp (by unfold N11_4Tfa.dir; split_ifs <;> fun_prop) fun _ hu => dir_mem J₀ hu

theorem flk_inj (J₀ : Junction) (hx : HalfFlanks x) (t : Side) : InjOn (flk J₀ x t) I := fun u hu v hv e => by
  have := (hx t).2 (dir_mem J₀ hu) (dir_mem J₀ hv) e
  rw [← dir_dir (J := J₀) u, this, dir_dir]

theorem flk_half (J₀ : Junction) (hx : HalfFlanks x) (t : Side) : MapsTo (flk J₀ x t) I (closure half) := fun u hu => by
  have h := pth_half J₀.e (J₀.deep x.D₀) (hx t).1 u hu
  have h1 : dn J₀ x.D₀ (flk J₀ x t u) ∈ closure half := h
  rw [← up_dn J₀ x.D₀ (flk J₀ x t u)]
  exact map_mem_closure (N17_2Rev.continuous_dilation (Real.exp_pos _)) h1 fun q hq => (dilP_half (Real.exp_pos _) q).2 hq

end IGBlueprint.Lib.N11_4Tgm
