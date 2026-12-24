import IGBlueprint.Lib.N11_4TgmClk
import IGBlueprint.Lib.N11_4TgfTim
import IGBlueprint.Lib.N11_4Tgf
import IGBlueprint.Lib.N11_4RdpMch
import IGBlueprint.Lib.N11_4SideMatch

/-! # What the key of a middle chord fixes of its trimmed flanks (node 11.4)

* `exists_times`: the trimmed flank is the piece of the flank between the last visit of the cut at the first end and the first visit of the cut at the other end;
  what lies after it is near the other end;
* `trim_same`: two chords with the same key have the same trimmed flanks in `J₀.e.near (deep - 6L)`;
* `trim_out`: outside the levels `5L` of the two ends a flank is its trimmed part;
* `match_key`: the flanks match in order in `J₀.e.near (deep - 6L)`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Tfa
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tgm IGBlueprint.Lib.N11_4Tgf

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {t : Side} {D : ℝ} {c c' : Curve}

/-- The levels of the path of a flank, in the strip. -/
theorem lev_run (J : Junction) (D a : ℝ) (c : Curve) (u : ℝ) : path J D c u ∈ lev J a ↔ c.run (N11_4Tfa.dir J u) ∈ J.e.near (J.deep D - a * J.L) := by
  rw [← up_path J D c, up_near, show J.deep D - a * J.L - J.deep D = -(a * J.L) by ring]
  rfl

theorem dir_flip (h : J₀.e ≠ J₁.e) (u : ℝ) : N11_4Tfa.dir J₀ u = N11_4Tfa.dir J₁ (1 - u) := by
  unfold N11_4Tfa.dir
  cases h0 : J₀.e <;> cases h1 : J₁.e <;> simp_all

/-- The trimmed flank as a set of times. -/
theorem trim_times {e' : End} (he : J.e ≠ e') {g : PairOfCuts} (hc : c.Simple) (h0 : ∀ e, IsClosed (g e)) {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hr : r ≤ 1)
    (vs : c.run (N11_4Tfa.dir J s) ∈ g J.e) (os : ∀ u ∈ I, s < u → c.run (N11_4Tfa.dir J u) ∉ g J.e)
    (vr : c.run (N11_4Tfa.dir J r) ∈ g e') (or : ∀ u ∈ I, u < r → c.run (N11_4Tfa.dir J u) ∉ g e') :
    (c.betweenCuts g).trace = (fun u => c.run (N11_4Tfa.dir J u)) '' Icc s r := by
  have hsI : s ∈ I := ⟨hs, hsr.le.trans hr⟩
  have hrI : r ∈ I := ⟨hs.trans hsr.le, hr⟩
  have hcc := N11_3Fin.run_cont c
  have flip_mem : ∀ {u : ℝ}, u ∈ I → 1 - u ∈ I := fun hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  unfold N11_4Tfa.dir at *
  generalize J.e = e at *
  cases e <;> cases e'
  · exact absurd rfl he
  · simp only [ite_true] at vs os vr or ⊢
    rw [between_times hc (h0 _) (h0 _) hsI hrI vs os vr or]
    ext p; exact seg_mem hcc hsI hrI hsr.le
  · have hn : ¬ (End.top = End.bottom) := by decide
    simp only [hn, ite_false] at vs os vr or ⊢
    have e1 := between_times hc (h0 .bottom) (h0 .top) (flip_mem hrI) (flip_mem hsI) vr
      (fun u hu hh => by have := or (1 - u) (flip_mem hu) (by linarith); rwa [sub_sub_cancel] at this) vs
      (fun u hu hh => by have := os (1 - u) (flip_mem hu) (by linarith); rwa [sub_sub_cancel] at this)
    rw [e1]
    ext p
    refine (seg_mem hcc (flip_mem hrI) (flip_mem hsI) (by linarith)).trans ?_
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp only [sub_sub_cancel]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
  · exact absurd rfl he

variable {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x y : MidChord}

/-- **The times of a trimmed flank.** -/
theorem exists_times (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (t : Side) :
    ∃ s α τ r, Low J₀ t x.D₀ (x.c t) s α τ ∧ τ ≤ r ∧ r ≤ 1 ∧
      ((trim J₀ J₁ .redraw x).2.1 t).trace = (fun u => (x.c t).run (N11_4Tfa.dir J₀ u)) '' Icc s r ∧
      ∀ u ∈ I, r < u → (x.c t).run (N11_4Tfa.dir J₀ u) ∈ J₁.e.near (J₁.deep x.D₁ - 5 * J₁.L) := by
  obtain ⟨s, α, τ, l⟩ := exists_low (t := t) E.ok₀ (hx t).1 (hx t).2 (ok.flanks₀ t)
  obtain ⟨s', α', τ', l'⟩ := exists_low (t := t) E.ok₁ (hx t).1 (hx t).2 (ok.flanks₁ t)
  obtain ⟨r, hτr, hr1, vr, or⟩ := far_cut E.ok₀ E.ok₁ E.other E.scale t (hx t).1 (hx t).2 (ok.flanks₁ t) ok.apart l.reach
  have g0 : N11_4Tgf.cuts J₀ J₁ t x J₀.e = cutOf J₀ .redraw t x.D₀ := ite_eq_left rfl
  have g1 : N11_4Tgf.cuts J₀ J₁ t x J₁.e = cutOf J₁ .redraw t x.D₁ := ite_eq_right E.other.symm
  have gc : ∀ e, IsClosed (N11_4Tgf.cuts J₀ J₁ t x e) := fun e => by
    unfold N11_4Tgf.cuts
    by_cases h : e = J₀.e
    · rw [ite_eq_left h]; exact cutOf_closed E.ok₀ t _
    · rw [ite_eq_right h]; exact cutOf_closed E.ok₁ t _
  refine ⟨s, α, τ, r, l, hτr, hr1, ?_, fun u hu hru => ?_⟩
  · rw [trim_flank]
    exact trim_times E.other (hx t).2 gc l.s0 (l.sτ.trans_le hτr) hr1 (by rw [g0]; exact l.cut) (by rw [g0]; exact l.after)
      (by rw [g1]; exact vr) (by rw [g1]; exact or)
  · have rI : r ∈ I := ⟨l.τ0.le.trans hτr, hr1⟩
    have h1 : 1 - r ≤ s' := by
      by_contra k
      refine l'.after (1 - r) ⟨by linarith [rI.2], by linarith [rI.1]⟩ (not_le.1 k) ?_
      rw [← dir_flip E.other]; exact vr
    rw [dir_flip E.other]
    exact (lev_run J₁ x.D₁ 5 (x.c t) (1 - u)).1 (l'.near _ ⟨by linarith [hu.2], by linarith⟩)

/-- **Outside the levels `5L` a flank is its trimmed part.** -/
theorem trim_out (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (t : Side) {p : Sph} (hp : p ∈ (x.c t).trace)
    (h0 : p ∉ J₀.e.near (J₀.deep x.D₀ - 5 * J₀.L)) (h1 : p ∉ J₁.e.near (J₁.deep x.D₁ - 5 * J₁.L)) : p ∈ ((trim J₀ J₁ .redraw x).2.1 t).trace := by
  obtain ⟨s, α, τ, r, l, -, -, e, far⟩ := exists_times E ok hx t
  obtain ⟨u, hu, rfl⟩ := (trace_path J₀ (x.c t)).1 hp
  rw [e]
  refine ⟨u, ⟨le_of_not_gt fun k => h0 ?_, le_of_not_gt fun k => h1 (far u hu k)⟩, rfl⟩
  exact (lev_run J₀ x.D₀ 5 (x.c t) u).1 (l.near u ⟨hu.1, k.le⟩)

theorem key_parts (e : x.key J₀ J₁ .redraw = y.key J₀ J₁ .redraw) : x.D₀ = y.D₀ ∧ x.D₁ = y.D₁ ∧ x.cross J₀ .redraw = y.cross J₀ .redraw ∧
    ∀ t, J₀.nearArc (J₀.deep x.D₀) (x.c t) = J₀.nearArc (J₀.deep x.D₀) (y.c t) := by
  have h1 : x.D₀ = y.D₀ := congrArg (fun k => k.1.1) e
  refine ⟨h1, congrArg (fun k => k.1.2) e, congrArg (fun k => k.2.1.2) e, fun t => ?_⟩
  have h2 : J₀.nearArc (J₀.deep x.D₀) (x.c t) = J₀.nearArc (J₀.deep y.D₀) (y.c t) := congrArg (fun k => k.2.1.1 t) e
  rwa [← h1] at h2

/-- **The trimmed flanks of two chords with the same key agree near the first end.** -/
theorem trim_same (E : MidChord.Ends J₀ J₁) (ox : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (oy : y.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (hy : HalfFlanks y)
    (e : x.key J₀ J₁ .redraw = y.key J₀ J₁ .redraw) (t : Side) {p : Sph} (hp : p ∈ ((trim J₀ J₁ .redraw x).2.1 t).trace)
    (h : p ∈ J₀.e.near (J₀.deep x.D₀ - 6 * J₀.L)) : p ∈ ((trim J₀ J₁ .redraw y).2.1 t).trace := by
  obtain ⟨k0, -, -, k3⟩ := key_parts e
  obtain ⟨s, α, τ, r, l, hr, hr1, e1, -⟩ := exists_times E ox hx t
  obtain ⟨s', α', τ', r', l', hr', hr1', e2, -⟩ := exists_times E oy hy t
  rw [← k0] at l'
  obtain ⟨φ, C, P, φs, -⟩ := clocks (hx t).2 (hy t).2 l l' (k3 t)
  rw [e1] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  have uα : u < α := lt_of_not_ge fun k => l.late u ⟨k, hu.2.trans hr1⟩ ((lev_run J₀ x.D₀ 6 (x.c t) u).2 h)
  have uτ : u ∈ Icc 0 τ := ⟨l.s0.trans hu.1, (uα.trans l.ατ).le⟩
  rw [e2]
  refine ⟨φ u, ⟨φs ▸ C.mono.monotoneOn ⟨l.s0, l.sτ.le⟩ uτ hu.1, (C.maps uτ).2.trans hr'⟩, ?_⟩
  show (y.c t).run (N11_4Tfa.dir J₀ (φ u)) = (x.c t).run (N11_4Tfa.dir J₀ u)
  rw [← up_path J₀ x.D₀ (y.c t), ← up_path J₀ x.D₀ (x.c t), P u uτ]

end IGBlueprint.Lib.N11_4Tgc
