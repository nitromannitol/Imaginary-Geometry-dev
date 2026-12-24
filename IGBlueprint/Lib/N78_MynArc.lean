import IGBlueprint.Lib.N78_MxtGeo
import IGBlueprint.Lib.N9_4FinMob

/-!
# Node 78.1, `MarkStep`: two paths of an ordered pair have no common arc

`free_run`: each piece of the second path of a pair of ordered lifts has a point off the first one. `no_common`: a path of points of a packed line which is
constant on no interval has a point whose exponential is off the other path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myn
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5Second (pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid Clk exists_clk)

local notation "J" => unitInterval

/-- The path `X` has no piece on `Y`. -/
def Free (X Y : Curve) : Prop := ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ r ∈ Icc s t, X.run r ∉ Y.trace

variable {a b : Passage} {X Y : Curve}

/-- The points of `Y` are at the ends or below its line. -/
theorem on_line (ha : a.lifts Y) {z : ℂ} (hz : z ≠ 0) (h : pt z ∈ Y.trace) : ∃ r, Complex.exp (a.pos r) = z := by
  obtain ⟨φ, ψ, C⟩ := exists_clk ha
  obtain ⟨u, hu, e⟩ := h
  have h1 : ex a (ψ u) = pt z := by rw [← C.run _ (C.mψ hu), C.φψ _ hu, e]
  exact ⟨_, (N77_5FinFst.Len.inner (C.mψ hu) hz h1).2⟩

/-- **The second path of ordered lifts has no piece on the first one.** -/
theorem free_run (h : orderedLifts a b (Y, X)) : Free X Y := by
  intro s t hs hst ht
  obtain ⟨T, -, L⟩ := N77_5Second.triple_of h
  obtain ⟨φ, ψ, C⟩ := exists_clk h.2.1
  have hsJ : s ∈ J := ⟨hs, hst.le.trans ht⟩
  have htJ : t ∈ J := ⟨hs.trans hst.le, ht⟩
  have hlt : ψ s < ψ t := (C.mono.lt_iff_lt (C.mψ hsJ) (C.mψ htJ)).1 (by rw [C.φψ _ hsJ, C.φψ _ htJ]; exact hst)
  obtain ⟨p, q, hp, hpq, hq, h1, h2⟩ := N77_5Second.inner_interval (C.mψ hsJ).1 hlt (C.mψ htJ).2
  obtain ⟨r, hr, hg⟩ := N77_5Second.exists_param T hp hpq hq
  have hrI : r ∈ Ioo (0:ℝ) 1 := ⟨hp.trans_le hr.1, hr.2.trans_lt hq⟩
  have hrJ := Ioo_subset_Icc_self hrI
  refine ⟨φ r, ⟨?_, ?_⟩, fun hm => ?_⟩
  · rw [← C.φψ _ hsJ]; exact C.mono.monotoneOn (C.mψ hsJ) hrJ (h1.le.trans hr.1)
  · rw [← C.φψ _ htJ]; exact C.mono.monotoneOn hrJ (C.mψ htJ) (hr.2.trans h2.le)
  · rw [C.run _ hrJ, ex_mid hrI] at hm
    obtain ⟨u, hu⟩ := on_line h.1 (Complex.exp_ne_zero _) hm
    exact L.2.2.2.1.mapsTo hg (Or.inr ⟨_, ⟨u, rfl⟩, hu⟩)

/-- The same read on a line of `X`. -/
theorem leave (hb : b.lifts X) (F : Free X Y) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : ∃ r ∈ Icc s t, ex b r ∉ Y.trace := by
  obtain ⟨φ, ψ, C⟩ := exists_clk hb
  have hsJ : s ∈ J := ⟨hs, hst.le.trans ht⟩
  have htJ : t ∈ J := ⟨hs.trans hst.le, ht⟩
  obtain ⟨r, hr, h⟩ := F (φ s) (φ t) (C.mφ hsJ).1 (C.mono hsJ htJ hst) (C.mφ htJ).2
  have hrJ : r ∈ J := ⟨(C.mφ hsJ).1.trans hr.1, hr.2.trans (C.mφ htJ).2⟩
  refine ⟨ψ r, ⟨?_, ?_⟩, by rwa [← C.run _ (C.mψ hrJ), C.φψ _ hrJ]⟩
  · exact (C.mono.le_iff_le hsJ (C.mψ hrJ)).1 (by rw [C.φψ _ hrJ]; exact hr.1)
  · exact (C.mono.le_iff_le (C.mψ hrJ) htJ).1 (by rw [C.φψ _ hrJ]; exact hr.2)

/-- **No common arc.** -/
theorem no_common (hb : b.lifts X) (F : Free X Y) {g : ℝ → Sph} {α β : ℝ} (hαβ : α < β) (hg : ContinuousOn g (Ioo α β))
    (hl : ∀ x ∈ Ioo α β, ∃ y ∈ J, g x = pt (lineArc b.pos y)) (hn : ∀ c, ¬ ∀ x ∈ Ioo α β, g x = c)
    (hY : ∀ x ∈ Ioo α β, expPacked (g x) ∈ Y.trace) : False := by
  choose! y hy ey using hl
  have hc : ContinuousOn y (Ioo α β) := by
    have h1 : ContinuousOn (Function.invFunOn (fun t => pt (lineArc b.pos t)) J) ((fun t => pt (lineArc b.pos t)) '' J) :=
      N9_4Fin.inv_cont isCompact_Icc (N77_2Fin.arc_cont (pl hb.1)) (fun _ h => Function.invFunOn_mem h) (fun _ h => Function.invFunOn_eq h)
        fun s hs => by
          have h2 : ∃ t ∈ J, (fun t => pt (lineArc b.pos t)) t = pt (lineArc b.pos s) := ⟨s, hs, rfl⟩
          exact N77_5Second.arc_inj hb.1 (Function.invFunOn_mem h2) hs (Function.invFunOn_eq h2)
    refine (h1.comp hg fun x hx => ⟨y x, hy x hx, (ey x hx).symm⟩).congr fun x hx => ?_
    show y x = Function.invFunOn _ J (g x)
    have h2 : ∃ t ∈ J, (fun t => pt (lineArc b.pos t)) t = g x := ⟨y x, hy x hx, (ey x hx).symm⟩
    exact N77_5Second.arc_inj hb.1 (hy x hx) (Function.invFunOn_mem h2) ((ey x hx).symm.trans (Function.invFunOn_eq h2).symm)
  have h2 : ∃ x₁ ∈ Ioo α β, ∃ x₂ ∈ Ioo α β, y x₁ < y x₂ := by
    by_contra h
    push Not at h
    have hm : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    exact hn (g ((α + β) / 2)) fun x hx => by rw [ey x hx, ey _ hm, le_antisymm (h _ hm _ hx) (h _ hx _ hm)]
  obtain ⟨x₁, h1, x₂, h2, h3⟩ := h2
  obtain ⟨r, hr, h4⟩ := leave hb F (hy x₁ h1).1 h3 (hy x₂ h2).2
  obtain ⟨x, hx, rfl⟩ := isPreconnected_Ioo.intermediate_value h1 h2 hc hr
  exact h4 (by have := hY x hx; rwa [ey x hx] at this)

end IGBlueprint.Lib.N78_Myn
