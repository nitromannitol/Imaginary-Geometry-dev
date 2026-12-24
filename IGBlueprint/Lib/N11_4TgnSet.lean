import IGBlueprint.Lib.N11_4TgnArc
import IGBlueprint.Lib.N11_4TgnAsm
import IGBlueprint.Lib.N11_4TgmSlt
import IGBlueprint.Lib.N11_4TgdLbl

/-! # Node 11.4, the banks of the alternative chord: the sets which are cut out

`setsStep : TrimSetsStep .redraw`, from the levels of the flanks (`N11_4Tgm.Times`), the slit (`N11_4Tgm.slit_facts`) and the closings (`closing_clo`, `closing_arcy`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tgm

local notation "I" => unitInterval

theorem dil_ray {a : ℝ} (ha : 0 < a) {t : Side} {p : Sph} (h : p ∈ closure t.physicalRay) : dilation a p ∈ closure t.physicalRay := by
  refine map_mem_closure (N17_2Rev.continuous_dilation ha) h ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨a * y, ?_, by show pt ((a * y : ℝ) : ℂ) = pt ((a : ℂ) * (y : ℂ)); rw [Complex.ofReal_mul]⟩
  have : 0 < t.sign * y := hy
  show 0 < t.sign * (a * y)
  nlinarith

/-- A wall flank is cut on the wall, at the height of the shields. -/
theorem wall_foot {J : Junction} {t : Side} {D : ℝ} {c : Curve} {s α τ : ℝ} (T : Low J t D c s α τ) (h : J.e.wallValue (J.p.wall t) = 0) :
    c.run (N11_4Tfa.dir J s) ∈ closure t.physicalRay ∩ J.e.near (J.deep D - J.L) := by
  have hL := T.pos
  constructor
  · have h1 : dn J D (c.run (N11_4Tfa.dir J s)) ∈ closure t.physicalRay := T.wall h s ⟨T.s0, T.sτ.le⟩
    rw [← up_dn J D (c.run (N11_4Tfa.dir J s))]
    exact dil_ray (Real.exp_pos _) h1
  · have h1 := T.cut
    unfold cutOf at h1
    rw [flank_none h] at h1
    have h2 := (level_zero (J := J) _).1 ((level_deep hL).1 h1)
    have h3 : c.run (N11_4Tfa.dir J s) ∈ N11_4Tgm.win J D 1 := by
      refine mem_win.2 ((mem_lev J).2 ⟨h2.1, ?_⟩)
      rw [h2.2, one_mul]; exact Real.one_lt_exp_iff.2 hL
    unfold N11_4Tgm.win at h3
    rwa [show -(1 * J.L) + J.deep D = J.deep D - J.L by ring] at h3

/-- **The sets which are cut out.** -/
theorem setsStep : TrimSetsStep .redraw := by
  intro J₀ J₁ E hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ x₀ x ok₀ hx₀ ok hx phys R C
  have S := slit_facts E ok C.fit C.near
  have L₀ := E.ok₀.pos
  have L₁ := E.ok₁.pos
  choose s α β r τ σ T using exists_times E ok hx
  set c : Side → Curve := (trim J₀ J₁ .redraw x).2.1 with hc
  set g : Sph := J₁.e.turn (pt 0) with hg
  set j : Sph := J₁.e.turn pole with hj
  have ej : j = J₀.e.turn (pt 0) := turn_other E.other
  have tr := fun t => (T t).trimmed E hx
  have F0 : ∀ t, flk J₀ x t 0 = j := fun t => (frm_zero (J := J₀) (hx t).1).trans ej.symm
  have F1 : ∀ t, flk J₀ x t 1 = g := fun t => by
    have h := frm_zero (J := J₁) (hx t).1
    unfold frm at h
    rw [show (0 : ℝ) = 1 - 1 by ring, dir_flip E.other] at h
    exact h
  have inj := fun t => flk_inj J₀ hx t
  have cut₁ : ∀ t, (x.c t).run (N11_4Tfa.dir J₁ (1 - r t)) = flk J₀ x t (r t) := fun t => by rw [dir_flip E.other]; rfl
  have r1 : ∀ t, r t < 1 := fun t => (T t).r1.lt_of_ne fun k => by
    have h := (T t).low₁.cut
    rw [cut₁, k, F1] at h
    exact N11_4Tgd.end_cut E.ok₁ t x.D₁ h
  have g₁ : ∀ a, g ∈ N11_4Tgm.win J₁ x.D₁ a := fun a => N11_4Rfl.end_near _ _
  have g₀ : ∀ a, a ≤ 40 → g ∉ N11_4Tgm.win J₀ x.D₀ a := fun a ha h => disjoint_left.1 (win_disj E ok (a := a) (b := 0) (by linarith)) h (g₁ 0)
  have j₀ : ∀ a, j ∈ N11_4Tgm.win J₀ x.D₀ a := fun a => by rw [ej]; exact N11_4Rfl.end_near _ _
  have j₁ : ∀ a, a ≤ 40 → j ∉ N11_4Tgm.win J₁ x.D₁ a := fun a ha h => disjoint_left.1 (win_disj E ok (a := 0) (b := a) (by linarith)) (j₀ 0) h
  have w1 : ∀ (J : Junction) (D : ℝ), J.e.near (J.deep D - J.L) = N11_4Tgm.win J D 1 := fun J D => by unfold N11_4Tgm.win; congr 1; ring
  -- the late part
  have late : ∀ t, lateSet J₀ x.D₀ (x.c t) (c t) = flk J₀ x t '' Ioc (α t) (r t) := fun t => by
    unfold lateSet
    rw [low_piece (T t).low₀, (tr t).1]
    ext p
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, k⟩
      exact ⟨u, ⟨not_le.1 fun h => k ⟨u, ⟨(T t).s0.trans hu.1, h⟩, rfl⟩, hu.2⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, ⟨(T t).sα.le.trans hu.1.le, hu.2⟩, rfl⟩, ?_⟩
      rintro ⟨v, hv, e⟩
      have := inj t ⟨hv.1, hv.2.trans (T t).low₀.αI.2⟩ ⟨(T t).low₀.α0.le.trans hu.1.le, hu.2.trans (T t).r1⟩ e
      linarith [hv.2, hu.1]
  have lsub : ∀ t, Ioc (α t) (r t) ⊆ I := fun t u hu => ⟨(T t).low₀.α0.le.trans hu.1.le, hu.2.trans (T t).r1⟩
  have cont := fun t => flk_cont J₀ x t
  have Al : ∀ t, Arcy (lateSet J₀ x.D₀ (x.c t) (c t)) := fun t => by
    rw [late]; exact arcy_img ordConnected_Ioc ((cont t).mono (lsub t)) ((inj t).mono (lsub t))
  have rl : ∀ t, flk J₀ x t (r t) ∈ lateSet J₀ x.D₀ (x.c t) (c t) := fun t => by
    rw [late]; exact ⟨_, ⟨by linarith [(T t).αβ, (T t).βr], le_rfl⟩, rfl⟩
  have lg : ∀ t, g ∉ lateSet J₀ x.D₀ (x.c t) (c t) := fun t h => by
    rw [late] at h
    obtain ⟨u, hu, e⟩ := h
    have := inj t (lsub t hu) I1 (e.trans (F1 t).symm)
    linarith [hu.2, r1 t]
  have lj : ∀ t, j ∉ lateSet J₀ x.D₀ (x.c t) (c t) := fun t h => by
    rw [late] at h
    obtain ⟨u, hu, e⟩ := h
    have := inj t (lsub t hu) I0 (e.trans (F0 t).symm)
    linarith [hu.1, (T t).low₀.α0]
  have ll : ∀ t, Disjoint (lateSet J₀ x.D₀ (x.c t) (c t)) (N11_4Tgm.win J₀ x.D₀ 6) := fun t => disjoint_left.2 fun p h k => by
    rw [late] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact (T t).late ⟨hu.1.le, hu.2.trans (T t).r1⟩ k
  -- the closings
  have q₀ : ∀ t, cutPoint J₀.e (c t) ∈ cutOf J₀ .redraw t x.D₀ := fun t => by rw [(tr t).2.1]; exact (T t).low₀.cut
  have q₁ : ∀ t, cutPoint J₁.e (c t) ∈ cutOf J₁ .redraw t x.D₁ := fun t => by rw [(tr t).2.2, ← cut₁]; exact (T t).low₁.cut
  have clo₀ := fun t h => closing_clo E.ok₀ (t := t) h (hx₀ t).1 (hx₀ t).2 (ok₀.flanks₀ t) (q₀ t)
  have clo₁ := fun t h => closing_clo E.ok₁ (t := t) h (hx₀ t).1 (hx₀ t).2 (ok₀.flanks₁ t) (q₁ t)
  have arc₀ := fun t h => closing_arcy E.ok₀ (t := t) h (hx₀ t).1 (hx₀ t).2 (ok₀.flanks₀ t) (q₀ t)
  have arc₁ := fun t h => closing_arcy E.ok₁ (t := t) h (hx₀ t).1 (hx₀ t).2 (ok₀.flanks₁ t) (q₁ t)
  have none : ∀ (J : Junction) (c₀ : Curve) (D₀ D : ℝ) t c, J.e.wallValue (J.p.wall t) = 0 → closing J .redraw c₀ D₀ D t c = ∅ := fun J c₀ D₀ D t c h => by
    unfold closing; rw [flank_none h]
  have K₀ : ∀ t, closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t (c t) ⊆ N11_4Tgm.win J₀ x.D₀ 6 ∩ closure half := fun t => by
    by_cases h : J₀.e.wallValue (J₀.p.wall t) = 0
    · rw [none _ _ _ _ _ _ h]; exact empty_subset _
    · exact subset_inter (clo₀ t h).win (clo₀ t h).half
  have K₁ : ∀ t, closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t (c t) ⊆ N11_4Tgm.win J₁ x.D₁ 6 ∩ closure half := fun t => by
    by_cases h : J₁.e.wallValue (J₁.p.wall t) = 0
    · rw [none _ _ _ _ _ _ h]; exact empty_subset _
    · exact subset_inter (clo₁ t h).win (clo₁ t h).half
  have W₁ : ∀ t, wallFar J₁ .redraw x t ⊆ N11_4Tgm.win J₁ x.D₁ 1 := fun t p hp => by rw [← w1]; exact hp.2.2
  have dj : Disjoint (N11_4Tgm.win J₀ x.D₀ 6) (N11_4Tgm.win J₁ x.D₁ 6) := win_disj E ok (by norm_num)
  have wl : ∀ t, J₁.e.wallValue (J₁.p.wall t) = 0 → wallFar J₁ .redraw x t = closure t.physicalRay ∩ J₁.e.near (J₁.deep x.D₁ - J₁.L) := fun t h => by
    ext p; exact ⟨fun hp => hp.2, fun hp => ⟨flank_none h, hp⟩⟩
  refine ⟨fun h => g₀ 6 (by norm_num) (S.win h), ?_, fun t => (K₀ t).trans inter_subset_right, fun t => (K₁ t).trans inter_subset_right, fun t h => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_, ?_, fun t => ?_, fun t y hy => ?_⟩
  · -- the goal is not at the first end
    rintro (h | h)
    · obtain ⟨t, h | h⟩ := mem_iUnion.1 h
      · exact g₀ 6 (by norm_num) (K₀ t h).1
      · rw [show ((trim J₀ J₁ .redraw x).2.1 t).trace = _ from (tr t).1] at h
        obtain ⟨u, hu, e⟩ := h
        have := inj t ⟨(T t).s0.trans hu.1, hu.2.trans (T t).r1⟩ I1 (e.trans (F1 t).symm)
        linarith [hu.2, r1 t]
    · exact g₀ 1 (by norm_num) (w1 J₀ x.D₀ ▸ h.2)
  · exact (clo₁ t fun k => h (flank_none k)).tip
  · refine disjoint_left.2 ?_
    rintro p ⟨h | h, -⟩ k
    · exact disjoint_left.1 (ll t) h (S.win k)
    · exact disjoint_left.1 dj (S.win k) (K₁ t h).1
  · exact disjoint_left.2 fun p h k => disjoint_left.1 dj (S.win k) (win_mono L₁ (by norm_num) (W₁ t h))
  · rintro ((h | h) | h)
    · exact lj t h
    · exact j₁ 6 (by norm_num) (K₁ t h).1
    · exact j₁ 1 (by norm_num) (W₁ t h)
  · -- what hangs together at the first end
    set Nn : Set Sph := (closure half \ half) ∩ J₀.e.near (J₀.deep x.D₀ - J₀.L) with hNn
    have jn : j ∈ Nn := ⟨⟨by rw [ej]; exact turn_cl _ zero_mem_closure_half, by rw [ej]; exact turn_off' _⟩, by rw [w1]; exact j₀ 1⟩
    have Un : ∀ t, Arcy ((closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t (c t) ∪ (c t).trace) ∪ Nn) := fun t => by
      have Ac : Arcy (c t).trace := by
        rw [(tr t).1]
        have h : Icc (s t) (r t) ⊆ I := Icc_subset_Icc (T t).s0 (T t).r1
        exact arcy_img ordConnected_Icc ((cont t).mono h) ((inj t).mono h)
      have sm : flk J₀ x t (s t) ∈ (c t).trace := by
        rw [(tr t).1]; exact ⟨_, ⟨le_rfl, by linarith [(T t).sα, (T t).αβ, (T t).βr]⟩, rfl⟩
      by_cases h : J₀.e.wallValue (J₀.p.wall t) = 0
      · rw [none _ _ _ _ _ _ h, empty_union]
        have f := wall_foot (T t).low₀ h
        exact Ac.union (line_arcy _ _) sm ⟨⟨flk_half J₀ hx t (T t).low₀.sI, fun k => N11_4Tfa.half_no_ray k f.1⟩, f.2⟩
      · have q : flk J₀ x t (s t) ∈ closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t (c t) := by rw [← (tr t).2.1]; exact (clo₀ t h).mem
        refine ((arc₀ t h).1.union Ac q sm).union (line_arcy _ _) (Or.inl ?_) jn
        rw [ej]; exact (clo₀ t h).tip
    have e : firstEnd J₀ J₁ .redraw x₀ x = ((closing J₀ .redraw (x₀.c .left) x₀.D₀ x.D₀ .left (c .left) ∪ (c .left).trace) ∪ Nn) ∪
        ((closing J₀ .redraw (x₀.c .right) x₀.D₀ x.D₀ .right (c .right) ∪ (c .right).trace) ∪ Nn) := by
      ext p
      constructor
      · rintro (h | h)
        · obtain ⟨t, h⟩ := mem_iUnion.1 h
          cases t
          exacts [Or.inl (Or.inl h), Or.inr (Or.inl h)]
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | (h | h))
        exacts [Or.inl (mem_iUnion_of_mem _ h), Or.inr h, Or.inl (mem_iUnion_of_mem _ h), Or.inr h]
    exact e ▸ (Un .left).union (Un .right) (Or.inr jn) (Or.inr jn)
  · -- the far set without the goal
    have e : farSet J₀ J₁ .redraw x₀ x t \ {g} = lateSet J₀ x.D₀ (x.c t) (c t) ∪ (closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t (c t) \ {g}) := by
      show (_ ∪ _) \ _ = _
      rw [union_sdiff_distrib, sdiff_singleton_eq_self (lg t)]
    show Arcy _
    rw [e]
    by_cases h : J₁.e.wallValue (J₁.p.wall t) = 0
    · rw [none _ _ _ _ _ _ h, empty_sdiff, union_empty]; exact Al t
    · refine (Al t).union (arc₁ t h).2 (rl t) ⟨?_, fun k => lg t (k ▸ rl t)⟩
      rw [← (tr t).2.2]; exact (clo₁ t h).mem
  · -- from the goal
    have ne : g ≠ y := fun k => lg t (k ▸ hy)
    have key : ∀ {A : Set Sph}, Arcy A → g ∈ A → y ∈ A → A ⊆ farSet J₀ J₁ .redraw x₀ x t ∪ wallFar J₁ .redraw x t →
        Jn (farSet J₀ J₁ .redraw x₀ x t ∪ wallFar J₁ .redraw x t) g y := fun hA h1 h2 h3 =>
      ((hA g h1 y h2).mono h3).resolve_left fun k => ne k.1
    by_cases h : J₁.e.wallValue (J₁.p.wall t) = 0
    · have f := wall_foot (T t).low₁ h
      rw [cut₁, ← wl t h] at f
      have gw : g ∈ wallFar J₁ .redraw x t := by rw [wl t h]; exact ⟨end_ray _ _, N11_4Rfl.end_near _ _⟩
      exact key ((Al t).union (wl t h ▸ side_arcy J₁ t _) (rl t) f) (Or.inr gw) (Or.inl hy) (union_subset_union_left _ subset_union_left)
    · refine key ((Al t).union (arc₁ t h).1 (rl t) ?_) (Or.inr (clo₁ t h).tip) (Or.inl hy) subset_union_left
      rw [← (tr t).2.2]; exact (clo₁ t h).mem

end IGBlueprint.Lib.N11_4Tgn
