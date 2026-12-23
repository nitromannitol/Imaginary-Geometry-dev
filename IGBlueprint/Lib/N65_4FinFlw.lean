import IGBlueprint.Lib.N65_4FinHul

/-!
# Node 65.4: a flow stage which may touch the stem

`Flow0` is `Flow` of 59.1 for a hull. The walk may touch the stem. `Hid s` says that the walk is on the stem at the time `s`. The strand
may end at a mark on the side of the turn, so `StrandOK` is not asked; the visits which are used are not at changes of the data. The lemmas are those of 59.1 at
times at which the walk is not on the stem: `at_`, `hit`, `tip`, `arr`, `restart`, `no_change`, `go`. The proofs are adapted from `N59_1FinTrkFlw`, `N59_1FinTrkRst`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg)
open IGBlueprint.Lib.N42_1Fin (Reg turnW)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads later)
open QuantumZipper (Hbar)

/-- On `[t₀, t₁]` the walk is the path of a tested strand. The chart is injective on this path. -/
structure Flow0 (k : ℝ) (C : Set Sample) (b : Steps) (α : ℝ) (r : ℝ) (g : HField) (S A : Curve) (t₀ t₁ : ℝ) (F : SphereMap)
    (T : Set Sph) (w : Word) (l : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (X : Stage) (κ : ℝ → ℝ≥0) : Prop where
  hk : flowing k
  pos : Pos0 k b r S A t₀ F T w l f θ
  test : Tested k C (turnW k w (α - l)) X (coordField hWin f θ (chi k) g)
  clk : Clk A (translate (r : ℂ) ∘ F) X t₀ t₁ κ
  simple : A.Simple
  inj : InjOn (translate (r : ℂ) ∘ F) X.path.trace

/-- At the time `s` the walk is on the stem or on its own part up to `t₀`. -/
def Hid (S A : Curve) (t₀ s : ℝ) : Prop := A.run s ∈ S.trace ∪ (A.part 0 t₀).trace

variable {k : ℝ} {C : Set Sample} {b : Steps} {α : ℝ} {r : ℝ} {g : HField} {S A : Curve} {t₀ t₁ t : ℝ} {F : SphereMap}
  {T : Set Sph} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0} {σ : Side} {y : ℝ}

namespace Flow0

variable (h : Flow0 k C b α r g S A t₀ t₁ F T w l f θ X κ)
include h

theorem time_le (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) : (κ t : ℝ≥0∞) ≤ X.life := h.clk.le t ⟨ht.1.le, ht.2⟩ ht1

theorem ord : (turnW k w (α - l)).ordered := N42_1Fin.turnW_ordered h.pos.ord _

/-- Points of the walk on the stem, in the chart. -/
theorem hid_iff {x : ℝ} (hx : A.run t = translate (r : ℂ) (F (realPt x))) : Hid S A t₀ t ↔ F (realPt x) ∈ T := by
  have h1 := h.pos.eq x (real_mem x)
  unfold Hid
  rw [hx, show realPt x = pt (x : ℂ) from rfl, ← h1]
  exact h.pos.mem_iff (real_mem x)

/-- **The position at a later time.** -/
theorem at_ (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) : Pos0 k b r S A t (F ∘ X.zipChart (κ t)) (T ∪ F '' (X.segment (κ t)).trace)
    (X.reword (turnW k w (α - l)) (κ t)) α (f ∘ zipMap X (κ t)) fun z => θ (zipMap X (κ t) z) + zipArg X (κ t) z := by
  have hT0 := h.clk.pos ht ht1
  have hTl := h.time_le ht ht1
  have hX := h.test.reg
  have hp := hX.pieceAll h.hk h.ord h.test.life hTl
  obtain ⟨h3, h4⟩ := zip_view hX hT0 hTl h.pos.plate h.pos.tame
  have hg := hX.geo hT0 hTl
  refine ⟨h.pos.hull.comp hp.geo, hp.ord, ?_, ?_, fun z hz => ?_, h3, h4, fun z => ?_, ?_⟩
  · obtain ⟨S₀, hS, h1⟩ := h.pos.vis
    obtain ⟨S', hS', h2⟩ := hp.vis
    refine ⟨_, hS'.union (hp.geo.finite_vis hS), fun s x hx hn y he hy => ?_⟩
    obtain ⟨a, ha, a1, a2, a3, a4⟩ := h.pos.hull.vis_comp hp.geo hx he hy
    rw [h2 s x hx (fun h' => hn (Or.inl h')) a a1 a2, N42_1Fin.turnW_heights h.hk.1 _ _ (N7_2Fin.ray_ne ha),
      ← h1 s a ha (fun h' => hn (Or.inr ⟨⟨s, hx⟩, a, h', a1, a2⟩)) y a3 a4]
    ring
  · intro s x hx hm y he hy
    obtain ⟨a, ha, a1, a2, a3, a4⟩ := h.pos.hull.vis_comp hp.geo hx he hy
    have h1 := hp.mrk s x hx hm a a1 a2
    rw [N42_1Fin.turnW_marks] at h1
    exact h.pos.mrk s a ha h1 y a3 a4
  · have h5 : zipMap X (κ t) z ∈ Hbar := (N27_4Fin.zip_plate hX hT0 hTl).maps hz
    show pt (f (zipMap X (κ t) z)) = translate (r : ℂ) (F (X.zipChart (κ t) (pt z)))
    rw [h.pos.eq _ h5, N27_4Fin.pt_zip hg hz]
  · have e1 : (A.part 0 t).trace = (A.part 0 t₀).trace ∪ A.run '' Icc t₀ t := by
      rw [N15_1.trace_part A le_rfl (h.clk.zero_le.trans ht.1.le) ht1.le, N15_1.trace_part A le_rfl h.clk.zero_le (ht.1.le.trans ht1.le),
        ← image_union, Icc_union_Icc_eq_Icc h.clk.zero_le ht.1.le]
    have e2 : pt z ∈ A.run '' Icc t₀ t ↔ pt (z - r) ∈ F '' (X.segment (κ t)).trace := by
      rw [h.clk.image ⟨ht.1.le, ht.2⟩ ht1]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, h5⟩
        exact ⟨_, N42_1Fin.mem_segment hX _ hu.2, pt_sub_eq (r := r) h5.symm⟩
      · rintro ⟨p, hp, h5⟩
        obtain ⟨u, hu, rfl⟩ := N42_1Fin.segment_pt hX _ hp
        refine ⟨_, ⟨u, ⟨bot_le, hu⟩, rfl⟩, ?_⟩
        show translate (r : ℂ) (F _) = _
        rw [h5]; show pt (z - r + r) = _; rw [sub_add_cancel]
    have e3 := h.pos.same z
    rw [mem_union] at e3
    rw [e1, mem_union, mem_union, mem_union, e2, ← e3, or_assoc]
  · show A.run t = translate (r : ℂ) (F (X.zipChart (κ t) (pt 0)))
    rw [hg.tip, N40_1Fin.seg_finish hX, h.clk.run t ⟨ht.1.le, ht.2⟩ ht1]; rfl

theorem im_nonneg (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) : 0 ≤ (X.η (κ t)).im := h.test.reg.gen.2.1 _ (h.time_le ht ht1)

/-- The point of the walk is in the open half-plane when the point of the strand is. -/
theorem up_half (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hi : 0 < (X.η (κ t)).im) : A.run t ∈ half := by
  rw [h.clk.run t ⟨ht.1.le, ht.2⟩ ht1]
  exact N5_2L.translate_half (Complex.ofReal_im r) (h.pos.hull.up ⟨_, hi, rfl⟩).1

/-- **A real point of the strand** off the stem is seen by the walk as a real point on the same side of the root. -/
theorem hit_real (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hn : ¬ Hid S A t₀ t) (hi : (X.η (κ t)).im = 0) : ∃ s : Side, ∃ x ∈ s.ray, ∃ y, X.η (κ t) = (x : ℂ) ∧
    A.run t = realPt y ∧ 0 < s.sign * (y - r) ∧ F (realPt x) = realPt (y - r) ∧ F (realPt x) ∉ T := by
  have hX := h.test.reg
  have hT0 := h.clk.pos ht ht1
  have hTl := h.time_le ht ht1
  have h1 : X.η (κ t) = ((X.η (κ t)).re : ℂ) := real_of hi
  have hx : (X.η (κ t)).re ≠ 0 := fun e => by
    rw [e, Complex.ofReal_zero, ← hX.gen.1.1] at h1
    exact hT0.ne' (hX.inj hTl (by simp) h1)
  obtain ⟨s, hs⟩ := N19_2.exists_side hx
  have hrun : A.run t = translate (r : ℂ) (F (realPt (X.η (κ t)).re)) := by
    rw [h.clk.run t ⟨ht.1.le, ht.2⟩ ht1]; exact congrArg (fun z => translate (r : ℂ) (F (pt z))) h1
  have h2 : F (realPt (X.η (κ t)).re) ∉ T := fun hm => hn ((h.hid_iff hrun).2 hm)
  obtain ⟨v, hv, h3⟩ := (h.pos.hull.bd s _ hs).resolve_left h2
  refine ⟨s, _, hs, v + r, h1, ?_, ?_, ?_, h2⟩
  · rw [hrun, h3, translate_real]
  · rw [add_sub_cancel_right]; exact hv
  · rw [add_sub_cancel_right]; exact h3

/-- A visit of the real line. -/
theorem hit (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hn : ¬ Hid S A t₀ t) : ∃ x ∈ σ.ray,
    X.η (κ t) = (x : ℂ) ∧ F (realPt x) = realPt (y - r) ∧ F (realPt x) ∉ T := by
  have hi : (X.η (κ t)).im = 0 := by
    by_contra hc
    exact real_not_half y (hy ▸ h.up_half ht ht1 (lt_of_le_of_ne (h.im_nonneg ht ht1) (Ne.symm hc)))
  obtain ⟨s, x, hx, y', h1, h2, h3, h4, h5⟩ := h.hit_real ht ht1 hn hi
  obtain rfl : y' = y := N7_3Fin.realPt_inj (h2.symm.trans hy)
  obtain rfl : s = σ := by
    cases s <;> cases σ <;> simp only [Side.sign] at h3 hσ <;> first | rfl | (exfalso; linarith)
  exact ⟨x, hx, h1, h4, h5⟩

/-- **The chart at a visit of the real line.** -/
theorem tip (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hn : ¬ Hid S A t₀ t) :
    Tip r σ (seen S A t) y (f ∘ zipMap X (κ t)) fun z => θ (zipMap X (κ t) z) + zipArg X (κ t) z := by
  obtain ⟨x, hx, h1, h2, h3⟩ := h.hit ht ht1 hy hσ hn
  have hX := h.test.reg
  have hT0 := h.clk.pos ht ht1
  have hTl := h.time_le ht ht1
  have hg := hX.geo hT0 hTl
  refine (h.at_ ht ht1).tip hy hσ (h.pos.hull.free_comp hg hx h3 ?_ (record_free hX hT0 hTl hx h1))
  rw [hg.tip, N40_1Fin.seg_finish hX, h1]; rfl

omit h in
/-- The walk is off the stem close to a time at which it is off the stem. -/
theorem near_free (hn : ¬ Hid S A t₀ t) : ∃ a < t, ∀ s ∈ Ioc a t, ¬ Hid S A t₀ s := by
  have h1 : IsClosed (S.trace ∪ (A.part 0 t₀).trace) := (N19_1Rep.trace_closed S).union (N19_1Rep.trace_closed _)
  have h2 := (N17_2Window.continuous_run A).continuousAt.eventually (h1.isOpen_compl.mem_nhds hn)
  obtain ⟨a, ha, h3⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds (s := Iio t) h2)
  refine ⟨a, ha, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with e | e
  · rw [e]; exact hn
  · exact h3 ⟨hs.1, e⟩

/-- **The visits of the real line are landings or limits of landings.** -/
theorem arr (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hn : ¬ Hid S A t₀ t) : LandsAt A t ∨ AccAt A t := by
  by_contra hc
  rw [not_or] at hc
  refine hc.2 fun a₁ ha₁ => ?_
  obtain ⟨a₂, ha₂, hfree⟩ := near_free hn
  set a := max a₁ a₂ with haa
  have ha : a < t := max_lt ha₁ ha₂
  have hTl := h.time_le ht ht1
  set a' := max a t₀ with ha'
  have hat : a' < t := max_lt ha ht.1
  have hI : ∀ {s : ℝ}, a' ≤ s → s ≤ t → s ∈ Icc t₀ t₁ := fun h1 h2 => ⟨(le_max_right _ _).trans h1, h2.trans ht.2⟩
  have h1 : κ a' < κ t := h.clk.mono a' (hI le_rfl hat.le) t (hI hat.le le_rfl) hat ht1
  obtain ⟨T', h2, h3⟩ := exists_between h1
  obtain ⟨u, hu1, hu2, hu3⟩ := h.test.leaves _ _ h2 ((ENNReal.coe_lt_coe.2 h3).trans_le hTl)
  have hut : u < κ t := hu2.trans h3
  -- the walk at the time of the strand
  have hin : ∀ T : ℝ≥0, u ≤ T → T ≤ κ t → ∃ s ∈ Ioc a' t, κ s = T := fun T hT1 hT2 => by
    rcases hT2.lt_or_eq with e | e
    · obtain ⟨s, hs, rfl⟩ := h.clk.surj T ((ENNReal.coe_lt_coe.2 e).trans_le hTl)
      have hs1 : s < 1 := hs.2.trans_le h.clk.le_one
      have hs' : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.le⟩
      exact ⟨s, ⟨h.clk.inv (hI le_rfl hat.le) hs' (hat.trans ht1) (hu1.trans_le hT1), (h.clk.inv hs' (hI hat.le le_rfl) hs1 e).le⟩, rfl⟩
    · exact ⟨t, ⟨hat, le_rfl⟩, e.symm⟩
  obtain ⟨s₀, hs₀, hs₀u⟩ := hin u le_rfl hut.le
  have hs₀0 : 0 ≤ s₀ := h.clk.zero_le.trans ((le_max_right a t₀).trans hs₀.1.le)
  -- the first real point after `u`
  set Z : Set ℝ≥0 := Icc u (κ t) ∩ {s | (X.η s).im = 0} with hZ
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq (Complex.continuous_im.comp h.test.reg.cont) continuous_const)
  have himp : ∀ s ∈ Icc u (κ t), s ∉ Z → 0 < (X.η s).im := fun s hs hn =>
    lt_of_le_of_ne (h.test.reg.gen.2.1 _ ((ENNReal.coe_le_coe.2 hs.2).trans hTl)) fun e => hn ⟨hs, e.symm⟩
  have hhalf : ∀ s ∈ Ioo s₀ t, κ s ∉ Z → A.run s ∈ half := fun s hs hn => by
    have hs1 : s < 1 := hs.2.trans ht1
    have hs2 : t₀ < s := (le_max_right a t₀).trans_lt (hs₀.1.trans hs.1)
    refine h.up_half ⟨hs2, hs.2.le.trans ht.2⟩ hs1 (himp _ ⟨?_, ?_⟩ hn)
    · rw [← hs₀u]; exact (h.clk.mono s₀ (hI hs₀.1.le hs₀.2) s ⟨hs2.le, hs.2.le.trans ht.2⟩ hs.1 hs1).le
    · exact (h.clk.mono s ⟨hs2.le, hs.2.le.trans ht.2⟩ t (hI hat.le le_rfl) hs.2 ht1).le
  have hs₀t : s₀ < t := by
    refine hs₀.2.lt_of_ne fun e => ?_
    rw [e] at hs₀u; exact hut.ne hs₀u.symm
  have hne : Z.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    refine hc.1 ((landsAt_iff h.simple ht1.le).2 ⟨s₀, ⟨hs₀0, hs₀t⟩, fun s hs => hhalf s hs (by rw [hn]; exact notMem_empty _)⟩)
  obtain ⟨T, hT, hTmin⟩ := hZc.exists_isMinOn hne continuousOn_id
  have hTu : u < T := lt_of_le_of_ne hT.1.1 fun e => by
    have h5 : 0 < (X.η u).im := hu3
    rw [e, hT.2] at h5; exact lt_irrefl _ h5
  obtain ⟨s₁, hs₁, hs₁T⟩ := hin T hT.1.1 hT.1.2
  have hs01 : s₀ < s₁ := h.clk.inv (hI hs₀.1.le hs₀.2) (hI hs₁.1.le hs₁.2) (hs₀t.trans ht1) (by rw [hs₀u, hs₁T]; exact hTu)
  have hs₁1 : s₁ < 1 := hs₁.2.trans_lt ht1
  have hlands : LandsAt A s₁ := by
    refine (landsAt_iff h.simple hs₁1.le).2 ⟨s₀, ⟨hs₀0, hs01⟩, fun s hs => hhalf s ⟨hs.1, hs.2.trans_le hs₁.2⟩ fun hn => ?_⟩
    have h5 : T ≤ κ s := hTmin hn
    rw [← hs₁T] at h5
    exact absurd (h.clk.mono s (hI (hs₀.1.trans hs.1).le (hs.2.le.trans hs₁.2)) s₁ (hI hs₁.1.le hs₁.2) hs.2 hs₁1) (not_lt.2 h5)
  have hs₁t : s₁ < t := hs₁.2.lt_of_ne fun e => hc.1 (e ▸ hlands)
  have hs₁I : s₁ ∈ Ioc t₀ t₁ := ⟨(le_max_right a t₀).trans_lt hs₁.1, hs₁.2.trans ht.2⟩
  obtain ⟨-, x, -, y, -, h6, -⟩ := h.hit_real hs₁I hs₁1 (hfree _ ⟨(le_max_right a₁ a₂).trans_lt ((le_max_left a t₀).trans_lt hs₁.1), hs₁.2⟩) (by rw [hs₁T]; exact hT.2)
  exact ⟨s₁, ⟨(le_max_left a₁ a₂).trans_lt ((le_max_left a t₀).trans_lt hs₁.1), hs₁t⟩, hlands, y, h6⟩

/-- A landing of the walk is a landing of the strand. -/
theorem landing (ht : t ∈ Ioo t₀ t₁) (hl : LandsAt A t) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hn : ¬ Hid S A t₀ t)
    (hyc : y ∉ b.changes) :
    ∃ m, X.landingEnd (turnW k w (α - l)) σ m (κ t) := by
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  obtain ⟨x, hx, h1, h2, h3⟩ := h.hit htI ht1 hy hσ hn
  have hTl := h.time_le htI ht1
  have hT0 := h.clk.pos htI ht1
  obtain ⟨a₁, ha₁, hup₁⟩ := (landsAt_iff h.simple ht1.le).1 hl
  obtain ⟨a₂, ha₂, hfree⟩ := near_free hn
  set a := max a₁ a₂ with haa
  have ha : a ∈ Ico 0 t := ⟨ha₁.1.trans (le_max_left _ _), max_lt ha₁.2 ha₂⟩
  have hup : ∀ s ∈ Ioo a t, A.run s ∈ half := fun s hs => hup₁ s ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩
  have hre : (X.η (κ t)).re = x := by rw [h1, Complex.ofReal_re]
  refine ⟨_, h.clk.lt t ⟨ht.1.le, ht.2⟩, new_record h.test.reg hTl hx h1, ?_, rfl, κ (max a t₀), ?_, fun u hu h0 => ?_⟩
  · rw [hre]
    intro hm
    have hfx : f x = y := by have := h.pos.real_iff.1 h2; rwa [sub_add_cancel] at this
    have h4 := h.pos.marks (x := x) (by rwa [N42_1Fin.turnW_marks] at hm) (N7_2Fin.ray_ne hx) fun hm => h3 ((h.pos.mem_iff (real_mem x)).1 hm)
    rw [hfx, Complex.ofReal_re] at h4
    exact hyc h4
  · exact h.clk.mono _ ⟨le_max_right _ _, (max_lt ha.2 ht.1).le.trans ht.2.le⟩ t ⟨ht.1.le, ht.2.le⟩ (max_lt ha.2 ht.1) ht1
  · obtain ⟨s, hs, rfl⟩ := h.clk.surj u ((ENNReal.coe_lt_coe.2 hu.2).trans_le hTl)
    have hsI : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.le⟩
    have hs1 : s < 1 := hs.2.trans_le h.clk.le_one
    have h4 := h.clk.inv ⟨le_max_right _ _, (max_lt ha.2 ht.1).le.trans ht.2.le⟩ hsI ((max_lt ha.2 ht.1).trans ht1) hu.1
    have h5 := h.clk.inv hsI ⟨ht.1.le, ht.2.le⟩ hs1 hu.2
    obtain ⟨-, z, -, y', -, h6, -⟩ := h.hit_real ⟨(le_max_right a t₀).trans_lt h4, hs.2.le⟩ hs1
      (hfree s ⟨(le_max_right a₁ a₂).trans_lt ((le_max_left a t₀).trans_lt h4), h5.le⟩) h0
    exact real_not_half y' (h6 ▸ hup s ⟨(le_max_left _ _).trans_lt h4, h5⟩)

/-- **The restart at a landing.** -/
theorem restart (ht : t ∈ Ioo t₀ t₁) (hl : LandsAt A t) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hn : ¬ Hid S A t₀ t)
    (hyc : y ∉ b.changes) :
    Restart C k b g r S A σ t y t₁ ∧ Near b k α σ y (fun v => -2 < v) := by
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  obtain ⟨m, hm⟩ := h.landing ht hl hy hσ hn hyc
  obtain ⟨R, hR, hw, hC⟩ := h.test.land σ m _ hm
  have hP := h.at_ htI ht1
  have hT := h.tip htI ht1 hy hσ hn
  have hTl := h.time_le htI ht1
  have hg := h.test.reg.geo (h.clk.pos htI ht1) hTl
  have hc : ContinuousOn (translate (r : ℂ) ∘ (F ∘ X.zipChart (κ t))) (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn hP.hull.cont
  obtain ⟨h1, h2⟩ := h.clk.tail h.simple h.test.reg R hR ⟨ht.1.le, ht.2⟩ rfl hc hg.inf h.inj
  refine ⟨⟨_, _, _, _, _, _, hT, hC, N27_4Fin.active_pocket h.test.reg hTl h.pos.plate k g, ?_, N4_1.trace_path_subset hR.gen,
    fun z hz => (hP.eq z hz).symm, hc, h1, h2, fun x hx h0 hn => hP.marks hx h0 hn⟩, hP.near h.hk.1 hT ?_⟩
  · have := N4_3Start.path_start hR.gen; rw [this]; rfl
  · rw [sub_self, turn_zero]; exact (N42_1Fin.ready_iff.1 hw).2 σ

/-- **A visit is not at a change of the data**, when it is not at a mark. -/
theorem no_change (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes) (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1)
    (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hn : ¬ Hid S A t₀ t) (hmk : ∀ x : ℝ, X.η (κ t) = x → x ∉ w.marks) :
    y ∉ b.changes := by
  obtain ⟨x, hx, h1, h2, h3⟩ := h.hit ht ht1 hy hσ hn
  have hfx : f x = y := by have := h.pos.real_iff.1 h2; rwa [sub_add_cancel] at this
  have hyT : (y : ℂ) ∉ seen S A t₀ := fun hm => h3 ((h.pos.mem_iff (real_mem x)).1 (by rwa [hfx]))
  obtain ⟨G, δ, hδ, hGc, hGy, hG, -⟩ := N59_1Fin.near_free h.pos.slit hfx hyT
  obtain ⟨S₀, hS₀, hv⟩ := h.pos.vis
  have hm : x ∉ w.marks := hmk x h1
  have e1 := N42_1Fin.heights_near k w hm
  have e2 : ∀ᶠ z in 𝓝 x, z ∈ σ.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
  have e3 : ∀ᶠ z in 𝓝 x, z ∉ S₀ \ {x} := (hS₀.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have hGt : Tendsto (fun v : ℝ => (G v).re) (𝓝 y) (𝓝 x) := by have := hGc.tendsto; rwa [hGy] at this
  have e4 : ∀ᶠ v : ℝ in 𝓝 y, v ∈ Ioo (y - δ) (y + δ) := Ioo_mem_nhds (by linarith) (by linarith)
  have e5 : ∀ᶠ v : ℝ in 𝓝 y, (v : ℂ) ∉ seen S A t₀ :=
    Complex.continuous_ofReal.continuousAt.eventually (Pos0.closed.isOpen_compl.mem_nhds hyT)
  refine hb y (w.heights k x - l * chi k) (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [hGt.eventually (e1.and (e2.and e3)), e4, e5] with v ⟨a1, a2, a3⟩ a4 a5 a6
  obtain ⟨b1, b2⟩ := hG v a4
  have b3 : f (((G v).re : ℝ) : ℂ) = v := by rw [← b1]; exact b2
  have b4 : (G v).re ≠ x := fun e => a6 (by
    rw [e, hfx] at b3; exact (Complex.ofReal_injective b3).symm)
  have b5 : F (realPt (G v).re) = realPt (v - r) := h.pos.real_iff.2 (by rw [b3, sub_add_cancel])
  have b6 := hv σ _ a2 (fun hS => a3 ⟨hS, b4⟩) _ b5 fun hq => a5 (by
    rw [← b3, h.pos.mem_iff (real_mem _)]
    show F (realPt _) ∈ _
    rw [b5]; exact hq)
  rw [← a1, b6, sub_add_cancel]

/-- **The walk goes on as a flow line.** -/
theorem go (hy' : y ∉ b.changes) (hbv : b.valid) (ht : t ∈ Ioo t₀ t₁) (hy : A.run t = realPt y)
    (hσ : 0 < σ.sign * (y - r)) (hn : ¬ Hid S A t₀ t) : Near b k α σ y (fun v => -2 < v) ∧ ∃ q ∈ Ioc t 1,
      (LandsAt A t ∨ LineAt A r t y → Restart C k b g r S A σ t y q) ∧
      (AccAt A t → y ∉ b.changes ∧ ∃ a < t, ∀ u ∈ Ioo a t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x → Restart C k b g r S A σ u x q) := by
  have ht1 : t < 1 := ht.2.trans_le h.clk.le_one
  have htI : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  have hre := re_cont A hy
  have e1 : ∀ᶠ u in 𝓝 t, 0 < σ.sign * ((value (A.run u)).re - r) :=
    hre.eventually ((isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))).mem_nhds hσ)
  have e0 : ∀ᶠ u in 𝓝 t, (value (A.run u)).re ∉ b.changes := hre.eventually (b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds hy')
  replace e1 := e1.and e0
  obtain ⟨a₂, ha₂, hfree⟩ := near_free hn
  have hacc : ∀ u ∈ Ioo (max a₂ t₀) t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x → 0 < σ.sign * ((value (A.run u)).re - r) ∧ (value (A.run u)).re ∉ b.changes →
      Restart C k b g r S A σ u x t₁ ∧ Near b k α σ x (fun v => -2 < v) := fun u hu hl x hx h1 => by
    rw [hx] at h1
    exact h.restart ⟨(le_max_right _ _).trans_lt hu.1, hu.2.trans ht.2⟩ hl hx h1.1 (hfree u ⟨(le_max_left _ _).trans_lt hu.1, hu.2.le⟩) h1.2
  have hnear : Near b k α σ y (fun v => -2 < v) := by
    rcases h.arr htI ht1 hn with hl | hl
    · exact (h.restart ht hl hy hσ hn hy').2
    · have e2 : ∀ᶠ z in 𝓝 y, b.value z = b.value y := hbv y hy'
      have key : -2 < b.reading k α σ y := by
        by_contra hc
        obtain ⟨a, ha, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds (s := Iio t) (e1.and (hre.eventually (eventually_eventually_nhds.2 e2))))
        obtain ⟨u, hu, hl', x, hx⟩ := hl (max a (max a₂ t₀)) (max_lt ha (max_lt ha₂ ht.1))
        obtain ⟨h2, h3⟩ := h1 ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
        have h4 := (hacc u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hl' x hx h2).2
        rw [hx] at h3
        refine near_absurd (P := fun v => -2 < v) (Q := fun v => ¬ -2 < v) (fun v h5 h6 => h6 h5) h4 (nhdsWithin_le_nhds ?_)
        filter_upwards [show ∀ᶠ z in 𝓝 x, b.value z = b.value y from h3] with z hz
        unfold Steps.reading at hc ⊢
        rwa [hz]
      refine nhdsWithin_le_nhds ?_
      filter_upwards [e2] with z hz
      unfold Steps.reading at key ⊢
      rwa [hz]
  refine ⟨hnear, t₁, ⟨ht.2, h.clk.le_one⟩, fun hl => ?_, fun hl => ⟨hy', ?_⟩⟩
  · rcases hl with hl | hl
    · exact (h.restart ht hl hy hσ hn hy').1
    · rcases h.arr htI ht1 hn with h1 | h1
      · exact absurd h1 (line_not_lands h.simple ht1.le hl)
      · exact absurd h1 (line_not_acc h.simple ht1.le hl)
  · obtain ⟨a, ha, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds (s := Iio t) e1)
    refine ⟨max a (max a₂ t₀), max_lt ha (max_lt ha₂ ht.1), fun u hu hl' x hx => ?_⟩
    exact (hacc u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hl' x hx (h1 ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩)).1

end Flow0

end IGBlueprint.Lib.N65_4Fin
