import IGBlueprint.Lib.N59_1FinTrkRst

/-!
# Node 69.2, `PortGerm`: a flow stage without bounds on the weights

`Flw` is `N59_1Fin.Flow` without the clause that the strand never meets a mark: for a boundary line with whole turns the data need not permit the
angle, so its strand may end at a mark. The clause is only used at real points, and there it is enough that the point is no change of the data. The
proofs are those of `N59_1FinTrkFlw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg)
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK turnW)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads later)
open QuantumZipper (Hbar)

/-- On `[t₀, t₁]` the walk is the path of a tested strand, which never meets the hidden points. -/
structure Flw (k : ℝ) (C : Set Sample) (b : Steps) (i : BoundaryTurn) (r : ℝ) (g : HField) (S A : Curve) (t₀ t₁ : ℝ) (F : SphereMap)
    (q : Curve) (w : Word) (l : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (X : Stage) (κ : ℝ → ℝ≥0) : Prop where
  hk : flowing k
  pos : Pos k b i r S A t₀ F q w l f θ
  exp : ∀ (s : Side), ∀ x ∈ s.ray, ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ X.life → X.η u = (x : ℂ) → F (realPt x) ∉ q.trace
  test : Tested k C (turnW k w (i.θ - l)) X (coordField hWin f θ (chi k) g)
  clk : Clk A (translate (r : ℂ) ∘ F) X t₀ t₁ κ
  simple : A.Simple

variable {k : ℝ} {C : Set Sample} {b : Steps} {i : BoundaryTurn} {r : ℝ} {g : HField} {S A : Curve} {t₀ t₁ t : ℝ} {F : SphereMap}
  {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {κ : ℝ → ℝ≥0} {σ : Side} {y : ℝ}

namespace Flw

variable (h : Flw k C b i r g S A t₀ t₁ F q w l f θ X κ)
include h

/-- The strand is injective in the chart. -/
theorem inj : InjOn (translate (r : ℂ) ∘ F) X.path.trace := by
  refine (N5_2L.translate_injective _).comp_injOn (h.pos.fit.geo.inj_seen.mono ?_)
  refine N42_1Fin.Geo.seen_of (N4_1.trace_path_subset h.test.reg.gen) fun s x hx hm => ?_
  obtain ⟨u, hu, he⟩ := N62_8Fin.trace_time h.test.reg.gen hm
  exact h.exp s x hx u hu he

theorem fit {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ X.life) :
    N42_1Fin.Fit k (b.moved r) [i] (F ∘ X.zipChart t) (q.join ((X.segment t).map F)) (X.reword (turnW k w (i.θ - l)) t) i.θ ∧
      (q.join ((X.segment t).map F)).trace = q.trace ∪ F '' (X.segment t).trace := by
  have hp := h.test.reg.pieceAll h.hk (N42_1Fin.turnW_ordered h.pos.fit.ord (i.θ - l)) h.test.life ht
  have hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ (X.segment t).trace → F (realPt x) ∉ q.trace := by
    intro s x hx hm
    obtain ⟨r, hr, he⟩ := N42_1Fin.segment_pt h.test.reg t hm
    exact h.exp s x hx r ((ENNReal.coe_le_coe.2 hr).trans ht) (OnePoint.coe_injective he).symm
  exact ⟨h.pos.fit.step h.hk.1 (self_turn i) (List.mem_singleton_self i) hp hexp,
    (h.pos.fit.geo.append hp.geo.start hp.geo.sub hp.geo.simple hp.geo.inc hexp).2.2.1⟩

theorem time_le (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) : (κ t : ℝ≥0∞) ≤ X.life := h.clk.le t ⟨ht.1.le, ht.2⟩ ht1

theorem ord : (turnW k w (i.θ - l)).ordered := N42_1Fin.turnW_ordered h.pos.fit.ord _

/-- **The position at a later time.** -/
theorem at_ (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) : Pos k b i r S A t (F ∘ X.zipChart (κ t)) (q.join ((X.segment (κ t)).map F))
    (X.reword (turnW k w (i.θ - l)) (κ t)) i.θ (f ∘ zipMap X (κ t)) fun z => θ (zipMap X (κ t) z) + zipArg X (κ t) z := by
  have hT0 := h.clk.pos ht ht1
  have hTl := h.time_le ht ht1
  have hX := h.test.reg
  obtain ⟨h1, h2⟩ := h.fit hTl
  obtain ⟨h3, h4⟩ := zip_view hX hT0 hTl h.pos.plate h.pos.tame
  have hg := hX.geo hT0 hTl
  refine ⟨h1, fun z hz => ?_, h3, h4, fun z => ?_, ?_⟩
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
    rw [h2, e1, mem_union, mem_union, mem_union, e2, ← e3, or_assoc]
  · show A.run t = translate (r : ℂ) (F (X.zipChart (κ t) (pt 0)))
    rw [hg.tip, N40_1Fin.seg_finish hX, h.clk.run t ⟨ht.1.le, ht.2⟩ ht1]; rfl

/-- The point of the walk is in the open half-plane when the point of the strand is. -/
theorem up_half (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hi : 0 < (X.η (κ t)).im) : A.run t ∈ half := by
  rw [h.clk.run t ⟨ht.1.le, ht.2⟩ ht1]
  exact N5_2L.translate_half (Complex.ofReal_im r) (h.pos.fit.geo.up ⟨_, hi, rfl⟩).1

/-- **A real point of the strand** is seen by the walk as a real point on the same side of the root. -/
theorem hit_real (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hi : (X.η (κ t)).im = 0) : ∃ s : Side, ∃ x ∈ s.ray, ∃ y, X.η (κ t) = (x : ℂ) ∧
    A.run t = realPt y ∧ 0 < s.sign * (y - r) ∧ F (realPt x) = realPt (y - r) ∧ F (realPt x) ∉ q.trace := by
  have hX := h.test.reg
  have hT0 := h.clk.pos ht ht1
  have hTl := h.time_le ht ht1
  have h1 : X.η (κ t) = ((X.η (κ t)).re : ℂ) := real_of hi
  have hx : (X.η (κ t)).re ≠ 0 := fun e => by
    rw [e, Complex.ofReal_zero, ← hX.gen.1.1] at h1
    exact hT0.ne' (hX.inj hTl (by simp) h1)
  obtain ⟨s, hs⟩ := N19_2.exists_side hx
  have h2 := h.exp s _ hs _ hTl h1
  obtain ⟨v, hv, h3⟩ := (h.pos.fit.geo.bd s _ hs).resolve_left h2
  refine ⟨s, _, hs, v + r, h1, ?_, ?_, ?_, h2⟩
  · rw [h.clk.run t ⟨ht.1.le, ht.2⟩ ht1, h1]
    show translate (r : ℂ) (F (realPt _)) = _
    rw [h3, translate_real]
  · rw [add_sub_cancel_right]; exact hv
  · rw [add_sub_cancel_right]; exact h3

theorem im_nonneg (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) : 0 ≤ (X.η (κ t)).im := h.test.reg.gen.2.1 _ (h.time_le ht ht1)

/-- A visit of the real line. -/
theorem hit (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) : ∃ x ∈ σ.ray,
    X.η (κ t) = (x : ℂ) ∧ F (realPt x) = realPt (y - r) ∧ F (realPt x) ∉ q.trace := by
  have hi : (X.η (κ t)).im = 0 := by
    by_contra hc
    exact real_not_half y (hy ▸ h.up_half ht ht1 (lt_of_le_of_ne (h.im_nonneg ht ht1) (Ne.symm hc)))
  obtain ⟨s, x, hx, y', h1, h2, h3, h4, h5⟩ := h.hit_real ht ht1 hi
  obtain rfl : y' = y := N7_3Fin.realPt_inj (h2.symm.trans hy)
  obtain rfl : s = σ := by
    cases s <;> cases σ <;> simp only [Side.sign] at h3 hσ <;> first | rfl | (exfalso; linarith)
  exact ⟨x, hx, h1, h4, h5⟩

/-- **The chart at a visit of the real line.** -/
theorem tip (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) :
    Tip r σ (seen S A t) y (f ∘ zipMap X (κ t)) fun z => θ (zipMap X (κ t) z) + zipArg X (κ t) z := by
  obtain ⟨x, hx, h1, h2, h3⟩ := h.hit ht ht1 hy hσ
  have hX := h.test.reg
  have hT0 := h.clk.pos ht ht1
  have hTl := h.time_le ht ht1
  have hg := hX.geo hT0 hTl
  refine (h.at_ ht ht1).tip hy hσ (free_comp h.pos.fit.geo hg (fun s z hz hm => ?_) hx ?_ (record_free hX hT0 hTl hx h1))
  · obtain ⟨u, hu, he⟩ := N42_1Fin.segment_pt hX _ hm
    exact h.exp s z hz u ((ENNReal.coe_le_coe.2 hu).trans hTl) (OnePoint.coe_injective he).symm
  · rw [hg.tip, N40_1Fin.seg_finish hX, h1]; rfl

/-- **The visits of the real line are landings or limits of landings.** -/
theorem arr (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) : LandsAt A t ∨ AccAt A t := by
  by_contra hc
  rw [not_or] at hc
  refine hc.2 fun a ha => ?_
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
  obtain ⟨-, x, -, y, -, h6, -⟩ := h.hit_real hs₁I hs₁1 (by rw [hs₁T]; exact hT.2)
  exact ⟨s₁, ⟨(le_max_left a t₀).trans_lt hs₁.1, hs₁t⟩, hlands, y, h6⟩

end Flw

end IGBlueprint.Lib.N69_2Fin
