import IGBlueprint.Lib.N53_1FinHClk

/-!
# Node 53.1, `HitStep`: the bank marks of one arc on two lines

`typ_at`: the two sides, at a place of the positive bank of an arc of a line. `two_lines`: if one path runs along two lines of two fields, there is
a bank mark of each late arc of the path which gives the difference of the two heights.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N40_4Fin (LineP isClosed_rg)
open IGBlueprint.Lib.N46_2Fin (Ready slitMap slitLift slit_spec pt_val contAt_value pt_mem_closure)

/-- A proper line is a closed map. -/
theorem line_closed {f : ℝ → ℂ} (hf : ProperLine f) : IsClosedMap f := by
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, ?_⟩).isClosedMap
  rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine Tendsto.sup ?_ ?_
  · exact tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (f t)) (tendsto_abs_atBot_atTop.comp hf.lo)
  · exact tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (f t)) (tendsto_abs_atTop_atTop.comp hf.hi)

/-- The chart of the arc `e` about the real point `x`. -/
def sm (e : Curve) (x : ℝ) (z : ℂ) : ℂ := localCoord e.slitChart (z + x)

variable {e : Curve} {u : ℝ → ℂ} {t₀ t₁ t₂ : ℝ} {a c : Passage} {σ k : ℝ → ℝ}

/-- Near a real point the chart of an arc is a half disk. -/
theorem sm_near (A : Arc e u t₁ t₂) (hk : ∀ x : ℝ, k x ∈ Icc t₁ t₂ ∧ e.slitChart (pt x) = pt (u (k x))) (x : ℝ) :
    ∃ δ > 0, ContinuousOn (sm e x) (Hd δ) ∧ DifferentiableOn ℂ (sm e x) (halfDisk δ) ∧ InjOn (sm e x) (halfDisk δ) ∧
      (∀ z ∈ Hd δ, e.slitChart (pt (z + x)) ≠ pole) ∧ ∀ z ∈ halfDisk δ, pt (sm e x z) ∉ e.trace := by
  obtain ⟨hE, -⟩ := slit_spec A.simple A.off
  have hc : ContinuousOn (fun z : ℂ => e.slitChart (pt (z + x))) {z | 0 ≤ z.im} :=
    hE.2.comp (OnePoint.continuous_coe.comp (continuous_id.add continuous_const)).continuousOn fun z hz => pt_mem_closure (by
      have : (0 : ℝ) ≤ z.im := hz
      simpa using this)
  have h0 : e.slitChart (pt ((0 : ℂ) + x)) ≠ pole := by rw [zero_add, (hk x).2]; exact OnePoint.coe_ne_infty _
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((hc 0 (by simp)).eventually_ne h0)
  have hfin : ∀ z ∈ Hd δ, e.slitChart (pt (z + x)) ≠ pole := fun z hz => h1 hz
  have hh : ∀ z ∈ halfDisk δ, pt (z + x) ∈ half := fun z hz => ⟨_, (by
    have h2 : 0 < z.im := hz.1
    show 0 < (z + (x : ℂ)).im
    simpa using h2), rfl⟩
  have hv : ∀ z ∈ Hd δ, pt (sm e x z) = e.slitChart (pt (z + x)) := fun z hz => pt_val (hfin z hz)
  refine ⟨δ, hδ, fun z hz => ?_, fun z hz => ?_, fun z hz w hw h => ?_, hfin, fun z hz => ?_⟩
  · exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z : ℂ => e.slitChart (pt (z + x))) (contAt_value (hfin z hz)) ((hc z hz.2).mono inter_subset_right)
  · exact ((hE.1.2.2.2.2 _ (hh z hz) (hfin z (hd_sub hz))).comp z (differentiableAt_id.add_const _)).differentiableWithinAt
  · have h2 : e.slitChart (pt (z + x)) = e.slitChart (pt (w + x)) := by rw [← hv z (hd_sub hz), ← hv w (hd_sub hw), h]
    exact add_right_cancel (OnePoint.coe_injective (hE.1.2.2.1.injOn (hh z hz) (hh w hw) h2))
  · rw [hv z (hd_sub hz)]; exact hE.1.2.2.1.mapsTo (hh z hz)

/-- **The two sides at a place of the bank.** -/
theorem typ_at (ha : LineP a) (hc : LineP c) (ec : c.pos = deck 1 ∘ a.pos) (hac : Below a.pos c.pos) (A : Arc e u t₁ t₂) (T : Tl u a.pos t₀ σ) (ht : t₀ ≤ t₁)
    (_hkc : Continuous k) (hk : ∀ x : ℝ, k x ∈ Icc t₁ t₂ ∧ e.slitChart (pt x) = pt (u (k x))) {x : ℝ} (hx : k x ∈ Ioo t₁ t₂)
    (h1 : u (k x) ∉ range c.pos) (h2 : u (k x) ∉ range (deck (-1) ∘ a.pos)) :
    ∃ δ > 0, (∃ l y₀ G, l.calibrated a c ∧ l.scaled ∧ Up a c (sm e x) l y₀ G δ ∧ StrictMonoOn k (Ioo (x - δ) (x + δ))) ∨
      StrictAntiOn k (Ioo (x - δ) (x + δ)) := by
  obtain ⟨δ₁, hδ₁, c1, c2, c3, c4, c5⟩ := sm_near A hk x
  have hge : ∀ y, t₀ ≤ k y := fun y => ht.trans (hk y).1.1
  have hreal : ∀ y : ℝ, sm e x y = u (k (x + y)) := fun y => by
    show value (e.slitChart (pt ((y : ℂ) + x))) = _
    have : ((y : ℂ) + x) = ((x + y : ℝ) : ℂ) := by push_cast; ring
    rw [this, (hk _).2]; rfl
  have h0 : sm e x 0 = u (k x) := by have := hreal 0; rwa [Complex.ofReal_zero, add_zero] at this
  -- off the arc, the line is far
  have hcl : IsClosed (a.pos '' (Ioo (σ t₁) (σ t₂))ᶜ) := line_closed ha.line _ isOpen_Ioo.isClosed_compl
  have hσm : ∀ {s s' : ℝ}, t₀ ≤ s → t₀ ≤ s' → (σ s < σ s' ↔ s < s') := fun hs hs' => T.mono.lt_iff_lt hs hs'
  have hnot : sm e x 0 ∉ a.pos '' (Ioo (σ t₁) (σ t₂))ᶜ := by
    rw [h0, T.eq _ (hge x)]
    rintro ⟨s, hs, h⟩
    rw [ha.line.inj h] at hs
    exact hs ⟨(hσm ht (hge x)).2 hx.1, (hσm (hge x) (ht.trans A.lt.le)).2 hx.2⟩
  obtain ⟨δ₂, hδ₂, hδ₂₁, hfar⟩ : ∃ δ₂ > 0, δ₂ ≤ δ₁ ∧ ∀ z ∈ Hd δ₂, sm e x z ∉ a.pos '' (Ioo (σ t₁) (σ t₂))ᶜ := by
    obtain ⟨r, hr0, h3⟩ := Metric.mem_nhdsWithin_iff.1 ((c1 0 ⟨mem_ball_self hδ₁, by simp⟩) (hcl.isOpen_compl.mem_nhds hnot))
    exact ⟨min r δ₁, lt_min hr0 hδ₁, min_le_right _ _, fun z hz => h3 ⟨ball_subset_ball (min_le_left _ _) hz.1, ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩⟩
  have s1 : Hd δ₂ ⊆ Hd δ₁ := fun z hz => ⟨ball_subset_ball hδ₂₁ hz.1, hz.2⟩
  have s2 : halfDisk δ₂ ⊆ halfDisk δ₁ := fun z hz => ⟨hz.1, ball_subset_ball hδ₂₁ hz.2⟩
  have hoff : ∀ z ∈ halfDisk δ₂, sm e x z ∉ range a.pos := by
    rintro z hz ⟨s, hs⟩
    by_cases h : s ∈ Ioo (σ t₁) (σ t₂)
    · obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc A.lt.le (T.cont.mono fun r hr => ht.trans hr.1) (Ioo_subset_Icc_self h)
      refine c5 z (s2 hz) ?_
      rw [A.tr, ← hs, ← hrs, ← T.eq r (ht.trans hr.1)]
      exact mem_image_of_mem _ (mem_image_of_mem _ hr)
    · exact hfar z (hd_sub hz) ⟨s, h, hs⟩
  obtain ⟨δ, hδ, hδ₂', h3⟩ := typ ha hc ec hac hδ₂ (c1.mono s1) (c2.mono s2) (c3.mono s2) hoff
    (fun y _ => by rw [hreal, T.eq _ (hge _)]; exact mem_range_self _) (by rw [h0]; exact h1) (by rw [h0]; exact h2)
  have hcl2 : ∀ y : ℝ, |y| < δ → sm e x y = a.pos ((fun y => σ (k (x + y))) y) := fun y _ => by rw [hreal, T.eq _ (hge _)]
  have hsh : ∀ y ∈ Ioo (x - δ) (x + δ), y - x ∈ Ioo (-δ) δ := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨δ, hδ, h3.imp ?_ fun h => ?_⟩
  · rintro ⟨l, y₀, G, b1, b2, b3, b4⟩
    refine ⟨l, y₀, G, b1, b2, b3, fun y hy y' hy' hlt => ?_⟩
    have := b4 _ hcl2 (hsh y hy) (hsh y' hy') (by linarith)
    simp only [add_sub_cancel] at this
    exact (hσm (hge _) (hge _)).1 this
  · intro y hy y' hy' hlt
    have := h _ hcl2 (hsh y hy) (hsh y' hy') (by linarith)
    simp only [add_sub_cancel] at this
    exact (hσm (hge _) (hge _)).1 this

end IGBlueprint.Lib.N53_1Fin
