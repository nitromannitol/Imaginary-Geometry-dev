import IGBlueprint.Lib.N28_2FinPerScene
import IGBlueprint.Lib.N28_2FinPerSpot
import IGBlueprint.Lib.N28_2P1
import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.N25_6FinRed

/-!
# Node 28.2, piece P8a: tools for the step at one contact

`clock_inv`: the inverse of a clock, with the one-sided limits at the ends. `lands_transfer`, `ahead_transfer`: a chart for
a path is a chart for a path which follows it, with another wall. `exists_lift`: a chart has a lift. `chart_field`:
only the field in the image of the chart is read. `on_loop`, `near_time`: the returns of a passage after a
loop are on the loop, at loop times close to the loop time of a contact.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_2Fin (IsPath)

namespace IGBlueprint.Lib.N28_2P8a

/-! ### Clocks -/

theorem clock_inv {ω : ℝ → ℝ} {r₀ r₁ : ℝ} (h01 : r₀ < r₁) (hc : ContinuousOn ω (Icc r₀ r₁))
    (hm : StrictMonoOn ω (Icc r₀ r₁)) : ∃ T : ℝ → ℝ, (∀ v ∈ Icc (ω r₀) (ω r₁), T v ∈ Icc r₀ r₁ ∧ ω (T v) = v) ∧
      (∀ t ∈ Ioc r₀ r₁, Tendsto T (𝓝[<] (ω t)) (𝓝[<] t)) ∧ ∀ t ∈ Ico r₀ r₁, Tendsto T (𝓝[>] (ω t)) (𝓝[>] t) := by
  have hs : ∀ v ∈ Icc (ω r₀) (ω r₁), ∃ t ∈ Icc r₀ r₁, ω t = v := fun v hv => intermediate_value_Icc h01.le hc hv
  choose! T hT hT' using hs
  have m0 : r₀ ∈ Icc r₀ r₁ := ⟨le_rfl, h01.le⟩
  have m1 : r₁ ∈ Icc r₀ r₁ := ⟨h01.le, le_rfl⟩
  refine ⟨T, fun v hv => ⟨hT v hv, hT' v hv⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have ht' : t ∈ Icc r₀ r₁ := Ioc_subset_Icc_self ht
    refine (nhdsLT_basis t).tendsto_right_iff.2 fun l hl => ?_
    have hl' : max l r₀ ∈ Icc r₀ r₁ := ⟨le_max_right _ _, max_le (hl.le.trans ht.2) h01.le⟩
    have hlt : max l r₀ < t := max_lt hl ht.1
    filter_upwards [Ioo_mem_nhdsLT (hm hl' ht' hlt)] with v hv
    have hvI : v ∈ Icc (ω r₀) (ω r₁) := ⟨(hm.monotoneOn m0 hl' hl'.1).trans hv.1.le,
      hv.2.le.trans (hm.monotoneOn ht' m1 ht.2)⟩
    have h1 := hv; rw [← hT' v hvI] at h1
    exact ⟨(le_max_left _ _).trans_lt ((hm.lt_iff_lt hl' (hT v hvI)).1 h1.1), (hm.lt_iff_lt (hT v hvI) ht').1 h1.2⟩
  · have ht' : t ∈ Icc r₀ r₁ := Ico_subset_Icc_self ht
    refine (nhdsGT_basis t).tendsto_right_iff.2 fun l hl => ?_
    have hl' : min l r₁ ∈ Icc r₀ r₁ := ⟨le_min (ht.1.trans hl.le) h01.le, min_le_right _ _⟩
    have hlt : t < min l r₁ := lt_min hl ht.2
    filter_upwards [Ioo_mem_nhdsGT (hm ht' hl' hlt)] with v hv
    have hvI : v ∈ Icc (ω r₀) (ω r₁) := ⟨(hm.monotoneOn m0 ht' ht.1).trans hv.1.le,
      hv.2.le.trans (hm.monotoneOn hl' m1 hl'.2)⟩
    have h1 := hv; rw [← hT' v hvI] at h1
    exact ⟨(hm.lt_iff_lt ht' (hT v hvI)).1 h1.1, ((hm.lt_iff_lt (hT v hvI) hl').1 h1.2).trans_le (min_le_left _ _)⟩

/-- An arc in another clock. -/
theorem image_clock {ω : ℝ → ℝ} {r₀ r₁ : ℝ} (hc : ContinuousOn ω (Icc r₀ r₁))
    (hm : StrictMonoOn ω (Icc r₀ r₁)) {p q : ℝ → ℂ} (hq : ∀ r ∈ Icc r₀ r₁, q (ω r) = p r) {x y : ℝ} (hx : r₀ ≤ x)
    (hxy : x ≤ y) (hy : y ≤ r₁) : q '' Ioc (ω x) (ω y) = p '' Ioc x y ∧ q '' Icc (ω x) (ω y) = p '' Icc x y ∧
      q '' Ioo (ω x) (ω y) = p '' Ioo x y := by
  have hsub : Icc x y ⊆ Icc r₀ r₁ := Icc_subset_Icc hx hy
  have mx : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have my : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  have hsurj : ∀ v ∈ Icc (ω x) (ω y), ∃ r ∈ Icc x y, ω r = v := fun v hv =>
    intermediate_value_Icc hxy (hc.mono hsub) hv
  refine ⟨?_, ?_, ?_⟩
  · ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hsurj v (Ioc_subset_Icc_self hv)
      exact ⟨r, ⟨(hm.lt_iff_lt (hsub mx) (hsub hr)).1 hv.1, hr.2⟩, (hq r (hsub hr)).symm⟩
    · rintro ⟨r, hr, rfl⟩
      have hr' := Ioc_subset_Icc_self hr
      exact ⟨ω r, ⟨hm (hsub mx) (hsub hr') hr.1, hm.monotoneOn (hsub hr') (hsub my) hr.2⟩, hq r (hsub hr')⟩
  · ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hsurj v hv
      exact ⟨r, hr, (hq r (hsub hr)).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨ω r, ⟨hm.monotoneOn (hsub mx) (hsub hr) hr.1, hm.monotoneOn (hsub hr) (hsub my) hr.2⟩, hq r (hsub hr)⟩
  · ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hsurj v (Ioo_subset_Icc_self hv)
      exact ⟨r, ⟨(hm.lt_iff_lt (hsub mx) (hsub hr)).1 hv.1, (hm.lt_iff_lt (hsub hr) (hsub my)).1 hv.2⟩,
        (hq r (hsub hr)).symm⟩
    · rintro ⟨r, hr, rfl⟩
      have hr' := Ioo_subset_Icc_self hr
      exact ⟨ω r, ⟨hm (hsub mx) (hsub hr') hr.1, hm (hsub hr') (hsub my) hr.2⟩, hq r (hsub hr')⟩

/-! ### Charts for a path which follows -/

theorem cell_between {D E W A : Set ℂ} {u : ℂ} (h1 : A ⊆ W) (h2 : W ⊆ E) (h : cellOf D E u = cellOf D A u) :
    cellOf D W u = cellOf D E u :=
  Subset.antisymm (h ▸ connectedComponentIn_mono _ (sdiff_subset_sdiff_right h1))
    (connectedComponentIn_mono _ (sdiff_subset_sdiff_right h2))

variable {D E W : Set ℂ} {u : ℂ} {N : Nest} {e : Side} {p q : ℝ → ℂ} {τ : ℝ} {χ : ℂ → ℂ} {ω : ℝ → ℝ} {r₀ r₁ : ℝ}

/-- **A chart at a landing for the path which follows.** -/
theorem lands_transfer (h : Lands D E u N e p τ χ) (hcell : cellOf D W u = cellOf D E u)
    (hW : ∀ x ∈ N.outer.flat, χ x ∈ W) (hc : ContinuousOn ω (Icc r₀ r₁)) (hm : StrictMonoOn ω (Icc r₀ r₁))
    (hq : ∀ r ∈ Icc r₀ r₁, q (ω r) = p r) (hτ : τ ∈ Ioo r₀ r₁) : Lands D W u N e q (ω τ) χ := by
  have h01 := hτ.1.trans hτ.2
  obtain ⟨T, hT, hTl, hTr⟩ := clock_inv h01 hc hm
  have hτ' := Ioo_subset_Icc_self hτ
  have m0 : r₀ ∈ Icc r₀ r₁ := ⟨le_rfl, h01.le⟩
  have m1 : r₁ ∈ Icc r₀ r₁ := ⟨h01.le, le_rfl⟩
  have key : ∀ v ∈ Icc (ω r₀) (ω r₁), p (T v) = q v := fun v hv => by
    rw [← hq _ (hT v hv).1, (hT v hv).2]
  obtain ⟨x, hx, hx'⟩ := h.back
  obtain ⟨y, hy, hy'⟩ := h.fwd
  refine ⟨h.holo, hcell ▸ h.bij, h.base, h.cont, h.inj, h.maps, hW, ⟨x ∘ T, hx.comp (hTl τ (Ioo_subset_Ioc_self hτ)), ?_⟩,
    ⟨y ∘ T, hy.comp (hTr τ (Ioo_subset_Ico_self hτ)), ?_⟩, ?_⟩
  · filter_upwards [(hTl τ (Ioo_subset_Ioc_self hτ)).eventually hx', Ioo_mem_nhdsLT (hm m0 hτ' hτ.1)] with v h1 h2
    exact ⟨h1.1, h1.2.trans (key v ⟨h2.1.le, h2.2.le.trans (hm hτ' m1 hτ.2).le⟩)⟩
  · filter_upwards [(hTr τ (Ioo_subset_Ico_self hτ)).eventually hy', Ioo_mem_nhdsGT (hm hτ' m1 hτ.2)] with v h1 h2
    exact ⟨h1.1, h1.2.trans (key v ⟨(hm m0 hτ' hτ.1).le.trans h2.1.le, h2.2.le⟩)⟩
  · have h1 : Tendsto ω (𝓝[>] τ) (𝓝[>] (ω τ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((hc.continuousAt (Icc_mem_nhds hτ.1 hτ.2)).tendsto).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hτ.2] with r hr
      exact hm hτ' ⟨hτ'.1.trans hr.1.le, hr.2.le⟩ hr.1
    refine h1.frequently (p := fun v => q v ∈ cellOf D W u) ?_
    refine (h.enters.and_eventually (Ioo_mem_nhdsGT hτ.2)).mono fun r hr => ?_
    rw [hq r ⟨hτ'.1.trans hr.2.1.le, hr.2.2.le⟩, hcell]
    exact hr.1

/-- **A chart with the arc ahead for the path which follows**, up to the time of the contact only. -/
theorem ahead_transfer {a₁ a₂ : ℝ → ℂ} {y y₀ y₁ : ℝ} {σ : ℝ → ℝ} (h : Ahead D E u N e p r₁ χ a₁ y)
    (hcell : cellOf D W u = cellOf D E u) (hW : ∀ x ∈ N.outer.flat, χ x ∈ W) (h01 : r₀ < r₁)
    (hc : ContinuousOn ω (Icc r₀ r₁)) (hm : StrictMonoOn ω (Icc r₀ r₁)) (hq : ∀ r ∈ Icc r₀ r₁, q (ω r) = p r)
    (hy : y ∈ Ico y₀ y₁) (hc' : ContinuousOn σ (Icc y₀ y₁)) (hm' : StrictMonoOn σ (Icc y₀ y₁))
    (hq' : ∀ r ∈ Icc y₀ y₁, a₂ (σ r) = a₁ r) : Ahead D W u N e q (ω r₁) χ a₂ (σ y) := by
  obtain ⟨T, hT, hTl, -⟩ := clock_inv h01 hc hm
  obtain ⟨T', hT', -, hTr⟩ := clock_inv (hy.1.trans_lt hy.2) hc' hm'
  have m0 : r₀ ∈ Icc r₀ r₁ := ⟨le_rfl, h01.le⟩
  have m1 : r₁ ∈ Icc r₀ r₁ := ⟨h01.le, le_rfl⟩
  have n0 : y₀ ∈ Icc y₀ y₁ := ⟨le_rfl, (hy.1.trans_lt hy.2).le⟩
  have n1 : y₁ ∈ Icc y₀ y₁ := ⟨(hy.1.trans_lt hy.2).le, le_rfl⟩
  have hy' := Ico_subset_Icc_self hy
  obtain ⟨x, hx, hx'⟩ := h.back
  obtain ⟨z, hz, hz'⟩ := h.ahead
  refine ⟨h.holo, hcell ▸ h.bij, h.base, h.cont, h.inj, h.maps, hW, ⟨x ∘ T, hx.comp (hTl r₁ ⟨h01, le_rfl⟩), ?_⟩,
    ⟨z ∘ T', hz.comp (hTr y hy), ?_⟩⟩
  · filter_upwards [(hTl r₁ ⟨h01, le_rfl⟩).eventually hx', Ioo_mem_nhdsLT (hm m0 m1 h01)] with v h1 h2
    obtain ⟨h3, h4⟩ := hT v (Ioo_subset_Icc_self h2)
    exact ⟨h1.1, h1.2.trans (by rw [← hq _ h3, h4])⟩
  · filter_upwards [(hTr y hy).eventually hz', Ioo_mem_nhdsGT (hm' hy' n1 hy.2)] with v h1 h2
    obtain ⟨h3, h4⟩ := hT' v ⟨(hm'.monotoneOn n0 hy' hy.1).trans h2.1.le, h2.2.le⟩
    exact ⟨h1.1, h1.2.trans (by rw [← hq' _ h3, h4])⟩

/-! ### Lifts and fields -/

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem exists_lift (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) : ∃ α, Lift H χ α := by
  have hne : ∀ z ∈ H, deriv χ z ≠ 0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H hd hi hz
  obtain ⟨ℓ, h1, h2⟩ := N29_5Fin.exists_log_convex (convex_halfSpace_im_gt 0) isOpen_H
    ⟨Complex.I, by show 0 < Complex.I.im; simp⟩ (hd.deriv isOpen_H).continuousOn hne
  refine ⟨fun z => (ℓ z).im, Complex.continuous_im.comp_continuousOn h1, fun z hz => ⟨hne z hz, ?_⟩⟩
  rw [← h2 z hz, Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem middle_sub (hN : N.valid) : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1

/-- A chart field only reads the field in the image of the chart. -/
theorem chart_field {O V : Window} (hOV : O ≤ V) (hN : N.valid) (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H)
    (hm : MapsTo χ H (points O)) {α : ℂ → ℝ} (hα : Lift H χ α) (σ : ℝ) (g : Fld V) :
    coordField N.middle.inside χ α σ (restrictField O g) = coordField N.middle.inside χ α σ g :=
  N25_6Fin.pullAdd_restr (hd.mono (middle_sub hN)) (hi.mono (middle_sub hN)) (hm.mono_left (middle_sub hN)) hOV
    (continuousOn_const.mul (hα.1.mono (middle_sub hN))) g

/-! ### Returns after a loop -/

variable {a : Passage} {t S : ℝ}

/-- The closure of the outside adds only points of the set. -/
theorem outer_closure {C : Set ℂ} (hC : IsClosed C) {z : ℂ} (hz : z ∈ closure (outer C)) (hzC : z ∉ C) :
    z ∈ outer C := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hC.isOpen_compl z hzC
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.1 hz ε hε
  obtain ⟨U, h1, h2, h3, h4⟩ := hw
  exact ⟨U ∪ ball z ε, union_subset h1 hb, h2.union w h3 (by rwa [mem_ball, dist_comm])
    (convex_ball z ε).isPreconnected, Or.inr (mem_ball_self hε), fun hbd => h4 (hbd.subset subset_union_left)⟩

/-- **A return after the loop is on the loop.** -/
theorem on_loop {u : ℝ} (pa : IsPath a) (hP : PastLoop a u t S) {w z : ℝ} (hw : w ∈ Icc t S) (hz : z < w)
    (he : a.pos w ∈ a.earlier z) : a.pos w ∈ a.pos '' Icc u t := by
  have hut := hP.loop.lt
  have htI : t ∈ a.I := hP.loop.sub ⟨hut.le, le_rfl⟩
  have hSI : Icc t S ⊆ a.I := pa.ord.out htI hP.mem
  rcases hw.1.eq_or_lt with h | h
  · rw [← h]; exact mem_image_of_mem _ ⟨hut.le, le_rfl⟩
  have h1 : a.pos w ∈ a.earlier t := by
    by_cases hzt : z ≤ t
    · exact closure_mono (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hzt))) he
    push Not at hzt
    have hcl : IsClosed (a.pos '' Icc t z) := (isCompact_Icc.image_of_continuousOn
      (pa.contIcc htI (hSI ⟨hzt.le, hz.le.trans hw.2⟩))).isClosed
    have hsub : a.pos '' (a.I ∩ Iic z) ⊆ a.earlier t ∪ a.pos '' Icc t z := by
      rintro _ ⟨r, hr, rfl⟩
      rcases le_total r t with h2 | h2
      · exact Or.inl (subset_closure ⟨r, ⟨hr.1, h2⟩, rfl⟩)
      · exact Or.inr ⟨r, ⟨h2, hr.2⟩, rfl⟩
    rcases closure_minimal hsub (isClosed_closure.union hcl) he with h2 | ⟨r, hr, h2⟩
    · exact h2
    · exact absurd (hP.inj ⟨hr.1, (hr.2.trans hz.le).trans hw.2⟩ hw h2) (hr.2.trans_lt hz).ne
  have h2 := hP.loop.future w (hSI hw) h
  by_contra hcon
  have hC : IsClosed (a.pos '' Icc u t) := (isCompact_Icc.image_of_continuousOn
    (pa.cont.mono hP.loop.sub)).isClosed
  exact Set.disjoint_left.1 hP.loop.past h1 (outer_closure hC h2 hcon)

/-- **Contacts shortly before a contact have loop times shortly before its loop time.** -/
theorem near_time {u : ℝ} (pa : IsPath a) (hP : PastLoop a u t S) {s y y₀ : ℝ} (hs : s ∈ Ioo t S) (hy : y ∈ Ico u t)
    (he : a.pos s = a.pos y) (hy₀ : y₀ < y) :
    ∃ ε > 0, ∀ r ∈ Ioo (s - ε) s, t < r → ∀ y' ∈ Icc u t, a.pos r = a.pos y' → y₀ < y' ∧ y' < y := by
  have hut := hP.loop.lt
  have htI : t ∈ a.I := hP.loop.sub ⟨hut.le, le_rfl⟩
  have hsI : s ∈ a.I := pa.ord.out htI hP.mem (Ioo_subset_Icc_self hs)
  have hK : IsClosed (a.pos '' Icc u y₀) := (isCompact_Icc.image_of_continuousOn
    (pa.cont.mono fun r hr => hP.loop.sub ⟨hr.1, (hr.2.trans hy₀.le).trans hy.2.le⟩)).isClosed
  have hnot : a.pos s ∉ a.pos '' Icc u y₀ := by
    rintro ⟨r, hr, h1⟩
    have h2 := hP.loop.inj ⟨hr.1, (hr.2.trans_lt hy₀).trans hy.2⟩ hy (h1.trans he)
    exact (hr.2.trans_lt hy₀).ne h2
  have hct : ContinuousAt a.pos s := N28_2Fin.localArc_cont (pa.arc s hsI)
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (hct.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hnot))
  refine ⟨ε, hε, fun r hr hrt y' hy' h2 => ⟨?_, ?_⟩⟩
  · by_contra hcon
    have h3 : r ∈ ball s ε := by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
    exact h1 h3 ⟨y', ⟨hy'.1, not_lt.1 hcon⟩, h2.symm⟩
  · exact (hP.order r ⟨hrt, (hr.2.trans hs.2).le⟩ s ⟨hs.1, hs.2.le⟩ y' hy' y ⟨hy.1, hy.2.le⟩ h2 he).2.2 hr.2

end IGBlueprint.Lib.N28_2P8a
