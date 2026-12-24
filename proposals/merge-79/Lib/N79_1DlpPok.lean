import IGBlueprint.Lib.N5_3FinMeanEx
import IGBlueprint.Lib.N5_3FinGap
import IGBlueprint.Lib.N14_1TransitionBoundary
import IGBlueprint.Lib.N79_1DlpInv

/-!
# Node 79.1, change of coordinates in a pocket: the pocket behind a contact

Half plane only. The simple chord `c` meets the ray of the side `σ` at the time `s₁` in `z₀` and there is no contact just beyond `z₀`. Then the pocket of a
point `q` just beyond `z₀` begins at `z₀` (`entry_at`), and near the root its chart (`F`) is read off: `chart_near`, `chart_ray`, `chart_arc`,
`branch_near`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N3_2 (heightOf height_real height_infty real_height_lt)

variable {c y : Curve} {P : Pocket} {σ : Side} {z₀ q s₁ : ℝ}

theorem abs_side {σ : Side} {x : ℝ} (h : 0 ≤ σ.sign * x) : |x| = σ.sign * x := by
  cases σ
  · simp only [Side.sign] at h ⊢; rw [abs_of_nonpos (by linarith)]; ring
  · simp only [Side.sign] at h ⊢; rw [abs_of_nonneg (by linarith)]; ring

/-- **The pocket begins at the contact.** -/
theorem entry_at (hc : Good c) (hP : P.ofChord c) (hs : P.side = σ) (h0 : 0 < σ.sign * z₀) (hs₁ : s₁ ∈ unitInterval) (e₁ : c.run s₁ = realPt z₀)
    (hq : σ.sign * z₀ < σ.sign * q) (free : ∀ u : ℝ, σ.sign * z₀ < σ.sign * u → σ.sign * u ≤ σ.sign * q → realPt u ∉ c.trace)
    (hb : realPt q ∈ P.base) : P.first = s₁ := by
  have m₁ : s₁ ∈ contacts σ c := ⟨hs₁, by
    show c.run s₁ ∈ shore σ
    rw [e₁]; exact subset_closure ⟨z₀, h0, rfl⟩⟩
  obtain ⟨mf, ml⟩ := left_contacts hP hs
  have hh : heightOf (realPt q) ∈ Ioo (heightOf (c.run P.first)) (heightOf (c.run P.last)) := by
    rw [← height_base hc hP hs]; exact mem_image_of_mem _ hb
  have hzq : heightOf (realPt z₀) < heightOf (realPt q) := height_abs (by rw [abs_side h0.le, abs_side (h0.trans hq).le]; exact hq)
  have mono := contact_order (σ := σ) hc
  have lt_last : s₁ < P.last := (mono.lt_iff_lt m₁ ml).1 (by show heightOf (c.run s₁) < _; rw [e₁]; exact hzq.trans hh.2)
  have le_first : s₁ ≤ P.first := not_lt.1 fun h => disjoint_left.1 (gap_left hc hP hs) ⟨h, lt_last⟩ m₁
  refine (le_first.lt_or_eq.resolve_left fun h => ?_).symm
  have h2 : heightOf (c.run s₁) < heightOf (c.run P.first) := mono m₁ mf h
  rcases shore_cases mf.2 with e | ⟨u, hu, e⟩
  · have h3 := hh.1
    rw [e, height_infty] at h3
    exact h3.not_gt (real_height_lt q)
  · have lt_abs' : ∀ {a b : ℝ}, 0 ≤ σ.sign * a → 0 ≤ σ.sign * b → heightOf (realPt a) < heightOf (realPt b) → σ.sign * a < σ.sign * b := by
      intro a b ha hb h
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h4 | h4
      · exact h.not_gt (height_abs (by rw [abs_side ha, abs_side hb]; exact h4))
      · rw [abs_inj ha hb (by rw [abs_side ha, abs_side hb]; exact h4.symm)] at h
        exact h.ne rfl
    refine free u (lt_abs' h0.le hu ?_) (lt_abs' hu (h0.trans hq).le ?_).le (e ▸ ⟨P.first, mf.1, rfl⟩)
    · rw [← e, ← e₁]; exact h2
    · rw [← e]; exact hh.1

/-- What is known at the entry. -/
structure Ent (c : Curve) (P : Pocket) (z₀ : ℝ) : Prop where
  good : Good c
  pocket : P.ofChord c
  start : c.run P.first = realPt z₀

theorem Ent.zero (h : Ent c P z₀) : P.chart (pt 0) = pt (z₀ : ℂ) := (chart_zero h.pocket).trans h.start

theorem Ent.val0 (h : Ent c P z₀) : localCoord P.chart 0 = z₀ := by
  show value (P.chart (pt 0)) = _
  rw [h.zero]; rfl

/-- Near the root the chart is finite, continuous and close to the entry. -/
theorem chart_near (h : Ent c P z₀) : ∃ δ > (0:ℝ), ContinuousOn (localCoord P.chart) (QuantumZipper.Hbar ∩ ball (0:ℂ) δ) ∧
    ∀ ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, P.chart (pt ζ) = pt (localCoord P.chart ζ) := by
  have hcont : ContinuousOn (fun ζ : ℂ => P.chart (pt ζ)) QuantumZipper.Hbar := by
    have h1 : ContinuousOn P.chart (closure half) := h.pocket.2.2.2.2.1.1.1.2
    exact h1.comp OnePoint.continuous_coe.continuousOn fun z hz => N14_1.mem_closure_half_of_im hz
  have h0 : (0:ℂ) ∈ QuantumZipper.Hbar := show (0:ℝ) ≤ (0:ℂ).im by simp
  have hopen : IsOpen {p : Sph | p ≠ pole} := isOpen_compl_singleton
  have hev : ∀ᶠ ζ in 𝓝[QuantumZipper.Hbar] (0:ℂ), P.chart (pt ζ) ≠ pole :=
    (hcont 0 h0).eventually (hopen.mem_nhds (by show P.chart (pt 0) ≠ pole; rw [h.zero]; exact OnePoint.coe_ne_infty _))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have fin : ∀ ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, P.chart (pt ζ) = pt (localCoord P.chart ζ) := fun ζ hζ =>
    (N17_2Chart.pt_value (hsub ⟨hζ.2, hζ.1⟩)).symm
  refine ⟨δ, hδ, ?_, fin⟩
  refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
  exact (hcont.mono inter_subset_left).congr fun ζ hζ => (fin ζ hζ).symm

/-- Close to the entry. -/
theorem chart_close (h : Ent c P z₀) {η : ℝ} (hη : 0 < η) : ∃ δ > (0:ℝ), ∀ ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, ‖localCoord P.chart ζ - z₀‖ < η := by
  obtain ⟨δ, hδ, hc, -⟩ := chart_near h
  have h0 : (0:ℂ) ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := ⟨show (0:ℝ) ≤ (0:ℂ).im by simp, mem_ball_self hδ⟩
  have h1 := hc 0 h0
  rw [ContinuousWithinAt, h.val0] at h1
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h1 (ball_mem_nhds _ hη))
  refine ⟨min δ ε, lt_min hδ hε, fun ζ hζ => mem_ball_iff_norm.1 (hsub ⟨ball_subset_ball (min_le_right _ _) hζ.2, hζ.1, ball_subset_ball (min_le_left _ _) hζ.2⟩)⟩

/-- Inside: off the chord and in the open half plane. -/
theorem chart_inside (hP : P.ofChord c) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    localCoord P.chart ζ ∈ QuantumZipper.H ∧ pt (localCoord P.chart ζ) ∉ c.trace := by
  have h1 := N6_6Region.dom_in hP (dom_pt hP hζ).2
  exact ⟨N4_5.mem_H_of_pt h1.1, h1.2⟩

/-- On the ray of the pocket the chart is real. -/
theorem chart_ray (hP : P.ofChord c) {x : ℝ} (hx : x ∈ P.side.ray) : (localCoord P.chart (x:ℂ)).im = 0 := by
  rw [(coord_base hP hx).2.1]; simp

/-- A simple curve comes back near a point of itself only at near times. -/
theorem time_close (hc : c.Simple) {s : ℝ} (hs : s ∈ unitInterval) {w : ℂ} (e : c.run s = pt w) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0:ℝ), ∀ v ∈ unitInterval, ∀ z : ℂ, c.run v = pt z → ‖z - w‖ < r → |v - s| < η := by
  set K := c.run '' (unitInterval \ ball s η) with hK
  have hKc : IsClosed K := ((isCompact_Icc.diff isOpen_ball).image (N17_2Window.continuous_run c)).isClosed
  have hn : pt w ∉ K := by
    rintro ⟨v, hv, h⟩
    have := hc hv.1 hs (h.trans e.symm)
    exact hv.2 (this ▸ mem_ball_self hη)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage OnePoint.continuous_coe) w hn
  refine ⟨r, hr, fun v hv z h1 h2 => ?_⟩
  by_contra h3
  exact hsub (mem_ball_iff_norm.2 h2) (show pt z ∈ K from h1 ▸ ⟨v, ⟨hv, fun h4 => h3 (by rwa [mem_ball, Real.dist_eq] at h4)⟩, rfl⟩)

/-- On the other ray, and at the root, the chart runs along the chord just after the entry. -/
theorem chart_arc (h : Ent c P z₀) {η : ℝ} (hη : 0 < η) : ∃ δ > (0:ℝ), ∀ x : ℝ, |x| < δ → x ∉ P.side.ray →
    ∃ s ∈ Ico P.first (P.first + η), s ∈ unitInterval ∧ c.run s = pt (localCoord P.chart (x:ℂ)) := by
  obtain ⟨hf, hfl, hl, -⟩ := id h.pocket
  have fI : P.first ∈ unitInterval := ⟨hf, hfl.le.trans hl⟩
  obtain ⟨r, hr, hclose⟩ := time_close h.good.1 fI h.start hη
  obtain ⟨δ₁, hδ₁, near⟩ := chart_close h hr
  obtain ⟨δ₂, hδ₂, -, fin⟩ := chart_near h
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hn => ?_⟩
  have xb : ∀ δ' : ℝ, |x| < δ' → (x:ℂ) ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ' := fun δ' h' =>
    ⟨show (0:ℝ) ≤ (x:ℂ).im by simp, by rw [mem_ball_zero_iff, Complex.norm_real]; exact h'⟩
  have ne := near _ (xb δ₁ (hx.trans_le (min_le_left _ _)))
  have fx := fin _ (xb δ₂ (hx.trans_le (min_le_right _ _)))
  rcases eq_or_ne x 0 with rfl | hx0
  · refine ⟨P.first, ⟨le_rfl, by linarith⟩, fI, ?_⟩
    rw [h.start, Complex.ofReal_zero, h.val0]; rfl
  have hopp : x ∈ P.side.opp.ray := by
    show 0 < P.side.opp.sign * x
    have h1 : ¬ 0 < P.side.sign * x := hn
    rw [N6_6.opp_sign]
    have h2 : P.side.sign * x ≠ 0 := mul_ne_zero (N6_6Pocket.sign_ne_zero _) hx0
    have := lt_of_le_of_ne (not_lt.1 h1) h2
    linarith
  have hmem : P.chart (realPt x) ∈ (P.arc c).openTrace := by
    rw [← h.pocket.2.2.2.2.2.2.2.1]; exact mem_image_of_mem _ ⟨x, hopp, rfl⟩
  change _ ∈ (c.part P.first P.last).openTrace at hmem
  rw [N4_5B.openTrace_part h.good.1 hf hfl hl] at hmem
  obtain ⟨u, hu, e⟩ := hmem
  have hd := sub_pos.2 hfl
  have h3 : P.first + (P.last - P.first) * u ∈ Ioo P.first P.last := ⟨lt_add_of_pos_right _ (mul_pos hd hu.1), by nlinarith [mul_lt_mul_of_pos_left hu.2 hd]⟩
  have sI : P.first + (P.last - P.first) * u ∈ unitInterval := ⟨hf.trans h3.1.le, h3.2.le.trans hl⟩
  have e' : c.run (P.first + (P.last - P.first) * u) = pt (localCoord P.chart (x:ℂ)) := e.trans fx
  have h4 := hclose _ sI _ e' ne
  exact ⟨_, ⟨h3.1.le, by have := (abs_lt.1 h4).2; linarith⟩, sI, e'⟩

/-- **The branch near its start** runs along the second curve just after its passage through the entry. -/
theorem branch_near (h : Ent c P z₀) (hp : Pasted c y P.side) {s₂ : ℝ} (hs₂ : s₂ ∈ unitInterval) (e₂ : y.run s₂ = realPt z₀) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, pt ζ ∈ (P.branch y).trace →
      ∃ v ∈ Ico s₂ (s₂ + η), v ∈ unitInterval ∧ y.run v = pt (localCoord P.chart ζ) := by
  have hy := good_pasted hp
  obtain ⟨r, hr, hclose⟩ := time_close hy.1 hs₂ e₂ hη
  obtain ⟨δ₁, hδ₁, near⟩ := chart_close h hr
  obtain ⟨δ₂, hδ₂, -, fin⟩ := chart_near h
  obtain ⟨⟨h1, h2, -⟩, -⟩ := hp.2.2.2.1 P h.pocket rfl
  have ce : clk y P.entry = s₂ := by
    have h3 : P.entry = y.run s₂ := by rw [e₂]; exact h.zero
    rw [h3]; exact clk_run hy hs₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ζ hζ hm => ?_⟩
  have ne := near ζ ⟨hζ.1, ball_subset_ball (min_le_left _ _) hζ.2⟩
  have fx := fin ζ ⟨hζ.1, ball_subset_ball (min_le_right _ _) hζ.2⟩
  have h3 : P.chart (pt ζ) ∈ y.run '' Icc (clk y P.entry) (clk y P.exit) := by
    rw [← branch_run hp h.pocket rfl]; exact mem_image_of_mem _ hm
  obtain ⟨v, hv, e⟩ := h3
  rw [ce] at hv
  have vI : v ∈ unitInterval := ⟨hs₂.1.trans hv.1, hv.2.trans (N17_2Step.firstTime_spec h2).1.2⟩
  have h4 := hclose v vI _ (e.trans fx) ne
  exact ⟨v, ⟨hv.1, by have := (abs_lt.1 h4).2; linarith⟩, vI, e.trans fx⟩

end IGBlueprint.Lib.N79_1Dlp
