import IGBlueprint.Lib.N58_1FinLin
import IGBlueprint.Lib.N28_1FinRadGood

/-!
# Node 58.1, the step `SkipStep`: an interval of points is cut off at the fusion

`core`: if from a time `s` on the tip misses the circle point of a mark up to `s + σ`, and the point is free before, then an interval of circle
points is free before `s + σ` and untouched at `s + σ`: the lines which end near the mark at `s`, followed by the lines of the neighbours of the
mark. `skipStep`: this applies at a rational time shortly before the first full fusion.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_3Fin IGBlueprint.Lib.N38_3Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N28_1Fin (allGen_shift)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.RadialChordal (MarkFlow)

variable {W P Q : Angle}

/-- Two lines which are apart at the end are apart at the start. -/
theorem start_lt {w x y : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hx : Flow w x T) (hy : Flow w y T) (h : x T < y T) : x 0 < y 0 := by
  have := back hT hx.cont hy.cont hx.int hy.int (fun a ha => hx.sub ha.1 ha.2 le_rfl) (fun a ha => hy.sub ha.1 ha.2 le_rfl)
    (by filter_upwards [hx.off, hy.off] with r h1 h2 hr h3
        exact N34_5Fin.cot_anti (by linarith [(h1 hr).1]) (by linarith) (by linarith [(h2 hr).2])) h 0 ⟨le_rfl, hT⟩
  linarith

/-- The start of a line on `[0, T]` is free at every time up to `T`. -/
theorem free_of_mark (hA : AllGen W) {T t : ℝ≥0} (ht : t ≤ T) {θ : ℝ → ℝ} (hd : MarkFlow W T θ)
    (hg : ∀ r ∈ Icc (0 : ℝ) T, θ r - W r.toNNReal ∈ Ioo 0 (2 * π)) : Free W t (θ 0) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
  have hd' : MarkFlow W t θ := fun r hr => (hd r (hsub hr)).mono hsub
  have hθ : ContinuousOn θ (Icc 0 (t : ℝ)) := fun r hr => (hd' r hr).continuousWithinAt
  have hc : ContinuousOn (fun r => θ r - W r.toNNReal) (Icc 0 (t : ℝ)) :=
    hθ.sub (hA.cont.comp continuous_real_toNNReal).continuousOn
  obtain ⟨ε, hε, h⟩ := gap_unif t.coe_nonneg hc fun r hr => hg r (hsub hr)
  exact free_of_line hA hε hd' h

/-- A mark is free after the time `s` while its gap stays inside the sheet. -/
theorem mark_free (hA : AllGen W) {M : Angle} (hM : Continuous M) {s v : ℝ≥0}
    (hF : Flow (fun r => W r.toNNReal) (fun r => M r.toNNReal) (s + v : ℝ≥0))
    (hg : ∀ t ∈ Icc s (s + v), M t - W t ∈ Ioo 0 (2 * π)) : Free (shiftW W s) v (M s) := by
  have hw : Continuous fun r : ℝ => W r.toNNReal := hA.cont.comp continuous_real_toNNReal
  have hm : Continuous fun r : ℝ => M r.toNNReal := hM.comp continuous_real_toNNReal
  have hin : ∀ r ∈ Icc (s : ℝ) (s + v : ℝ≥0), M r.toNNReal - W r.toNNReal ∈ Ioo 0 (2 * π) := fun r hr =>
    hg _ ⟨NNReal.le_toNNReal_of_coe_le hr.1, Real.toNNReal_le_iff_le_coe.2 hr.2⟩
  have hsv : ((s + v : ℝ≥0) : ℝ) = s + v := NNReal.coe_add _ _
  obtain ⟨ε, hε, h⟩ := gap_unif (g := fun u => M ((s : ℝ) + u).toNNReal - W ((s : ℝ) + u).toNNReal) v.coe_nonneg
    (((hm.sub hw).comp (continuous_const.add continuous_id)).continuousOn)
    (fun u hu => hin _ ⟨by linarith [hu.1], by rw [hsv]; linarith [hu.2]⟩)
  have hd := fun r (hr : r ∈ Icc (s : ℝ) (s + v : ℝ≥0)) => hF.deriv hw.continuousOn (a := s) ⟨s.2, by rw [hsv]; linarith [v.2]⟩ hε.1
    (show 2 * π - ε < 2 * π by linarith [hε.1]) (fun r hr => by
      have := h (r - s) ⟨by linarith [hr.1], by have := hr.2; rw [hsv] at this; linarith⟩
      simpa using this) hr
  have key := free_of_line (allGen_shift hA s) (t := v) (θ := fun u => M ((s : ℝ) + u).toNNReal) hε (fun u hu => by
    have hmem : (s : ℝ) + u ∈ Icc (s : ℝ) (s + v : ℝ≥0) := ⟨by linarith [hu.1], by rw [hsv]; linarith [hu.2]⟩
    have h1 := (hd _ hmem).scomp u (((hasDerivAt_id u).const_add (s : ℝ)).hasDerivWithinAt)
      (show MapsTo (fun u : ℝ => (s : ℝ) + id u) (Icc (0 : ℝ) v) (Icc (s : ℝ) (s + v : ℝ≥0)) from fun x hx =>
        ⟨by simp only [id]; linarith [hx.1], by rw [hsv]; simp only [id]; linarith [hx.2]⟩)
    rw [one_smul] at h1
    have h2 : shiftW W s u.toNNReal = W ((s : ℝ) + u).toNNReal := by rw [RadSew.toNNReal_add hu.1]; rfl
    rw [h2]; exact h1) (fun u hu => by
    have h2 : shiftW W s u.toNNReal = W ((s : ℝ) + u).toNNReal := by rw [RadSew.toNNReal_add hu.1]; rfl
    rw [h2]; exact h u hu)
  simpa using key

/-- An interval of angles contains an interval without a given circle point. -/
theorem trim {α β : ℝ} (h : α < β) (z : ℂ) : ∃ α' β', α' < β' ∧ Ioo α' β' ⊆ Ioo α β ∧ ∀ x ∈ Ioo α' β', z ≠ cis x := by
  by_cases hx : ∃ x ∈ Ioo α (min β (α + 1)), z = cis x
  · obtain ⟨x₀, hx₀, rfl⟩ := hx
    refine ⟨α, x₀, hx₀.1, Ioo_subset_Ioo_right (hx₀.2.le.trans (min_le_left _ _)), fun x hx he => ?_⟩
    have h1 := lt_of_lt_of_le hx₀.2 (min_le_right _ _)
    have h2 : Real.sin ((x₀ - x) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, Real.pi_gt_three])).ne'
    exact SW.cis_sub_ne h2 (sub_eq_zero.2 he)
  · push Not at hx
    exact ⟨α, min β (α + 1), lt_min h (by linarith), Ioo_subset_Ioo_right (min_le_left _ _), hx⟩

/-- **The core.** -/
theorem core (hA : AllGen W) (h : Marks2 W P Q) {s σ : ℝ≥0} (hσ : 0 < σ) {m : ℝ} (hPQ : P s < Q s) (hm : m = P s ∨ m = Q s)
    (hmiss : ∀ v ≤ σ, radialTip (shiftW W s) v ≠ cis m) (hfree : ∀ v < σ, Free (shiftW W s) v m) : Skip W (s + σ) := by
  have hA' := allGen_shift hA s
  have hpi := Real.pi_pos
  have hW := hA.cont
  have hw : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  obtain ⟨δ, hδ, hnear⟩ := near_free hA' hmiss hfree
  obtain ⟨l, u, hlu, hl, hu, hin⟩ : ∃ l u, l < u ∧ P s ≤ l ∧ u ≤ Q s ∧ ∀ x ∈ Ioo l u, |x - m| < δ := by
    rcases hm with rfl | rfl
    · refine ⟨P s, min (Q s) (P s + δ), lt_min hPQ (by linarith), le_rfl, min_le_left _ _, fun x hx => ?_⟩
      have := lt_of_lt_of_le hx.2 (min_le_right _ _)
      rw [abs_lt]; constructor <;> linarith [hx.1]
    · refine ⟨max (P s) (Q s - δ), Q s, max_lt hPQ (by linarith), le_max_left _ _, le_rfl, fun x hx => ?_⟩
      have := lt_of_le_of_lt (le_max_right _ _) hx.1
      rw [abs_lt]; constructor <;> linarith [hx.2]
  have hs0 := s.coe_nonneg
  have hline := fun ξ (h1 : P s < ξ) (h2 : ξ < Q s) => between_at (ξ := ξ) hs0 hw (h.flowP hW s) (h.flowQ hW s) (fun r _ => h.low _)
    (fun r _ => h.high _) (by simp only [Real.toNNReal_coe]; exact h1) (by simp only [Real.toNNReal_coe]; exact h2)
  -- three lines which end near the mark
  obtain ⟨ξ, hξ1, hξ2⟩ := exists_between hlu
  obtain ⟨ξ₁, h11, h12⟩ := exists_between hξ1
  obtain ⟨ξ₂, h21, h22⟩ := exists_between hξ2
  obtain ⟨θ, hθ, ε, hε, hd, hg⟩ := hline ξ (hl.trans_lt hξ1) (hξ2.trans_le hu)
  obtain ⟨θ₁, hθ₁, ε₁, hε₁, hd₁, hg₁⟩ := hline ξ₁ (hl.trans_lt h11) ((h12.trans hξ2).trans_le hu)
  obtain ⟨θ₂, hθ₂, ε₂, hε₂, hd₂, hg₂⟩ := hline ξ₂ (hl.trans_lt (hξ1.trans h21)) (h22.trans_le hu)
  have hio : ∀ {ε x : ℝ}, ε ∈ Ioo 0 π → x ∈ Icc ε (2 * π - ε) → x ∈ Ioo 0 (2 * π) := fun h1 h2 =>
    ⟨h1.1.trans_le h2.1, by linarith [h2.2, h1.1]⟩
  have F := flow_of_deriv hs0 hw.continuousOn hd fun r hr => hio hε (hg r hr)
  have F₁ := flow_of_deriv hs0 hw.continuousOn hd₁ fun r hr => hio hε₁ (hg₁ r hr)
  have F₂ := flow_of_deriv hs0 hw.continuousOn hd₂ fun r hr => hio hε₂ (hg₂ r hr)
  have k1 : θ₁ 0 < θ 0 := start_lt hs0 F₁ F (by rw [hθ, hθ₁]; exact h12)
  have k2 : θ 0 < θ₂ 0 := start_lt hs0 F F₂ (by rw [hθ, hθ₂]; exact h21)
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) s := ⟨le_rfl, hs0⟩
  -- all points near the start of the middle line are alive up to `s`
  obtain ⟨δ', hδ', hlive⟩ := live_open hW hs0 (b := θ 0) ⟨θ, rfl, hd, fun r hr => (Real.sin_pos_of_pos_of_lt_pi
    (by linarith [(hio hε (hg r hr)).1]) (by linarith [(hio hε (hg r hr)).2])).ne'⟩
  have key : ∀ x ∈ Ioo (max (θ₁ 0) (θ 0 - δ')) (min (θ₂ 0) (θ 0 + δ')), ∀ t < s + σ, Free W t x := by
    intro x hx t ht
    have hx1 := lt_of_le_of_lt (le_max_left _ _) hx.1
    have hx2 := lt_of_le_of_lt (le_max_right _ _) hx.1
    have hx3 := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have hx4 := lt_of_lt_of_le hx.2 (min_le_right _ _)
    obtain ⟨φ, hφ0, hφd, hφs⟩ := (hlive x (by rw [abs_lt]; constructor <;> linarith)).mono (T' := s) (by linarith)
    have hφc : ContinuousOn φ (Icc 0 (s : ℝ)) := fun r hr => (hφd r hr).continuousWithinAt
    have hφg := gap_sheet (g := fun r => φ r - W r.toNNReal) (hφc.sub hw.continuousOn)
      ⟨by have := (hio hε₁ (hg₁ 0 h0m)).1; simp only [hφ0]; linarith, by have := (hio hε₂ (hg₂ 0 h0m)).2; simp only [hφ0]; linarith⟩ hφs
    have Fφ := flow_of_deriv hs0 hw.continuousOn hφd hφg
    have e1 : ξ₁ < φ s := by
      rw [← hθ₁]; exact order hs0 hw.continuousOn F₁ Fφ (fun r hr => hio hε₁ (hg₁ r hr)) (by rw [hφ0]; exact hx1)
    have e2 : φ s < ξ₂ := by
      rw [← hθ₂]; exact order hs0 hw.continuousOn Fφ F₂ hφg (by rw [hφ0]; exact hx3)
    have hnx := hnear (φ s) (hin _ ⟨h11.trans e1, e2.trans h22⟩)
    obtain ⟨v, hv, htv⟩ : ∃ v < σ, t ≤ s + v := by
      rcases le_total t s with h1 | h1
      · exact ⟨0, hσ, by rwa [add_zero]⟩
      · refine ⟨t - s, ?_, (add_tsub_cancel_of_le h1).ge⟩
        exact (tsub_lt_iff_left h1).2 ht
    obtain ⟨η, hη0, hηd, hηs⟩ := alive_of_closure hA' (hnx v hv).1 (hnx v hv).2
    have hw' : Continuous fun r : ℝ => shiftW W s r.toNNReal := hA'.cont.comp continuous_real_toNNReal
    have hηc : ContinuousOn η (Icc 0 (v : ℝ)) := fun r hr => (hηd r hr).continuousWithinAt
    have hηg := gap_sheet (g := fun r => η r - shiftW W s r.toNNReal) (hηc.sub hw'.continuousOn) (by
      have h1 := hφg s ⟨hs0, le_rfl⟩
      simp only [Real.toNNReal_coe] at h1
      simp only [hη0, Real.toNNReal_zero]
      show φ s - W (s + 0) ∈ _
      rwa [add_zero]) hηs
    have hglue := glue hφd hηd hη0
    have := free_of_mark hA htv hglue fun r hr => by
      by_cases h1 : r ≤ s
      · simp only [ite_eq_left h1]; exact hφg r ⟨hr.1, h1⟩
      · simp only [ite_eq_right h1]
        have h2 : (0 : ℝ) ≤ r - s := by linarith [not_le.1 h1]
        have h3 := hηg (r - s) ⟨h2, by have := hr.2; rw [NNReal.coe_add] at this; linarith⟩
        have h4 : shiftW W s (r - s).toNNReal = W r.toNNReal := by
          unfold shiftW; rw [← RadSew.toNNReal_add h2]; congr 2; ring
        rwa [h4] at h3
    simp only [ite_eq_left hs0, hφ0] at this
    exact this
  obtain ⟨α, β, hαβ, hsub, htip⟩ := trim (max_lt (lt_min (k1.trans k2) (by linarith)) (lt_min (by linarith) (by linarith)) :
    max (θ₁ 0) (θ 0 - δ') < min (θ₂ 0) (θ 0 + δ')) (radialTip W (s + σ))
  refine ⟨α, β, hαβ, fun x hx => ⟨fun t ht => ?_, key x (hsub hx)⟩⟩
  rcases ht.lt_or_eq with h1 | h1
  · exact (key x (hsub hx) t h1).1 t le_rfl
  · rw [h1]; exact htip x hx

/-- Shortly before a time there is a rational time after which a window of a standard length covers it, and there the path moves little. -/
theorem exists_late {W g : Angle} (hW : Continuous W) (hg : Continuous g) {τ : ℝ≥0} (hτ : 0 < τ) {U : Set ℝ} (hU : U ∈ 𝓝 (g τ)) :
    ∃ (q : ℚ) (n : ℕ), (q : ℝ).toNNReal < τ ∧ τ ≤ (q : ℝ).toNNReal + 1 / ((n : ℝ≥0) + 6) ∧ (∀ t ∈ Icc (q : ℝ).toNNReal τ, g t ∈ U) ∧
      ∀ v ≤ 1 / ((n : ℝ≥0) + 6), |W ((q : ℝ).toNNReal + v) - W (q : ℝ).toNNReal| ≤ π / 16 := by
  have h1 : ∀ᶠ t in 𝓝 τ, g t ∈ U := hg.continuousAt hU
  have h2 : ∀ᶠ t in 𝓝 τ, |W t - W τ| < π / 32 := by
    have := hW.continuousAt (x := τ) (Metric.ball_mem_nhds (W τ) (show 0 < π / 32 by positivity))
    filter_upwards [this] with t ht
    rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at ht
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hlen : (1 / ((n : ℝ) + 6)) < δ := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 6) := by positivity
  have hτ' : (0 : ℝ) < τ := hτ
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((τ : ℝ) - 1 / ((n : ℝ) + 6)) < τ from max_lt hτ' (by linarith))
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
  have hq3 : (τ : ℝ) - 1 / ((n : ℝ) + 6) < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have eq : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0.le
  have en : ((1 / ((n : ℝ≥0) + 6) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 6) := by push_cast; rfl
  have hd : ∀ t : ℝ≥0, (q : ℝ) ≤ t → (t : ℝ) ≤ q + 1 / ((n : ℝ) + 6) → dist t τ < δ := fun t ht1 ht2 => by
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith
  refine ⟨q, n, ?_, ?_, fun t ht => (hball (hd t ?_ ?_)).1, fun v hv => ?_⟩
  · rw [← NNReal.coe_lt_coe, eq]; exact hq2
  · rw [← NNReal.coe_le_coe, NNReal.coe_add, eq, en]; linarith
  · have := NNReal.coe_le_coe.2 ht.1; rwa [eq] at this
  · have := NNReal.coe_le_coe.2 ht.2; linarith
  · have hv' : (v : ℝ) ≤ 1 / ((n : ℝ) + 6) := by have := NNReal.coe_le_coe.2 hv; rwa [en] at this
    have a1 := abs_lt.1 (hball (hd ((q : ℝ).toNNReal + v) (by rw [NNReal.coe_add, eq]; linarith [v.2]) (by rw [NNReal.coe_add, eq]; linarith))).2
    have a2 := abs_lt.1 (hball (hd (q : ℝ).toNNReal eq.ge (by rw [eq]; linarith))).2
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]

/-- **A strict landing cuts off an interval.** -/
theorem skipStep : SkipStep := by
  intro a r hR hC
  obtain ⟨i, j, hi, hj, hM, hall⟩ := hR.marks
  have hA := hR.gen
  have hpi := Real.pi_pos
  have gi : ∀ t, r.gap a i t = r.V i.val t - r.W t := fun t => by unfold Radial.gap; rw [hi, add_zero]
  have gj : ∀ t, r.gap a j t = r.V j.val t - r.W t := fun t => by unfold Radial.gap; rw [hj, add_zero]
  have h1 : ∀ t, r.allFused a t → r.V i.val t = r.V j.val t := by
    rintro t (h | h)
    · have a1 := h i; have a2 := h j; rw [gi] at a1; rw [gj] at a2; linarith
    · have a1 := h i; have a2 := h j; rw [gi] at a1; rw [gj] at a2; linarith
  have h2 : ∀ t, r.V i.val t = r.V j.val t → ∃ s ≤ t, r.allFused a s := fun t ht => by
    obtain ⟨s, hs, e1, e2⟩ := mergeStep _ _ _ hA.cont hM t ht
    refine ⟨s, hs, ?_⟩
    rcases e2 with e2 | e2
    · refine Or.inl fun k => le_antisymm ?_ ?_
      · refine (hall s k).2.trans ?_; rw [gj, ← e1, e2, sub_self]
      · refine le_trans ?_ (hall s k).1; rw [gi, e2, sub_self]
    · refine Or.inr fun k => le_antisymm ?_ ?_
      · refine (hall s k).2.trans ?_; rw [gj, ← e1, e2]; unfold fullTurn; linarith
      · refine le_trans ?_ (hall s k).1; rw [gi, e2]; unfold fullTurn; linarith
  have hcl : IsClosed {t | r.allFused a t} := by
    have k1 : IsClosed {t | ∀ k, r.gap a k t = 0} := by
      simp only [ofPred_forall]; exact isClosed_iInter fun k => isClosed_eq (hR.cont k) continuous_const
    have k2 : IsClosed {t | ∀ k, r.gap a k t = fullTurn} := by
      simp only [ofPred_forall]; exact isClosed_iInter fun k => isClosed_eq (hR.cont k) continuous_const
    exact k1.union k2
  have hne : {t | r.allFused a t}.Nonempty := by obtain ⟨t, ht⟩ := hR.fused; exact ⟨t, Or.inl ht⟩
  set τ := r.firstFull a with hτ
  have hL : IsLeast {t | r.allFused a t} τ := hcl.isLeast_csInf hne (OrderBot.bddBelow _)
  have h0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have := h1 _ hL.1
    rw [h, hM.startP, hM.startQ] at this
    linarith
  have hlt : ∀ t < τ, r.V i.val t < r.V j.val t := fun t ht => lt_of_le_of_ne (hM.le t) fun he => by
    obtain ⟨v, hv, h⟩ := h2 t he
    exact absurd (hL.2 h) (not_le.2 (hv.trans_lt ht))
  -- the mark `m` whose gap goes to the common value
  have fin : ∀ (m : a.Idx) (M : Angle), (M = r.V i.val ∨ M = r.V j.val) → r.V m.val = M → Continuous M →
      (∀ t, Flow (fun r' => r.W r'.toNNReal) (fun r' => M r'.toNNReal) (t : ℝ≥0)) → ∀ (q : ℚ) (n : ℕ), (q : ℝ).toNNReal < τ →
      τ ≤ (q : ℝ).toNNReal + 1 / ((n : ℝ≥0) + 6) →
      (∀ v ≤ 1 / ((n : ℝ≥0) + 6), |r.W ((q : ℝ).toNNReal + v) - r.W (q : ℝ).toNNReal| ≤ π / 16) →
      Miss r m.val (q : ℝ).toNNReal (1 / ((n : ℝ≥0) + 6)) →
      (∀ t ∈ Ico (q : ℝ).toNNReal τ, M t - r.W t ∈ Ioo 0 (2 * π)) → Skip r.W τ := by
    intro m M hMM hm hMc hF q n hq1 hq2 hosc hmiss hgap
    set s := (q : ℝ).toNNReal with hs
    have hσ : 0 < τ - s := tsub_pos_of_lt hq1
    have e : s + (τ - s) = τ := add_tsub_cancel_of_le hq1.le
    rw [← e]
    refine core hA hM hσ (m := M s) (hlt s hq1) (by rcases hMM with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]) (fun v hv => ?_)
      fun v hv => mark_free hA hMc (hF _) fun t ht => hgap t ⟨ht.1, lt_of_le_of_lt ht.2 (by rw [← e]; exact add_lt_add_right hv s)⟩
    have := hmiss hosc v (hv.trans (tsub_le_iff_left.2 hq2))
    rwa [hm] at this
  rcases hL.1 with hz | hz
  · obtain ⟨q, n, hq1, hq2, hU, hosc⟩ := exists_late hA.cont (hR.cont j) h0 (U := Iio (3 * π / 4)) (by
      rw [hz j]; exact Iio_mem_nhds (by positivity))
    have hs := hU _ ⟨le_rfl, hq1.le⟩
    have hpos : ∀ t < τ, 0 < r.gap a j t := fun t ht => by rw [gj]; linarith [hlt t ht, hM.low t]
    refine fin j _ (Or.inr rfl) rfl hM.contQ (fun t => hM.flowQ hA.cont t) q n hq1 hq2 hosc
      ((hC i j hall q n (by rw [gi, gj]; linarith [hlt _ hq1])).1 ⟨hpos _ hq1, le_of_lt hs⟩) fun t ht => ?_
    have := hU t ⟨ht.1, ht.2.le⟩
    rw [← gj]; exact ⟨hpos t ht.2, lt_trans this (by linarith)⟩
  · obtain ⟨q, n, hq1, hq2, hU, hosc⟩ := exists_late hA.cont (hR.cont i) h0 (U := Ioi (5 * π / 4)) (by
      rw [hz i]; exact Ioi_mem_nhds (by unfold fullTurn; linarith))
    have hs := hU _ ⟨le_rfl, hq1.le⟩
    have hpos : ∀ t < τ, r.gap a i t < 2 * π := fun t ht => by rw [gi]; linarith [hlt t ht, hM.high t]
    refine fin i _ (Or.inl rfl) rfl hM.contP (fun t => hM.flowP hA.cont t) q n hq1 hq2 hosc
      ((hC i j hall q n (by rw [gi, gj]; linarith [hlt _ hq1])).2 ⟨hpos _ hq1, le_of_lt hs⟩) fun t ht => ?_
    have := hU t ⟨ht.1, ht.2.le⟩
    rw [← gi]; exact ⟨lt_trans (by linarith) this, hpos t ht.2⟩

end IGBlueprint.Lib.N58_1Fin
