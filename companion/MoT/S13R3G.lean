import MoT.S13R3F

/-!
# 12.E3, part G: the clause `area` is `Reg ∨ Nil`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

variable {γ : ℝ} {h : HField} {V W : Window} {ψ : ℂ → ℂ}

/-- A conformal map of the rectangle `q` which is good up to the boundary. -/
structure Fit (q : ℚ × ℚ × ℚ × ℚ) (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (box q)
  cont : ContinuousOn ψ (cbox q)
  inj : InjOn ψ (cbox q)
  maps : MapsTo ψ (cbox q) H

theorem Fit.conf {q : ℚ × ℚ × ℚ × ℚ} (hf : Fit q ψ) : Conf ψ (boxW q) hWin := ⟨hf.diff, hf.inj.mono (box_sub q), hf.maps.mono_left (box_sub q)⟩

theorem fit_of {q : ℚ × ℚ × ℚ × ℚ} (hc : Conf ψ V hWin) (hq : cbox q ⊆ points V) : Fit q ψ :=
  ⟨hc.1.mono ((box_sub q).trans hq), hc.1.continuousOn.mono hq, hc.2.mono hq, hc.3.mono_left hq⟩

/-- All limits exist on rectangles, with the right total mass. -/
def Reg (γ : ℝ) (h : HField) : Prop := ∀ q ψ, Fit q ψ → Lim γ h (boxW q) ψ ∧ ar γ h (boxW q) ψ univ = qArea γ h (ψ '' box q)

/-- The area is zero in all charts. -/
def Nil (γ : ℝ) (h : HField) : Prop := qArea γ h univ = 0 ∧ ∀ q ψ, Fit q ψ → ar γ h (boxW q) ψ univ = 0

/-- The clause `area` of `Weldable`. -/
def Rule (γ : ℝ) (h : HField) : Prop := ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V hWin → ∀ B ⊆ points V, MeasurableSet B → ar γ h V ψ B = qArea γ h (ψ '' B)

theorem ar_univ (V : Window) : ar γ h V ψ univ = ar γ h V ψ (points V) := by
  refine le_antisymm ?_ (measure_mono (subset_univ _))
  have h1 : ar γ h V ψ (points V)ᶜ = 0 := (S12N.loc_area γ _).1
  calc ar γ h V ψ univ ≤ ar γ h V ψ (points V) + ar γ h V ψ (points V)ᶜ := measure_univ_le_add_compl _
    _ = _ := by rw [h1, add_zero]

theorem rule_of_reg (H : Reg γ h) : Rule γ h := by
  intro V ψ hc B hBV hB
  have hL : Lim γ h V ψ := lim_glue hc fun z hz => by
    obtain ⟨q, h1, h2⟩ := exists_box V.isOpen hz
    exact ⟨q, h1, h2, (H q ψ (fit_of hc h2)).1⟩
  refine mass_ext hc (fun q hq => ?_) hB hBV
  have h1 := (H q ψ (fit_of hc hq)).2
  rw [(lim_mono hc (W := boxW q) ((box_sub q).trans hq) hL).2, Measure.restrict_apply_univ] at h1
  exact h1

theorem rule_of_nil (H : Nil γ h) : Rule γ h := by
  intro V ψ hc B hBV hB
  rw [measure_mono_null (subset_univ _) H.1]
  by_cases hL : Lim γ h V ψ
  · refine (mass_ext (μ := 0) hc (fun q hq => ?_) hB hBV).trans (by simp)
    have h1 := H.2 q ψ (fit_of hc hq)
    rw [(lim_mono hc (W := boxW q) ((box_sub q).trans hq) hL).2, Measure.restrict_apply_univ] at h1
    rw [Measure.coe_zero, Pi.zero_apply]; exact h1
  · rw [not_lim hL]; rfl

/-- If the limit does not exist, there is a point near which it never exists. -/
theorem bad_point (hc : Conf ψ V hWin) (hL : ¬ Lim γ h V ψ) :
    ∃ z ∈ points V, ∀ q, z ∈ box q → cbox q ⊆ points V → ¬ Lim γ h (boxW q) ψ := by
  by_contra! hn
  exact hL (lim_glue hc fun z hz => by
    obtain ⟨q, h1, h2, h3⟩ := hn z hz
    exact ⟨q, h1, h2, h3⟩)

/-- **A window with two components.** If the limit does not exist on the rectangle `q`, the area is zero on every ball which
does not meet the image. -/
theorem two_parts (H : Rule γ h) {q : ℚ × ℚ × ℚ × ℚ} (hf : Fit q ψ) (hL : ¬ Lim γ h (boxW q) ψ) {y : ℂ} {ρ : ℝ}
    (hy : Metric.ball y ρ ⊆ IGBlueprint.H) (hd : Disjoint (ψ '' box q) (Metric.ball y ρ)) : qArea γ h (Metric.ball y ρ) = 0 := by
  obtain ⟨M, hM⟩ := (cbox_compact q).isBounded.exists_norm_le
  let T : ℂ := ((|M| + |ρ| + ‖y‖ + 1 : ℝ) : ℂ)
  have hT : ‖T‖ = |M| + |ρ| + ‖y‖ + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hdis : Disjoint (box q) (Metric.ball (y + T) ρ) := by
    refine disjoint_left.2 fun z h1 h2 => ?_
    have h3 := hM z (box_sub q h1)
    rw [Metric.mem_ball, dist_eq_norm] at h2
    have h4 : ‖T‖ ≤ ‖z‖ + ‖z - (y + T)‖ + ‖y‖ := by
      calc ‖T‖ = ‖z - (z - (y + T)) - y‖ := by congr 1; ring
        _ ≤ ‖z - (z - (y + T))‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    rw [hT] at h4
    have := le_abs_self M; have := le_abs_self ρ
    linarith
  let W : Window := ⟨box q ∪ Metric.ball (y + T) ρ, (box_open q).union Metric.isOpen_ball⟩
  let Ψ : ℂ → ℂ := fun z => if z ∈ box q then ψ z else z - T
  have e1 : EqOn Ψ ψ (box q) := fun z hz => ite_eq_left hz
  have e2 : EqOn Ψ (fun z => z - T) (Metric.ball (y + T) ρ) := fun z hz => ite_eq_right fun h' => disjoint_left.1 hdis h' hz
  have hm : ∀ z ∈ Metric.ball (y + T) ρ, z - T ∈ Metric.ball y ρ := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rwa [show z - T - y = z - (y + T) by ring]
  have him : (fun z => z - T) '' Metric.ball (y + T) ρ = Metric.ball y ρ := by
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hm z hz) fun w hw => ⟨w + T, ?_, add_sub_cancel_right _ _⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    rwa [show w + T - (y + T) = w - y by ring]
  have hc : Conf Ψ W hWin := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      refine DifferentiableAt.differentiableWithinAt ?_
      rcases hz with hz | hz
      · exact ((hf.diff.differentiableAt ((box_open q).mem_nhds hz)).congr_of_eventuallyEq (e1.eventuallyEq_of_mem ((box_open q).mem_nhds hz)))
      · exact ((differentiableAt_id.sub_const T).congr_of_eventuallyEq (e2.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)))
    · rintro z (hz | hz) w (hw | hw) e
      · rw [e1 hz, e1 hw] at e; exact hf.inj (box_sub q hz) (box_sub q hw) e
      · rw [e1 hz, e2 hw] at e
        have e' : ψ z = w - T := e
        exact absurd (hm w hw) (e' ▸ disjoint_left.1 hd (mem_image_of_mem ψ hz))
      · rw [e2 hz, e1 hw] at e
        have e' : z - T = ψ w := e
        exact absurd (hm z hz) (e'.symm ▸ disjoint_left.1 hd (mem_image_of_mem ψ hw))
      · rw [e2 hz, e2 hw] at e; exact sub_left_injective e
    · rintro z (hz | hz)
      · rw [e1 hz]; exact hf.maps (box_sub q hz)
      · rw [e2 hz]; exact hy (hm z hz)
  have hW : ¬ Lim γ h W Ψ := fun h1 => hL ((ar_congr (V := boxW q) e1).2.1 (lim_mono hc (W := boxW q) subset_union_left h1).1)
  have h2 := H W Ψ hc _ subset_union_right Metric.isOpen_ball.measurableSet
  rw [not_lim hW, e2.image_eq, him] at h2
  exact h2.symm

/-- **The clause `area` on rectangles.** -/
theorem rule_iff : Rule γ h ↔ Reg γ h ∨ Nil γ h := by
  refine ⟨fun H => ?_, fun H => H.elim rule_of_reg rule_of_nil⟩
  by_contra! hn
  obtain ⟨h1, h2⟩ := hn
  have hmass : ∀ q ψ, Fit q ψ → ar γ h (boxW q) ψ univ = qArea γ h (ψ '' box q) := fun q ψ hf => by
    rw [ar_univ]; exact H _ _ hf.conf _ Subset.rfl (box_open q).measurableSet
  obtain ⟨q₀, ψ₀, hf, hL⟩ : ∃ q ψ, Fit q ψ ∧ ¬ Lim γ h (boxW q) ψ := by
    by_contra! h3
    exact h1 fun q ψ hf => ⟨h3 q ψ hf, hmass q ψ hf⟩
  obtain ⟨z₀, hz₀, hbad⟩ := bad_point hf.conf hL
  have hzero : qArea γ h univ = 0 := by
    have hs : qArea γ h (IGBlueprint.H \ {ψ₀ z₀}) = 0 := by
      refine measure_null_of_locally_null _ fun y hy => ?_
      have hd0 : 0 < dist y (ψ₀ z₀) := dist_pos.2 hy.2
      obtain ⟨ε, hε, hεH⟩ := Metric.isOpen_iff.1 hWin.isOpen y hy.1
      set ρ := min ε (dist y (ψ₀ z₀) / 2)
      have hρ : 0 < ρ := lt_min hε (by positivity)
      have hopen : IsOpen (box q₀ ∩ ψ₀ ⁻¹' Metric.ball (ψ₀ z₀) (dist y (ψ₀ z₀) / 2)) :=
        hf.diff.continuousOn.isOpen_inter_preimage (box_open q₀) Metric.isOpen_ball
      obtain ⟨q, hq1, hq2⟩ := exists_box hopen ⟨hz₀, Metric.mem_ball_self (by positivity)⟩
      have hq3 : cbox q ⊆ box q₀ := hq2.trans inter_subset_left
      refine ⟨Metric.ball y ρ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hρ), two_parts H (q := q) (ψ := ψ₀) (fit_of hf.conf hq3)
        (hbad q hq1 hq3) ((Metric.ball_subset_ball (min_le_left _ _)).trans hεH) ?_⟩
      refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ hw'
      have h3 : dist (ψ₀ w) (ψ₀ z₀) < dist y (ψ₀ z₀) / 2 := (hq2 (box_sub q hw)).2
      have h4 : dist (ψ₀ w) y < dist y (ψ₀ z₀) / 2 := (Metric.mem_ball.1 hw').trans_le (min_le_right _ _)
      have := dist_triangle_left y (ψ₀ z₀) (ψ₀ w)
      linarith
    have hp : qArea γ h {ψ₀ z₀} = 0 := by
      obtain ⟨q, hq1, hq2⟩ := exists_box (box_open q₀) hz₀
      have h3 := hmass q ψ₀ (fit_of hf.conf hq2)
      rw [not_lim (hbad q hq1 hq2)] at h3
      exact measure_mono_null (singleton_subset_iff.2 (mem_image_of_mem _ hq1)) h3.symm
    refine measure_mono_null (t := (IGBlueprint.H \ {ψ₀ z₀}) ∪ {ψ₀ z₀} ∪ IGBlueprint.Hᶜ) (fun z _ => ?_)
      (measure_union_null (measure_union_null hs hp) (S12N.loc_area γ h).1)
    by_cases h3 : z ∈ IGBlueprint.H
    · by_cases h4 : z = ψ₀ z₀
      · exact Or.inl (Or.inr h4)
      · exact Or.inl (Or.inl ⟨h3, h4⟩)
    · exact Or.inr h3
  exact h2 ⟨hzero, fun q ψ hf => (hmass q ψ hf).trans (measure_mono_null (subset_univ _) hzero)⟩

end MoT.S13R3
