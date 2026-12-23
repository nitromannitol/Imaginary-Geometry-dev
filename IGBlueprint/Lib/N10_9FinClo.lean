import IGBlueprint.Lib.N10_9FinNear

/-!
# Node 10.9: closeness before and after a chart

`chart_close`: points close in the physical strip, away from the bank images, are close in the strip of the
chart. `far_close`: points close in the strip of the chart, away from its two edges, are close in the physical
strip. `flat_close`: the same near an edge that the chart sends into the wall line. All bounds are uniform in
the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint continuousOn_lg logPoint_mem logPoint_half
  continuous_logPoint isClosed_Sclosed)
open IGBlueprint.Lib.N10_4Fin (Near near_of diam_small)

variable {Φ : SphereMap}

theorem side_two (s t : Side) : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]

theorem inv_left {U : Region} (hi : InjOn Φ U) {x : Sph} (hx : x ∈ U) : InverseOn Φ U (Φ x) = x := by
  have h : ∃ y, y ∈ U ∧ Φ y = Φ x := ⟨x, hx, rfl⟩
  exact hi (Classical.epsilon_spec h).1 hx (Classical.epsilon_spec h).2

theorem Sopen_sub {z : ℂ} (h : z ∈ Sopen) : z ∈ Sclosed := ⟨h.1.le, h.2.le⟩

theorem convex_Sopen : Convex ℝ Sopen :=
  (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt π)

theorem lg_pt {v : ℂ} (hv : v ∈ H) : lg (pt v) ∈ Sopen ∧ logPoint (lg (pt v)) = pt v := by
  have h0 : v ≠ 0 := N10_4Fin.ne_zero_of_H hv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show 0 < (Complex.log v).im
    rw [Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (le_of_lt hv)) fun h =>
      (ne_of_gt hv) (Complex.arg_eq_zero_iff.1 h.symm).2
  · show (Complex.log v).im < π
    rw [Complex.log_im]
    exact Complex.arg_lt_pi_iff.2 (Or.inr (ne_of_gt hv))
  · show pt (Complex.exp (Complex.log v)) = pt v
    rw [Complex.exp_log h0]

theorem bank_not_open {s : Side} {y : ℂ} (h : y.im = bankCoord s) : y ∉ Sopen := by
  rintro ⟨h1, h2⟩
  cases s
  · exact h2.ne h
  · exact h1.ne' h

/-- **Physically close points are close in the chart.** -/
theorem chart_close {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {Φ : SphereMap} {s : Side} {d : ℝ} {v w : ℂ}, Zp Φ → 0 < d → v ∈ H → w ∈ H →
      (∀ y ∈ bankLog Φ s.opp, d ≤ ‖G Φ v - y‖) →
      (∀ y ∈ bankLog Φ s, ‖G Φ v - y‖ < d → y.im = bankCoord s) →
      ‖G Φ v - G Φ w‖ < ρ * d → ‖lg (pt w) - lg (pt v)‖ ≤ η := by
  obtain ⟨ρ, h0, h1, H1⟩ := diam_small hη
  refine ⟨ρ, h0, h1, fun {Φ s d v w} hΦ hd hv hw hopp hs hvw => ?_⟩
  obtain ⟨a1, a2⟩ := G_spec hΦ hv
  obtain ⟨b1, b2⟩ := G_spec hΦ hw
  set S := segment ℝ (G Φ v) (G Φ w) with hS
  have hSo : S ⊆ Sopen := convex_Sopen.segment_subset a1 b1
  have hSb : ∀ x ∈ S, ‖x - G Φ v‖ < ρ * d := fun x hx => by
    have h2 : S ⊆ ball (G Φ v) (ρ * d) := (convex_ball _ _).segment_subset
      (mem_ball_self (by positivity)) (by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hvw)
    simpa [dist_eq_norm] using h2 hx
  have hSp : IsPreconnected S := (convex_segment _ _).isPreconnected
  have hle : ρ * d ≤ d := by nlinarith
  have hSr : S ⊆ G Φ '' H := in_range hΦ hSp hSo (fun x hx t ht => by
    have h3 := hSb x hx
    rw [norm_sub_rev] at h3
    rcases side_two s t with rfl | rfl
    · exact bank_not_open (hs x ht (h3.trans_le hle)) (hSo hx)
    · exact absurd (hopp x ht) (not_le.2 (h3.trans_le hle))) ⟨_, left_mem_segment _ _ _, v, hv, rfl⟩
  have hinv : ∀ x ∈ S, logPoint x ∈ Φ '' half := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hSr hx
    rw [(G_spec hΦ hu).2]; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hinvs : ∀ u ∈ H, InverseOn Φ half (logPoint (G Φ u)) = pt u := fun u hu => by
    rw [(G_spec hΦ hu).2]
    exact inv_left hΦ.injh ⟨u, hu, rfl⟩
  have hKc : ContinuousOn (fun x => lg (InverseOn Φ half (logPoint x))) S := by
    refine continuousOn_lg.comp (hΦ.continuousOn_inv.comp continuous_logPoint.continuousOn hinv) ?_
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hSr hx
    show InverseOn Φ half (logPoint (G Φ u)) ∈ _
    rw [hinvs u hu]
    have h4 := half_ne (p := pt u) ⟨u, hu, rfl⟩
    exact ⟨subset_closure ⟨u, hu, rfl⟩, by rintro (h | h); exacts [h4.1 h, h4.2 h]⟩
  refine H1 (s := s) (z₀ := G Φ v) (K := (fun x => lg (InverseOn Φ half (logPoint x))) '' S) hΦ hd hopp ?_
    (hSp.image _ hKc) ?_ _ ⟨_, left_mem_segment _ _ _, by show lg _ = _; rw [hinvs v hv]⟩ _
    ⟨_, right_mem_segment _ _ _, by show lg _ = _; rw [hinvs w hw]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hSr hx
    show lg _ ∈ _
    rw [hinvs u hu]
    exact Sopen_sub (lg_pt hu).1
  · rintro _ ⟨x, hx, rfl⟩
    have h5 := hSb x hx
    obtain ⟨u, hu, rfl⟩ := hSr hx
    refine near_of (Sopen_sub (hSo hx)) ?_ h5
    show Φ (logPoint (lg _)) = _
    rw [hinvs u hu, (lg_pt hu).2, (G_spec hΦ hu).2]

/-- **Points close in the chart, away from its edges, are physically close.** -/
theorem far_close (A : ℝ) {δ₀ ω : ℝ} (hδ₀ : 0 < δ₀) (hω : 0 < ω) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {Φ : SphereMap} {v w : ℂ}, Zp Φ → v ∈ H → w ∈ H → δ₀ ≤ (lg (pt v)).im → (lg (pt v)).im ≤ π - δ₀ →
      |(G Φ v).re| ≤ A → ‖lg (pt w) - lg (pt v)‖ ≤ δ → ‖G Φ v - G Φ w‖ ≤ ω := by
  obtain ⟨ω₁, hω₁, H1⟩ := near_round A hω
  by_cases hπ : δ₀ < π
  swap
  · refine ⟨1, one_pos, fun {Φ v w} _ _ _ h1 h2 => ?_⟩
    exfalso; linarith
  have hs : 0 < Real.sin δ₀ := Real.sin_pos_of_pos_of_lt_pi hδ₀ hπ
  refine ⟨min 1 (min (Real.sin δ₀ / 4) (ω₁ * Real.sin δ₀ / 4)), by positivity,
    fun {Φ v w} hΦ hv hw h1 h2 hA hd => ?_⟩
  have hv0 : v ≠ 0 := N10_4Fin.ne_zero_of_H hv
  have hw0 : w ≠ 0 := N10_4Fin.ne_zero_of_H hw
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set u := lg (pt w) - lg (pt v) with hu
  have hwv : w = v * Complex.exp u := by
    have e1 : lg (pt w) = Complex.log w := rfl
    have e2 : lg (pt v) = Complex.log v := rfl
    rw [hu, Complex.exp_sub, e1, e2, Complex.exp_log hv0, Complex.exp_log hw0]
    field_simp
  have hsub : ‖w - v‖ ≤ ‖v‖ * (2 * ‖u‖) := by
    rw [hwv, show v * Complex.exp u - v = v * (Complex.exp u - 1) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le (hd.trans (min_le_left _ _))) hvn.le
  set R := ‖v‖ * Real.sin δ₀ with hR
  have hR0 : 0 < R := by positivity
  have him : R ≤ v.im := by
    have e : v.im = ‖v‖ * Real.sin (Complex.arg v) := (Complex.norm_mul_sin_arg v).symm
    have e2 : (lg (pt v)).im = Complex.arg v := Complex.log_im v
    rw [e2] at h1 h2
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hvn.le
    rcases le_total (Complex.arg v) (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h h1
    · rw [← Real.sin_pi_sub (Complex.arg v)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hball : ball v R ⊆ H := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    have h3 := (Complex.abs_im_le_norm (z - v)).trans_lt hz
    rw [Complex.sub_im, abs_lt] at h3
    show 0 < z.im
    linarith [h3.1]
  have hu1 : ‖u‖ ≤ Real.sin δ₀ / 4 := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu2 : ‖u‖ ≤ ω₁ * Real.sin δ₀ / 4 := hd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hwb : w ∈ ball v R := by
    rw [mem_ball, dist_eq_norm]
    refine hsub.trans_lt ?_
    rw [hR]
    exact mul_lt_mul_of_pos_left (by linarith) hvn
  set f : ℂ → ℂ := fun z => cay (localCoord Φ z) with hf
  have hfd : DifferentiableOn ℂ f (ball v R) :=
    (cayley_diff.comp hΦ.diff (locMaps hΦ)).mono hball
  have hfm : MapsTo f (ball v R) (ball 0 1) := fun z hz =>
    QuantumZipper.CA.cayley_mem_ball (locMaps hΦ (hball hz))
  have hfm' : MapsTo f (ball v R) (ball (f v) 2) := fun z hz => by
    have h3 := hfm hz
    have h4 := hfm (mem_ball_self hR0)
    rw [mem_ball_zero_iff] at h3 h4
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le (f z) (f v)]
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hfd (hfm'.mono_right ball_subset_closedBall) hwb
  rw [dist_eq_norm, dist_eq_norm] at hsch
  have key : ‖f v - f w‖ ≤ ω₁ := by
    rw [norm_sub_rev]
    refine hsch.trans ?_
    calc 2 / R * ‖w - v‖ ≤ 2 / R * (‖v‖ * (2 * ‖u‖)) := by gcongr
      _ ≤ 2 / R * (‖v‖ * (2 * (ω₁ * Real.sin δ₀ / 4))) := by gcongr
      _ = ω₁ := by rw [hR]; field_simp; ring
  have e1 : ∀ z ∈ H, f z = toRound (Φ (pt z)) := fun z hz => by rw [hΦ.pt_eq hz]; rfl
  obtain ⟨g1, g2⟩ := G_spec hΦ hv
  refine (H1 (G Φ v) ⟨Sopen_sub g1, hA⟩ (Φ (pt w)) (hΦ.maps (subset_closure ⟨w, hw, rfl⟩)) ?_).2.2
  rw [g2, ← e1 v hv, ← e1 w hw]
  exact key

end IGBlueprint.Lib.N10_9Fin
