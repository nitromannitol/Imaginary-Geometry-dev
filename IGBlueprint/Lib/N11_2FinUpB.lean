import IGBlueprint.Lib.N11_2FinUpA
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_6FinRev
import IGBlueprint.Lib.N9_4FinMirB
import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N5_2Ready

/-!
# Node 11.2: a chord whose two marks are close to `±D` misses small balls at `±D`

`miss_ends`: by the power bound at the first mark on each side (node 10.1) and mirror symmetry.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_2FinUp

open IGBlueprint IGBlueprint.Lib.N15_3 IGBlueprint.Lib.N1_3 IGBlueprint.Lib.N1_1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- The curves that miss the closed ball at `x` of radius `ρ`. -/
def MB (x ρ : ℝ) : Set Curve := {c | Disjoint c.trace (pt '' Metric.closedBall (x : ℂ) ρ)}

theorem isCompact_cb (x ρ : ℝ) : IsCompact (pt '' Metric.closedBall (x : ℂ) ρ) :=
  (isCompact_closedBall _ _).image OnePoint.continuous_coe

theorem measurableSet_MB (x ρ : ℝ) : MeasurableSet (MB x ρ) := N4_1.measurableSet_disjoint_trace (isCompact_cb x ρ)

/-- **One end, right side.** -/
theorem right_end {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) : ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ →
    ∀ P q D : ℝ, 0 < P → 0 < D → |q - D| ≤ θ * D →
      (chordal k (Word.two l r P q)).real (MB D (θ * D))ᶜ ≤ 1 / 4 := by
  obtain ⟨a, C, ha, hC, hcap⟩ := N10_1.cap_estimate k (max 0 l) (min 0 r) (min 0 r) hk (le_max_left _ _)
    (lt_min (by norm_num) hr)
  set h₀ : ℝ := min (1 / 10) ((1 / (4 * C)) ^ (1 / a)) with hh
  have h₀0 : 0 < h₀ := lt_min (by norm_num) (by positivity)
  have h₀1 : h₀ ≤ 1 / 10 := min_le_left _ _
  refine ⟨h₀ / 4, by positivity, fun θ hθ hθ₀ P q D hP hD hq => ?_⟩
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have hq0 : 0 < q := by nlinarith
  have hrd := N5_2.ready_of_legal (N10_6Fin.two_legal (L := l) (R := r) hP hq0 hl hr)
  have h1 := hcap _ hrd (fun z _ => by rw [N10_6Fin.two_cum_left hP]; split_ifs; exacts [le_max_right _ _, le_max_left _ _]) q hq0
    (fun z _ => by rw [N10_6Fin.two_cum_right hq0]; split_ifs; exacts [min_le_right _ _, min_le_left _ _])
    (fun z _ => by rw [N10_6Fin.two_cum_right hq0]; split_ifs; exacts [min_le_right _ _, min_le_left _ _])
    h₀ ⟨h₀0, by linarith⟩
  have h2 : C * h₀ ^ a ≤ 1 / 4 := by
    have h3 : h₀ ^ a ≤ 1 / (4 * C) := by
      calc h₀ ^ a ≤ ((1 / (4 * C)) ^ (1 / a)) ^ a := Real.rpow_le_rpow h₀0.le (min_le_right _ _) ha.le
        _ = 1 / (4 * C) := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one]
    calc C * h₀ ^ a ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left h3 hC.le
      _ = 1 / 4 := by field_simp
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hrd.1
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h1.trans h2)
  intro c hc
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.not_disjoint_iff.1 hc
  refine ⟨z, hx, ?_⟩
  rw [Metric.mem_ball, abs_of_pos hq0]
  have h4 : dist z (q : ℂ) ≤ θ * D + θ * D := by
    refine (dist_triangle _ (D : ℂ) _).trans (add_le_add hz ?_)
    rw [Complex.dist_of_im_eq (by simp), Real.dist_eq, Complex.ofReal_re, Complex.ofReal_re, abs_sub_comm]
    exact hq
  refine h4.trans_lt ?_
  have h5 : θ * D ≤ h₀ / 4 * D := mul_le_mul_of_nonneg_right hθ₀ hD.le
  have h6 : (9 / 10 : ℝ) * D < q := by nlinarith
  nlinarith

theorem mirror_swap {k l r P q : ℝ} (hk : 0 < k) (hP : 0 < P) (hq : 0 < q) :
    chordal k (Word.two l r P q) = (chordal k (Word.two r l q P)).map (cmap iso_mirror) := by
  have h1 : (Word.two r l q P).swap = Word.two l r P q := by
    unfold Word.swap Word.two; simp
  rw [← h1]
  exact chordal_swap hk (N10_6Fin.two_ordered hq hP)

theorem mirror_MB {x ρ : ℝ} {c : Curve} (hc : c ∈ MB x ρ) : cmap iso_mirror c ∈ MB (-x) ρ := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨z, hz, e⟩
  rw [run_cmap] at e
  refine Set.disjoint_left.1 hc ⟨t, ht, rfl⟩ ⟨-(star z), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have h1 : -(star z) - (x : ℂ) = -(star (z - ((-x : ℝ) : ℂ))) := by
      simp [sub_eq_add_neg, add_comm]
    rw [h1, norm_neg, norm_star]; exact hz
  · show mirror (pt z) = _
    rw [e, mirror_mirror]

/-- **Both ends.** -/
theorem miss_ends {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ P q D : ℝ, 0 < P → 0 < q → 0 < D → |P - D| ≤ θ * D → |q - D| ≤ θ * D →
      0 < chordal k (Word.two l r P q) (MB D (θ * D) ∩ MB (-D) (θ * D)) := by
  obtain ⟨θ₁, h1, H1⟩ := right_end hk hl hr
  obtain ⟨θ₂, h2, H2⟩ := right_end hk hr hl
  refine ⟨min (1 / 2) (min θ₁ θ₂), by positivity, (min_le_left _ _).trans_lt (by norm_num), fun P q D hP hq hD hPD hqD => ?_⟩
  set θ := min (1 / 2 : ℝ) (min θ₁ θ₂) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ θ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ θ₂ := (min_le_right _ _).trans (min_le_right _ _)
  set μ := chordal k (Word.two l r P q) with hμ
  have : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_chordal hk.1 (N10_6Fin.two_ordered hP hq)
  have : IsProbabilityMeasure (chordal k (Word.two r l q P)) := StageLaw.isProbabilityMeasure_chordal hk.1 (N10_6Fin.two_ordered hq hP)
  have a1 : μ.real (MB D (θ * D))ᶜ ≤ 1 / 4 := H1 θ hθ0 hθ1 P q D hP hD hqD
  have a2 : μ.real (MB (-D) (θ * D))ᶜ ≤ 1 / 4 := by
    refine le_trans ?_ (H2 θ hθ0 hθ2 q P D hq hD hPD)
    rw [hμ, mirror_swap hk.1 hP hq, measureReal_def, Measure.map_apply (measurable_cmap iso_mirror) (measurableSet_MB _ _).compl]
    exact measureReal_mono (fun c hc hc' => hc (mirror_MB hc')) (measure_ne_top _ _)
  have a3 : μ.real (MB D (θ * D) ∩ MB (-D) (θ * D))ᶜ ≤ 1 / 2 := by
    rw [Set.compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    linarith
  rw [probReal_compl_eq_one_sub ((measurableSet_MB _ _).inter (measurableSet_MB _ _))] at a3
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [measureReal_def, h0, ENNReal.toReal_zero] at a3
  norm_num at a3

end IGBlueprint.Lib.N11_2FinUp
