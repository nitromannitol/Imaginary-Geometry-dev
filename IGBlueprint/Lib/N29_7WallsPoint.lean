import IGBlueprint.Lib.N29_7WallsChart
import IGBlueprint.Lib.N27_5BankCross

/-!
# Node 29.7: the boundary point of a wall in a disk chart

A conformal map of the half-plane into the exterior at one time, which runs into the trace
along a real interval, is seen in the disk coordinate of that time with one boundary point at
the middle of the interval, and its image contains a whole neighbourhood of that point in the
disk. No reflection is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N21_3

theorem boundary_point {e : PlaneRay} {t : ℝ} (hu : reciprocalDisk (e.trace t) t (e.inv t))
    {q : ℂ → ℂ} {x δ : ℝ} (hδ : 0 < δ) (hd : DifferentiableOn ℂ q IGBlueprint.H)
    (hinj : InjOn q IGBlueprint.H) (hm : ∀ z ∈ IGBlueprint.H, q z ∈ e.exterior t)
    (hlim : ∀ y ∈ Ioo (x - δ) (x + δ),
      Tendsto q (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (q y)) ∧ q y ∉ e.exterior t)
    (hcount : {y : ℝ | q y = q x}.Countable) :
    ∃ ξ ∈ circle, Tendsto (fun z => e.jCoord t (q z)) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝[D] ξ) ∧
      ∀ᶠ w in 𝓝[D] ξ, ∃ z ∈ IGBlueprint.H, e.jCoord t (q z) = w := by
  set G : ℂ → ℂ := fun z => e.jCoord t (q z) with hG
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const continuous_im
  have hGd : DifferentiableOn ℂ G IGBlueprint.H := (differentiableOn_jCoord hu).comp hd hm
  have hGD : ∀ z ∈ IGBlueprint.H, G z ∈ D := fun z hz => (jCoord_mem hu (hm z hz)).1
  have hGq : ∀ z ∈ IGBlueprint.H, chart (e.inv t) (G z) = q z := fun z hz =>
    chart_jCoord hu (hm z hz)
  -- the boundary values along the interval
  have key : ∀ y ∈ Ioo (x - δ) (x + δ), ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ e.inv t (pt ζ) = pt (q y) ∧
      Tendsto G (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 ζ) := by
    intro y hy
    set s : ℝ := min (y - (x - δ)) (x + δ - y) with hs
    have hs0 : 0 < s := lt_min (by linarith [hy.1]) (by linarith [hy.2])
    have hs1 : s ≤ y - (x - δ) := min_le_left _ _
    have hs2 : s ≤ x + δ - y := min_le_right _ _
    set A : ℂ → ℂ := fun w => (y : ℂ) + (s : ℂ) * w with hA
    have hAH : ∀ w ∈ IGBlueprint.H, A w ∈ IGBlueprint.H := by
      intro w hw
      show 0 < (A w).im
      simp only [hA, add_im, ofReal_im, zero_add, im_ofReal_mul]
      exact mul_pos hs0 hw
    have hAreal : ∀ v : ℝ, A v = ((y + s * v : ℝ) : ℂ) := fun v => by
      simp only [hA]
      push_cast
      ring
    have hAt : ∀ v : ℝ, Tendsto A (𝓝[halfDisk 1] (v : ℂ)) (𝓝[IGBlueprint.H] (A v)) := fun v =>
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_nhdsWithin_of_tendsto_nhds
          ((by fun_prop : Continuous A).tendsto _))
        (eventually_nhdsWithin_of_forall fun w hw => hAH w hw.1)
    have hval : ∀ v ∈ Ioo ((0 : ℝ) - 1 / 2) (0 + 1 / 2), ∃ y', y' ∉ e.exterior t ∧
        Tendsto (fun w => q (A w) - 0) (𝓝[halfDisk 1] (v : ℂ)) (𝓝 y') := by
      intro v hv
      have h1 : y + s * v ∈ Ioo (x - δ) (x + δ) := by
        have a1 : s * (-1) ≤ s * v := mul_le_mul_of_nonneg_left (by linarith [hv.1]) hs0.le
        have a2 : s * v ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith [hv.2]) hs0.le
        have a3 : s * (-(1 / 2)) ≤ s * v :=
          mul_le_mul_of_nonneg_left (by linarith [hv.1]) hs0.le
        exact ⟨by linarith, by linarith⟩
      refine ⟨q (A v), ?_, ?_⟩
      · rw [hAreal]
        exact (hlim _ h1).2
      · simp only [sub_zero]
        have h2 := (hlim _ h1).1
        rw [← hAreal] at h2
        exact h2.comp (hAt v)
    have h0 : (0 : ℝ) ∈ Ioo ((0 : ℝ) - 1 / 2) (0 + 1 / 2) := by constructor <;> norm_num
    obtain ⟨y0, -, hy0⟩ := hval 0 h0
    have hy0' : y0 = q y := by
      have h2 := (hlim y hy).1
      have hA0 : A ((0 : ℝ) : ℂ) = y := by simp [hA]
      have h3 := hA0 ▸ hAt 0
      have h4 := h2.comp h3
      have : (𝓝[halfDisk 1] ((0 : ℝ) : ℂ)).NeBot :=
        N27_5.neBot_halfDisk_one (by constructor <;> norm_num)
      refine tendsto_nhds_unique (hy0.congr fun w => ?_) h4
      simp only [sub_zero, Function.comp]
    obtain ⟨ζ, hζ, hinv, ht⟩ := N27_5.coord_limit hu (f := fun w => q (A w)) (z0 := 0)
      (y0 := y0) (x0 := 0) (δ := 1 / 2)
      (hd.comp (by fun_prop : Differentiable ℂ A).differentiableOn fun w hw => hAH w hw.1)
      (fun w hw => by simpa only [sub_zero] using hm _ (hAH w hw.1)) (by norm_num)
      (fun w hw => ⟨hw.2, by
        have h1 := hw.1
        rw [ofReal_zero] at h1
        exact ball_subset_ball (by norm_num) h1⟩)
      (fun v hv => by
        have := hv.1
        have := hv.2
        exact ⟨by linarith, by linarith⟩) hval hy0
    refine ⟨ζ, hζ, hy0' ▸ hinv, ?_⟩
    set B : ℂ → ℂ := fun z => (z - y) / s with hB
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
    have hAB : ∀ z, A (B z) = z := fun z => by
      simp only [hA, hB]
      field_simp
      ring
    have hBt : Tendsto B (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝[halfDisk 1] ((0 : ℝ) : ℂ)) := by
      have hc : Tendsto B (𝓝 (y : ℂ)) (𝓝 ((0 : ℝ) : ℂ)) := by
        have := (by fun_prop : Continuous B).tendsto (y : ℂ)
        simpa [hB] using this
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_nhdsWithin_of_tendsto_nhds hc) ?_
      have h1 : ∀ᶠ z in 𝓝 (y : ℂ), B z ∈ ball (0 : ℂ) 1 := by
        refine hc.eventually (isOpen_ball.mem_nhds ?_)
        simp
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with z hz h2
      refine ⟨?_, h2⟩
      show 0 < (B z).im
      simp only [hB, div_ofReal_im, sub_im, ofReal_im, sub_zero]
      exact div_pos hz hs0
    have h5 := (tendsto_nhdsWithin_iff.1 ht).1.comp hBt
    refine h5.congr fun z => ?_
    simp only [Function.comp, sub_zero, hAB, hG]
  have hx : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ, hξinv, hξt⟩ := key x hx
  have hξD : Tendsto G (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝[D] ξ) :=
    tendsto_nhdsWithin_iff.2 ⟨hξt, eventually_nhdsWithin_of_forall hGD⟩
  refine ⟨ξ, mem_sphere_zero_iff_norm.2 hξ, hξD, ?_⟩
  -- a radius whose two ends are not seen at the same point
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r ∈ Ioo (0 : ℝ) (δ / 2), q (x + r : ℝ) ≠ q x ∧
      q (x - r : ℝ) ≠ q x := by
    have hbad : ((fun r : ℝ => x + r) ⁻¹' {y : ℝ | q y = q x} ∪
        (fun r : ℝ => x - r) ⁻¹' {y : ℝ | q y = q x}).Countable :=
      (hcount.preimage (add_right_injective x)).union (hcount.preimage (sub_right_injective))
    by_contra hcon
    have hsub : Ioo (0 : ℝ) (δ / 2) ⊆ (fun r : ℝ => x + r) ⁻¹' {y : ℝ | q y = q x} ∪
        (fun r : ℝ => x - r) ⁻¹' {y : ℝ | q y = q x} := by
      intro r hr
      by_contra h
      rw [mem_union, not_or] at h
      exact hcon ⟨r, hr, h.1, h.2⟩
    have h0 := measure_mono_null hsub (hbad.measure_zero volume)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hrx : ∀ y : ℝ, |y - x| ≤ r → y ∈ Ioo (x - δ) (x + δ) := fun y hy => by
    rw [abs_le] at hy
    exact ⟨by linarith [hy.1, hr.2], by linarith [hy.2, hr.2]⟩
  -- a sequence in the half-disk, after a subsequence
  have hsub : ∀ z : ℕ → ℂ, (∀ n, z n ∈ IGBlueprint.H ∧ ‖z n - x‖ ≤ r) →
      ∃ z0 : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 z0) ∧ ‖z0 - x‖ ≤ r ∧
        (z0 ∈ IGBlueprint.H ∨ ∃ y : ℝ, z0 = y ∧ |y - x| ≤ r ∧
          Tendsto (z ∘ φ) atTop (𝓝[IGBlueprint.H] (y : ℂ))) := by
    intro z hz
    obtain ⟨z0, hz0, φ, hφ, ht⟩ := (isCompact_closedBall (x : ℂ) r).tendsto_subseq (x := z)
      fun n => mem_closedBall_iff_norm.2 (hz n).2
    have hz0' : ‖z0 - x‖ ≤ r := mem_closedBall_iff_norm.1 hz0
    refine ⟨z0, φ, hφ, ht, hz0', ?_⟩
    have him : 0 ≤ z0.im :=
      ge_of_tendsto' ((continuous_im.tendsto z0).comp ht) fun n => le_of_lt (hz (φ n)).1
    rcases him.lt_or_eq with h | h
    · exact Or.inl h
    · have hre : z0 = (z0.re : ℂ) := Complex.ext rfl (by simp [← h])
      refine Or.inr ⟨z0.re, hre, ?_, ?_⟩
      · have := hz0'
        rw [hre, ← ofReal_sub, norm_real, Real.norm_eq_abs] at this
        exact this
      · rw [← hre]
        exact tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => (hz (φ n)).1⟩
  have hcont : ∀ z0 ∈ IGBlueprint.H, ContinuousAt G z0 := fun z0 h =>
    (hGd.differentiableAt (hH.mem_nhds h)).continuousAt
  -- the image of the arc stays away from the boundary point
  obtain ⟨ε, hε, harc⟩ : ∃ ε > 0, ∀ z ∈ IGBlueprint.H, ‖z - x‖ = r → ε ≤ ‖G z - ξ‖ := by
    by_contra hcon
    have h1 : ∀ n : ℕ, ∃ z ∈ IGBlueprint.H, ‖z - x‖ = r ∧ ‖G z - ξ‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      by_contra h
      refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, fun z hz hzr => ?_⟩
      exact le_of_not_gt fun hlt => h ⟨z, hz, hzr, hlt⟩
    choose z hzH hzr hzG using h1
    obtain ⟨z0, φ, hφ, ht, -, hcase⟩ := hsub z fun n => ⟨hzH n, (hzr n).le⟩
    have hz0r : ‖z0 - x‖ = r :=
      tendsto_nhds_unique ((ht.sub_const _).norm)
        (tendsto_const_nhds.congr fun n => (hzr (φ n)).symm)
    have hGξ : Tendsto (G ∘ z ∘ φ) atTop (𝓝 ξ) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hzG (φ n)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    rcases hcase with h | ⟨y, hy, hyr, htH⟩
    · have h2 := tendsto_nhds_unique ((hcont z0 h).tendsto.comp ht) hGξ
      have h3 := hGD z0 h
      rw [h2, D, mem_ball_zero_iff, hξ] at h3
      exact lt_irrefl _ h3
    · obtain ⟨ζ, -, hinv, hζt⟩ := key y (hrx y hyr)
      have h2 := tendsto_nhds_unique (hζt.comp htH) hGξ
      rw [h2, hξinv] at hinv
      have h3 : q x = q y := OnePoint.coe_eq_coe.1 hinv
      have h4 : |y - x| = r := by
        rw [← hz0r, hy, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      rcases (abs_eq hr.1.le).1 h4 with h5 | h5
      · rw [show y = x + r by linarith] at h3
        exact hr1 h3.symm
      · rw [show y = x - r by linarith] at h3
        exact hr2 h3.symm
  set U : Set ℂ := IGBlueprint.H ∩ ball (x : ℂ) r with hU
  have hUo : IsOpen U := hH.inter isOpen_ball
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hVo : IsOpen (G '' U) := by
    have han : AnalyticOnNhd ℂ G U := (hGd.analyticOnNhd hH).mono inter_subset_left
    rcases han.is_constant_or_isOpen hUc with ⟨w, hw⟩ | h
    · exfalso
      have hmem : ∀ s : ℝ, 0 < s → s < r → (x : ℂ) + (s : ℂ) * I ∈ U := by
        intro s hs0 hsr
        refine ⟨?_, ?_⟩
        · show 0 < ((x : ℂ) + (s : ℂ) * I).im
          simpa using hs0
        · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
            Real.norm_eq_abs, abs_of_pos hs0]
          exact hsr
      have a1 := hmem (r / 2) (by linarith [hr.1]) (by linarith [hr.1])
      have a2 := hmem (r / 3) (by linarith [hr.1]) (by linarith [hr.1])
      have h1 : q ((x : ℂ) + ((r / 2 : ℝ) : ℂ) * I) = q ((x : ℂ) + ((r / 3 : ℝ) : ℂ) * I) := by
        rw [← hGq _ a1.1, ← hGq _ a2.1, hw _ a1, hw _ a2]
      have h2 := congrArg Complex.im (hinj a1.1 a2.1 h1)
      simp at h2
      linarith [hr.1]
    · exact h U Subset.rfl hUo
  set ε' : ℝ := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  set V : Set ℂ := ball ξ ε' ∩ D with hV
  have hVc : IsPreconnected V := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hVU : V ⊆ G '' U := by
    refine hVc.subset_of_closure_inter_subset hVo ?_ ?_
    · have : (𝓝[IGBlueprint.H] (x : ℂ)).NeBot := N27_5.neBot_upper x
      have h1 : ∀ᶠ z in 𝓝[IGBlueprint.H] (x : ℂ), G z ∈ ball ξ ε' :=
        hξt.eventually (ball_mem_nhds _ hε'0)
      have h2 : ∀ᶠ z in 𝓝[IGBlueprint.H] (x : ℂ), z ∈ ball (x : ℂ) r :=
        nhdsWithin_le_nhds (ball_mem_nhds _ hr.1)
      obtain ⟨z, hz1, hz2, hz3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
      exact ⟨G z, ⟨hz1, hGD z hz3⟩, z, ⟨hz3, hz2⟩, rfl⟩
    · rintro w ⟨hwc, hwb, hwD⟩
      obtain ⟨w', hw', hwt⟩ := mem_closure_iff_seq_limit.1 hwc
      choose z hzU hzw using hw'
      obtain ⟨z0, φ, hφ, ht, hz0r, hcase⟩ := hsub z fun n =>
        ⟨(hzU n).1, (mem_ball_iff_norm.1 (hzU n).2).le⟩
      have hGw : Tendsto (G ∘ z ∘ φ) atTop (𝓝 w) :=
        (hwt.comp hφ.tendsto_atTop).congr fun n => (hzw (φ n)).symm
      rcases hcase with h | ⟨y, -, hyr, htH⟩
      · have h2 : G z0 = w := tendsto_nhds_unique ((hcont z0 h).tendsto.comp ht) hGw
        rcases hz0r.lt_or_eq with hlt | heq
        · exact ⟨z0, ⟨h, mem_ball_iff_norm.2 hlt⟩, h2⟩
        · have h3 := harc z0 h heq
          rw [h2, ← dist_eq_norm] at h3
          exact absurd (mem_ball.1 hwb) (not_lt.2 ((min_le_left _ _).trans h3))
      · obtain ⟨ζ, hζ, -, hζt⟩ := key y (hrx y hyr)
        have h2 := tendsto_nhds_unique (hζt.comp htH) hGw
        rw [D, mem_ball_zero_iff, ← h2, hζ] at hwD
        exact absurd hwD (lt_irrefl _)
  filter_upwards [inter_mem_nhdsWithin D (ball_mem_nhds ξ hε'0)] with w hw
  obtain ⟨z, hz, hzw⟩ := hVU ⟨hw.2, hw.1⟩
  exact ⟨z, hz.1, hzw⟩

/-- **A boundary chart from one later time.** What is left of a wall chart is the value of
the corrected terminal mean. -/
theorem wallChart_of_time {p : Seed} {u v : ℝ} {a : Ray} {l : Lens} {x δ : ℝ} (t : ℚ)
    (hu : reciprocalDisk ((Ray.atClock ⊤ a (t : ℝ)).trace t) t
      ((Ray.atClock ⊤ a (t : ℝ)).inv t))
    (hδ : 0 < δ) (hd : DifferentiableOn ℂ l.project IGBlueprint.H)
    (hinj : InjOn l.project IGBlueprint.H)
    (hm : ∀ z ∈ IGBlueprint.H, l.project z ∈ (Ray.atClock ⊤ a (t : ℝ)).exterior t)
    (hslit : ∀ z ∈ IGBlueprint.H, l.project z ∈ Slit p u a)
    (hlim : ∀ y ∈ Ioo (x - δ) (x + δ),
      Tendsto l.project (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (l.project y)) ∧
        l.project y ∉ (Ray.atClock ⊤ a (t : ℝ)).exterior t)
    (hcount : {y : ℝ | l.project y = l.project x}.Countable)
    (hval : Tendsto (chartMean p u v a t l) (𝓝[H] (x : ℂ))
      (𝓝 ((coneHeights p ((v - u) * p.σ)).value x))) :
    WallChart p u v a l x := by
  obtain ⟨ξ, hξ, ht, hsur⟩ := boundary_point hu hδ hd hinj hm hlim hcount
  have hf : ∀ z ∈ IGBlueprint.H, localCoord ((Ray.atClock ⊤ a (t : ℝ)).inv (t : ℝ))
      ((Ray.atClock ⊤ a (t : ℝ)).jCoord t (l.project z)) = l.project z := fun z hz =>
    chart_jCoord hu (hm z hz)
  refine ⟨t, fun z => (Ray.atClock ⊤ a (t : ℝ)).jCoord t (l.project z), ξ, hξ, ht,
    eventually_nhdsWithin_of_forall fun z hz => hf z hz, ?_, hval⟩
  filter_upwards [hsur] with w hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [hf z hz]
  exact hslit z hz

end IGBlueprint.Lib.N29_7
