import Mathlib
import IGBlueprint.Lib.PrintedSewSplit

/-! # Sewing a sphere: solving the equation

Two uniqueness statements by the maximum modulus principle, then the Fredholm alternative gives
the two charts `F` and `G` with `F = G ∘ phi` near the circle. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory Asymptotics Bornology
open scoped Real Interval

namespace IGBlueprint.PrintedIV.Sew

namespace Annular

variable {phi : ℂ → ℂ} {a b : ℝ} (A : Annular phi a b)
include A

/-- A function on a disk and a function outside the curve which agree across the circle, the
latter vanishing at infinity, are both zero. -/
theorem uniq_disk (hor : (inside phi).Nonempty) {r1 r2 : ℝ} (h0 : 0 < r1) (ha1 : a < r1)
    (h1 : r1 < 1) (h2 : 1 < r2) (hb2 : r2 < b) {P Q : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 r2))
    (hQ : ∀ u, u ∉ phi '' sphere 0 r1 → DifferentiableAt ℂ Q u)
    (hQ0 : Tendsto Q (cocompact ℂ) (𝓝 0))
    (hPQ : ∀ z ∈ ann r1 r2, P z = Q (phi z)) :
    (∀ z ∈ ball (0:ℂ) r2, P z = 0) ∧
      (∀ u, u ∉ curve phi → wind phi u = 0 → Q u = 0) := by
  obtain ⟨hin, hout, -⟩ := A.sides hor
  set O := {u | u ∉ curve phi ∧ wind phi u = 0} with hOdef
  have hOo : IsOpen O := A.isOpen_side 0
  have hOc : IsPreconnected O :=
    (A.isPreconnected_side hor h0.le ha1.le h1 h2 hb2.le).2
  have hr1U : sphere (0:ℂ) r1 ⊆ ann a b := by
    intro w hw
    have : ‖w‖ = r1 := mem_sphere_zero_iff_norm.1 hw
    exact ⟨this.symm ▸ ha1, this.symm ▸ h1.trans A.hb⟩
  -- `Q` is holomorphic on the outer side and on the curve
  have hQd : ∀ u ∈ O ∪ curve phi, DifferentiableAt ℂ Q u := by
    rintro u hu
    refine hQ u ?_
    rintro ⟨w, hw, rfl⟩
    have hwn : ‖w‖ = r1 := mem_sphere_zero_iff_norm.1 hw
    rcases hu with hu | ⟨v, hv, he⟩
    · have h3 := (mem_inside_iff phi _).1
        (hin w (by rw [hwn]; exact ha1) (norm_nonneg w) (by rw [hwn]; exact h1))
      exact one_ne_zero (h3.2.symm.trans hu.2)
    · have := A.hi (A.sphere_subset A.ha A.hb hv) (hr1U hw) he
      rw [this] at hv
      exact h1.ne (hwn.symm.trans (mem_sphere_zero_iff_norm.1 hv))
  have h1r : sphere (0:ℂ) 1 ⊆ ball 0 r2 := fun z hz =>
    mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hz]; exact h2)
  obtain ⟨zs, hzs, hmax⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) (hP.continuousOn.mono h1r).norm
  set M := ‖P zs‖ with hM
  have hPM : ∀ z ∈ sphere (0:ℂ) 1, ‖P z‖ ≤ M := fun z hz => hmax hz
  have hann : sphere (0:ℂ) 1 ⊆ ann r1 r2 := fun z hz => by
    have : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    exact ⟨this.symm ▸ h1, this.symm ▸ h2⟩
  -- maximum modulus outside the curve
  have hQM : ∀ u ∈ O, ‖Q u‖ ≤ M := by
    intro u hu
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨R0, hR0⟩ := A.isCompact_curve.isBounded.exists_norm_le
    have hQε : ∀ᶠ v in cocompact ℂ, ‖Q v‖ < ε := by
      have := (tendsto_zero_iff_norm_tendsto_zero.1 hQ0).eventually (gt_mem_nhds hε)
      exact this
    obtain ⟨R1, -, hR1⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
      (by rw [Metric.cobounded_eq_cocompact]; exact hQε)
    set R := max (max R0 R1) ‖u‖ + 1 with hR
    have hRR0 : R0 < R := by
      have := le_max_left (max R0 R1) ‖u‖
      have := le_max_left R0 R1
      linarith
    have hRR1 : R1 ≤ R := by
      have := le_max_left (max R0 R1) ‖u‖
      have := le_max_right R0 R1
      linarith
    have huR : ‖u‖ < R := by
      have := le_max_right (max R0 R1) ‖u‖
      linarith
    set W := O ∩ ball 0 R with hW
    have hWcl : closure W ⊆ O ∪ curve phi :=
      (closure_mono inter_subset_left).trans (A.closure_side 0)
    have hdc : DiffContOnCl ℂ Q W :=
      ⟨fun v hv => (hQd v (Or.inl hv.1)).differentiableWithinAt,
        fun v hv => (hQd v (hWcl hv)).continuousAt.continuousWithinAt⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball.subset inter_subset_right) hdc (fun v hv => ?_)
      (subset_closure ⟨hu, mem_ball_zero_iff.2 huR⟩)
    rcases frontier_inter_subset O (ball 0 R) hv with ⟨hv1, -⟩ | ⟨hv1, hv2⟩
    · obtain ⟨z, hz, rfl⟩ := A.frontier_side 0 hv1
      rw [← hPQ z (hann hz)]
      exact (hPM z hz).trans (le_add_of_nonneg_right hε.le)
    · have hvR : ‖v‖ = R :=
        mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hv2)
      have h3 : ‖Q v‖ < ε := hR1 (show R1 ≤ ‖v‖ from hvR.symm ▸ hRR1)
      exact h3.le.trans (le_add_of_nonneg_left (norm_nonneg _))
  -- maximum modulus on the disk
  have hPb : ∀ z ∈ ball (0:ℂ) r2, ‖P z‖ ≤ M := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rcases le_or_gt ‖z‖ 1 with h | h
    · have hcl : closedBall (0:ℂ) 1 ⊆ ball 0 r2 := closedBall_subset_ball h2
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) 1) isBounded_ball
        (DifferentiableOn.diffContOnCl (hP.mono (closure_ball_subset_closedBall.trans hcl)))
        (fun w hw => hPM w (frontier_ball_subset_sphere hw)) ?_
      rw [closure_ball (0:ℂ) one_ne_zero]
      exact mem_closedBall_zero_iff.2 h
    · rw [hPQ z ⟨h1.trans h, hz⟩]
      exact hQM _ (hout z h (hz.trans hb2))
  have hzsb : zs ∈ ball (0:ℂ) r2 := h1r hzs
  have hconst : EqOn P (Function.const ℂ (P zs)) (ball 0 r2) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0:ℂ) r2).isPreconnected
      isOpen_ball hP hzsb fun z hz => hPb z hz
  set k := P zs with hk
  have hsub2 : ann 1 r2 ⊆ ann a b := fun w hw => ⟨A.ha.trans hw.1, hw.2.trans hb2⟩
  have hQk : EqOn Q (fun _ => k) O := by
    have hz2 : ((((1 + r2) / 2 : ℝ)) : ℂ) ∈ ann 1 r2 := by
      have h : ‖((((1 + r2) / 2 : ℝ)) : ℂ)‖ = (1 + r2) / 2 := by
        rw [norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨h.symm ▸ (by linarith), h.symm ▸ (by linarith)⟩
    have hmemO : ∀ z ∈ ann 1 r2, phi z ∈ O := fun z hz => hout z hz.1 (hz.2.trans hb2)
    have hQa : AnalyticOnNhd ℂ Q O :=
      DifferentiableOn.analyticOnNhd (fun v hv => (hQd v (Or.inl hv)).differentiableWithinAt) hOo
    refine hQa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hOc (hmemO _ hz2) ?_
    refine mem_of_superset ((A.isOpen_image (isOpen_ann 1 r2) hsub2).mem_nhds
      (mem_image_of_mem phi hz2)) ?_
    rintro _ ⟨z, hz, rfl⟩
    show Q (phi z) = k
    rw [← hPQ z ⟨h1.trans hz.1, hz.2⟩]
    exact hconst (mem_ball_zero_iff.2 hz.2)
  have hk0 : k = 0 := by
    obtain ⟨R, hR0, hR⟩ := A.exists_far
    have hev : ∀ᶠ v in cocompact ℂ, k = Q v := by
      filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R] with v hv
      exact (hQk (hR v hv)).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hQ0
  refine ⟨fun z hz => ?_, fun u hu hw => ?_⟩
  · rw [hconst hz, Function.const_apply, hk0]
  · rw [hQk ⟨hu, hw⟩, hk0]

/-- A function outside a disk, vanishing at infinity, and a function inside the curve which agree
across the circle are both zero. -/
theorem uniq_ext (hor : (inside phi).Nonempty) {r1 r2 : ℝ} (h0 : 0 < r1) (ha1 : a < r1)
    (h1 : r1 < 1) (h2 : 1 < r2) (hb2 : r2 < b) {P Q : ℂ → ℂ}
    (hP : ∀ z : ℂ, r1 < ‖z‖ → DifferentiableAt ℂ P z)
    (hP0 : Tendsto P (cocompact ℂ) (𝓝 0))
    (hQ : ∀ u, u ∉ phi '' sphere 0 r2 → DifferentiableAt ℂ Q u)
    (hPQ : ∀ z ∈ ann r1 r2, P z = Q (phi z)) :
    ∀ z : ℂ, r1 < ‖z‖ → P z = 0 := by
  obtain ⟨hin, hout, -⟩ := A.sides hor
  set O := {u | u ∉ curve phi ∧ wind phi u = 1} with hOdef
  have hr2U : sphere (0:ℂ) r2 ⊆ ann a b := by
    intro w hw
    have : ‖w‖ = r2 := mem_sphere_zero_iff_norm.1 hw
    exact ⟨this.symm ▸ A.ha.trans h2, this.symm ▸ hb2⟩
  have hQd : ∀ u ∈ O ∪ curve phi, DifferentiableAt ℂ Q u := by
    rintro u hu
    refine hQ u ?_
    rintro ⟨w, hw, rfl⟩
    have hwn : ‖w‖ = r2 := mem_sphere_zero_iff_norm.1 hw
    rcases hu with hu | ⟨v, hv, he⟩
    · have h3 := hout w (by rw [hwn]; exact h2) (by rw [hwn]; exact hb2)
      exact one_ne_zero (hu.2.symm.trans h3.2)
    · have := A.hi (A.sphere_subset A.ha A.hb hv) (hr2U hw) he
      rw [this] at hv
      exact h2.ne' (hwn.symm.trans (mem_sphere_zero_iff_norm.1 hv))
  have hann : sphere (0:ℂ) 1 ⊆ ann r1 r2 := fun z hz => by
    have : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    exact ⟨this.symm ▸ h1, this.symm ▸ h2⟩
  have h1P : ∀ z ∈ sphere (0:ℂ) 1, r1 < ‖z‖ := fun z hz => (hann hz).1
  obtain ⟨zs, hzs, hmax⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one)
    (ContinuousOn.norm fun z hz => (hP z (h1P z hz)).continuousAt.continuousWithinAt)
  set M := ‖P zs‖ with hM
  have hPM : ∀ z ∈ sphere (0:ℂ) 1, ‖P z‖ ≤ M := fun z hz => hmax hz
  -- maximum modulus inside the curve
  have hOb : IsBounded O := by
    obtain ⟨R, -, hR⟩ := A.exists_far
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun u hu => ?_⟩
    by_contra h
    exact one_ne_zero (hu.2.symm.trans (hR u (not_le.1 h)).2)
  have hQM : ∀ u ∈ O, ‖Q u‖ ≤ M := by
    intro u hu
    have hdc : DiffContOnCl ℂ Q O :=
      ⟨fun v hv => (hQd v (Or.inl hv)).differentiableWithinAt,
        fun v hv => (hQd v (A.closure_side 1 hv)).continuousAt.continuousWithinAt⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hOb hdc (fun v hv => ?_)
      (subset_closure hu)
    obtain ⟨z, hz, rfl⟩ := A.frontier_side 1 hv
    rw [← hPQ z (hann hz)]
    exact hPM z hz
  -- maximum modulus outside the disk
  have hPb : ∀ z : ℂ, r1 < ‖z‖ → ‖P z‖ ≤ M := by
    intro z hz
    rcases lt_or_ge ‖z‖ 1 with h | h
    · rw [hPQ z ⟨hz, h.trans h2⟩]
      exact hQM _ ((mem_inside_iff phi _).1 (hin z (ha1.trans hz) (norm_nonneg z) h))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hPε : ∀ᶠ v in cocompact ℂ, ‖P v‖ < ε :=
      (tendsto_zero_iff_norm_tendsto_zero.1 hP0).eventually (gt_mem_nhds hε)
    obtain ⟨R1, -, hR1⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
      (by rw [Metric.cobounded_eq_cocompact]; exact hPε)
    set R := max R1 ‖z‖ + 1 with hR
    have hzR : ‖z‖ < R := by
      have := le_max_right R1 ‖z‖
      linarith
    have hRR1 : R1 ≤ R := by
      have := le_max_left R1 ‖z‖
      linarith
    set W : Set ℂ := ball 0 R ∩ (closedBall 0 1)ᶜ with hW
    have hWcl : ∀ v ∈ closure W, r1 < ‖v‖ := by
      intro v hv
      have h3 : closure W ⊆ {v : ℂ | 1 ≤ ‖v‖} :=
        closure_minimal (fun w hw => (not_le.1 fun hc => hw.2 (mem_closedBall_zero_iff.2 hc)).le)
          (isClosed_le continuous_const continuous_norm)
      exact h1.trans_le (h3 hv)
    have hdc : DiffContOnCl ℂ P W :=
      ⟨fun v hv => (hP v (hWcl v (subset_closure hv))).differentiableWithinAt,
        fun v hv => (hP v (hWcl v hv)).continuousAt.continuousWithinAt⟩
    have hfr : ∀ v ∈ frontier W, ‖P v‖ ≤ M + ε := by
      intro v hv
      rcases frontier_inter_subset (ball (0:ℂ) R) (closedBall 0 1)ᶜ hv with
        ⟨hv1, -⟩ | ⟨-, hv2⟩
      · have hvR : ‖v‖ = R :=
          mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hv1)
        have h3 : ‖P v‖ < ε := hR1 (show R1 ≤ ‖v‖ from hvR.symm ▸ hRR1)
        exact h3.le.trans (le_add_of_nonneg_left (norm_nonneg _))
      · rw [frontier_compl] at hv2
        have h3 := frontier_closedBall_subset_sphere hv2
        exact (hPM v h3).trans (le_add_of_nonneg_right hε.le)
    have hWb : IsBounded W := isBounded_ball.subset inter_subset_left
    rcases h.lt_or_eq with h' | h'
    · refine Complex.norm_le_of_forall_mem_frontier_norm_le hWb hdc hfr (subset_closure ?_)
      exact ⟨mem_ball_zero_iff.2 hzR, fun hc => (not_le.2 h') (mem_closedBall_zero_iff.1 hc)⟩
    · exact (hPM z (mem_sphere_zero_iff_norm.2 h'.symm)).trans (le_add_of_nonneg_right hε.le)
  set E : Set ℂ := {z | ‖z‖ ∈ Ioi r1} with hE
  have hEo : IsOpen E := isOpen_lt continuous_const continuous_norm
  have hEc : IsPreconnected E :=
    isPreconnected_norm_mem isPreconnected_Ioi fun x hx => h0.le.trans (le_of_lt hx)
  have hconst : EqOn P (Function.const ℂ (P zs)) E :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hEc hEo
      (fun z hz => (hP z hz).differentiableWithinAt) (h1P zs hzs) fun z hz => hPb z hz
  have hk0 : P zs = 0 := by
    have hev : ∀ᶠ v in cocompact ℂ, P zs = P v := by
      filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop r1] with v hv
      exact (hconst hv).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hP0
  intro z hz
  rw [hconst hz, Function.const_apply, hk0]

/-! ## The Cauchy transforms used in the splitting -/

theorem differentiableAt_cau_id {m : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hm : ContinuousOn m (sphere 0 s)) {u : ℂ} (hu : ‖u‖ ≠ s) :
    DifferentiableAt ℂ (cau id m s) u := by
  have h := hasDerivAt_circle_cauchy (q := id) (m := m) hs continuousOn_id hm (u := u)
    (by
      rw [image_id]
      exact fun h => hu (mem_sphere_zero_iff_norm.1 h))
  exact (h.const_mul (2 * π * I)⁻¹).differentiableAt

theorem differentiableAt_cau_phi {m : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s) (hsa : a < s) (hsb : s < b)
    (hm : ContinuousOn m (sphere 0 s)) {u : ℂ} (hu : u ∉ phi '' sphere 0 s) :
    DifferentiableAt ℂ (cau phi m s) u := by
  have hsU : sphere (0:ℂ) s ⊆ ann a b := by
    intro w hw
    have : ‖w‖ = s := mem_sphere_zero_iff_norm.1 hw
    exact ⟨this.symm ▸ hsa, this.symm ▸ hsb⟩
  have h := hasDerivAt_circle_cauchy (q := phi) (m := m) hs (A.continuousOn.mono hsU) hm hu
  exact (h.const_mul (2 * π * I)⁻¹).differentiableAt

theorem tendsto_cau_id {m : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s) (hm : ContinuousOn m (sphere 0 s)) :
    Tendsto (cau id m s) (cocompact ℂ) (𝓝 0) := by
  have h := (tendsto_circle_cauchy (q := id) (m := m) hs continuousOn_id hm).const_mul
    (2 * π * I)⁻¹
  rw [mul_zero] at h
  exact h

theorem tendsto_cau_phi {m : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s) (hsa : a < s) (hsb : s < b)
    (hm : ContinuousOn m (sphere 0 s)) : Tendsto (cau phi m s) (cocompact ℂ) (𝓝 0) := by
  have hsU : sphere (0:ℂ) s ⊆ ann a b := by
    intro w hw
    have : ‖w‖ = s := mem_sphere_zero_iff_norm.1 hw
    exact ⟨this.symm ▸ hsa, this.symm ▸ hsb⟩
  have h := (tendsto_circle_cauchy (q := phi) (m := m) hs (A.continuousOn.mono hsU) hm).const_mul
    (2 * π * I)⁻¹
  rw [mul_zero] at h
  exact h

/-! ## The equation on the circle -/

/-- A solution on the circle extends to the annulus. -/
theorem extend {f0 g : ℂ → ℂ} (hf0 : ContinuousOn f0 (sphere 0 1))
    (hg : DifferentiableOn ℂ g (ann a b))
    (heq : ∀ z ∈ sphere (0:ℂ) 1,
      f0 z = g z + (2 * π * I)⁻¹ * ∮ w in C(0, 1), f0 w * kernel phi z w) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ann a b) ∧ EqOn f f0 (sphere 0 1) ∧
      ∀ z ∈ ann a b, f z = g z + (2 * π * I)⁻¹ * ∮ w in C(0, 1), f w * kernel phi z w := by
  set f : ℂ → ℂ := fun z => g z + (2 * π * I)⁻¹ * ∮ w in C(0, 1), f0 w * kernel phi z w with hf
  have h01 : EqOn f f0 (sphere 0 1) := fun z hz => (heq z hz).symm
  refine ⟨f, hg.add (A.differentiableOn_sewIntegral hf0), h01, fun z _ => ?_⟩
  have e : (∮ w in C(0, 1), f w * kernel phi z w) = ∮ w in C(0, 1), f0 w * kernel phi z w :=
    circleIntegral.integral_congr zero_le_one fun w hw => by
      show f w * kernel phi z w = f0 w * kernel phi z w
      rw [h01 hw]
  rw [e]

/-- The solution of the sewing equation with right side `z` gives the two charts. -/
theorem exists_charts (hor : (inside phi).Nonempty) {r1 r2 : ℝ} (h0 : 0 < r1) (ha1 : a < r1)
    (h1 : r1 < 1) (h2 : 1 < r2) (hb2 : r2 < b) :
    ∃ F G : ℂ → ℂ, (∀ z : ℂ, r1 < ‖z‖ → DifferentiableAt ℂ F z) ∧
      (∀ u, u ∉ phi '' sphere 0 r2 → DifferentiableAt ℂ G u) ∧
      (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹) ∧
      (∀ z ∈ ann r1 r2, F z = G (phi z)) := by
  have hS := A.sphere_subset A.ha A.hb
  have hr1U : sphere (0:ℂ) r1 ⊆ ann a b := by
    intro w hw
    have : ‖w‖ = r1 := mem_sphere_zero_iff_norm.1 hw
    exact ⟨this.symm ▸ ha1, this.symm ▸ h1.trans A.hb⟩
  have hr2U : sphere (0:ℂ) r2 ⊆ ann a b := by
    intro w hw
    have : ‖w‖ = r2 := mem_sphere_zero_iff_norm.1 hw
    exact ⟨this.symm ▸ A.ha.trans h2, this.symm ▸ hb2⟩
  have hr20 : (0:ℝ) ≤ r2 := zero_le_one.trans h2.le
  have hdphi : ContinuousOn (deriv phi) (ann a b) := A.continuousOn_deriv
  -- the operator on the circle
  obtain ⟨K, hKc, hK⟩ := exists_sewOperator (phi := phi) (isOpen_ann a b) A.hd A.hi hS
  -- extension of a continuous function on the circle to the plane
  have ext0 : ∀ h : C(sphere (0:ℂ) 1, ℂ), ∃ f0 : ℂ → ℂ, ContinuousOn f0 (sphere 0 1) ∧
      ∀ x : sphere (0:ℂ) 1, f0 x = h x := by
    intro h
    refine ⟨Function.extend Subtype.val h 0, ?_, fun x =>
      Subtype.val_injective.extend_apply h 0 x⟩
    rw [continuousOn_iff_continuous_restrict]
    have : (sphere (0:ℂ) 1).domRestrict (Function.extend Subtype.val h 0) = h := by
      funext x
      exact Subtype.val_injective.extend_apply h 0 x
    rw [this]
    exact h.continuous
  have hKint : ∀ (h : C(sphere (0:ℂ) 1, ℂ)) (f0 : ℂ → ℂ), (∀ x : sphere (0:ℂ) 1, f0 x = h x) →
      ContinuousOn f0 (sphere 0 1) → ∀ z : sphere (0:ℂ) 1,
      K h z = (2 * π * I)⁻¹ * ∮ w in C(0, 1), f0 w * kernel phi z w := by
    intro h f0 hf0 hf0c z
    have hsm : ∀ θ, circleMap 0 1 θ ∈ sphere (0:ℂ) 1 := fun θ =>
      circleMap_mem_sphere 0 zero_le_one θ
    have hcm : Measurable fun θ => (⟨circleMap 0 1 θ, hsm θ⟩ : sphere (0:ℂ) 1) :=
      ((continuous_circleMap 0 1).subtype_mk hsm).measurable
    have hkc : Continuous fun y : sphere (0:ℂ) 1 => kernel phi z y * y / (2 * π) * h y := by
      have hk : Continuous fun y : sphere (0:ℂ) 1 => kernel phi z y :=
        (continuousOn_kernel (phi := phi) (isOpen_ann a b) A.hd A.hi).comp_continuous
          (f := fun y : sphere (0:ℂ) 1 => ((z:ℂ), (y:ℂ))) (by fun_prop)
          fun y => ⟨hS z.2, hS y.2⟩
      exact ((hk.mul continuous_subtype_val).div_const _).mul h.continuous
    rw [hK h z, circleMeasure, integral_map hcm.aemeasurable hkc.aestronglyMeasurable,
      ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2 * π), circleIntegral,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have e : f0 (circleMap 0 1 θ) = h ⟨circleMap 0 1 θ, hsm θ⟩ := hf0 ⟨_, hsm θ⟩
    simp only [deriv_circleMap, smul_eq_mul, e]
    have hI : (I:ℂ) ≠ 0 := I_ne_zero
    have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  -- the splitting identities for a solution
  have split : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ann a b) → ∀ z ∈ ann r1 r2,
      f z = cau id f r2 z - cau id f r1 z ∧
      cau phi (fun w => f w * deriv phi w) r2 (phi z)
        = (2 * π * I)⁻¹ * (∮ w in C(0, 1), f w * kernel phi z w) + cau id f r2 z ∧
      cau phi (fun w => f w * deriv phi w) r1 (phi z)
        = (2 * π * I)⁻¹ * (∮ w in C(0, 1), f w * kernel phi z w) + cau id f r1 z := by
    intro f hf z hz
    exact ⟨A.split_disk hf h0 ha1 h1 h2 hb2 hz,
      A.split_curve hf h0 ha1 h1 h2 hb2 hz (h1.trans h2).le le_rfl hz.2.ne,
      A.split_curve hf h0 ha1 h1 h2 hb2 hz le_rfl (h1.trans h2).le hz.1.ne'⟩
  have hcm : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ann a b) →
      ContinuousOn f (sphere 0 r1) ∧ ContinuousOn f (sphere 0 r2) ∧
      ContinuousOn (fun w => f w * deriv phi w) (sphere 0 r1) ∧
      ContinuousOn (fun w => f w * deriv phi w) (sphere 0 r2) := fun f hf =>
    ⟨hf.continuousOn.mono hr1U, hf.continuousOn.mono hr2U,
      (hf.continuousOn.mono hr1U).mul (hdphi.mono hr1U),
      (hf.continuousOn.mono hr2U).mul (hdphi.mono hr2U)⟩
  have hball : ∀ m : ℂ → ℂ, ContinuousOn m (sphere 0 r2) →
      DifferentiableOn ℂ (cau id m r2) (ball 0 r2) := fun m hm z hz =>
    (A.differentiableAt_cau_id hr20 hm (mem_ball_zero_iff.1 hz).ne).differentiableWithinAt
  -- `1 - K` is injective
  have hinj : ¬ Module.End.HasEigenvalue (K : Module.End ℂ C(sphere (0:ℂ) 1, ℂ)) 1 := by
    intro hev
    obtain ⟨h, hh⟩ := hev.exists_hasEigenvector
    have hKh : K h = h := by
      have := hh.apply_eq_smul
      rwa [one_smul] at this
    obtain ⟨f0, hf0c, hf0⟩ := ext0 h
    obtain ⟨f, hf, hff0, hfeq⟩ := A.extend (g := fun _ => 0) hf0c (differentiableOn_const 0)
      (fun z hz => by
        have := hKint h f0 hf0 hf0c ⟨z, hz⟩
        rw [hKh] at this
        rw [zero_add, ← this]
        exact hf0 ⟨z, hz⟩)
    obtain ⟨m1, m2, m3, m4⟩ := hcm f hf
    have hA := A.uniq_disk hor h0 ha1 h1 h2 hb2 (P := cau id f r2)
      (Q := cau phi (fun w => f w * deriv phi w) r1) (hball f m2)
      (fun u hu => A.differentiableAt_cau_phi h0.le ha1 (h1.trans A.hb) m3 hu)
      (A.tendsto_cau_phi h0.le ha1 (h1.trans A.hb) m3)
      (fun z hz => by
        obtain ⟨e1, -, e3⟩ := split f hf z hz
        have e4 := hfeq z ⟨ha1.trans hz.1, hz.2.trans hb2⟩
        rw [zero_add] at e4
        linear_combination -e1 - e3 + e4)
    have hB := A.uniq_ext hor h0 ha1 h1 h2 hb2 (P := cau id f r1)
      (Q := fun u => -cau phi (fun w => f w * deriv phi w) r2 u)
      (fun z hz => A.differentiableAt_cau_id h0.le m1 hz.ne')
      (A.tendsto_cau_id h0.le m1)
      (fun u hu => (A.differentiableAt_cau_phi hr20 (A.ha.trans h2) hb2 m4 hu).neg)
      (fun z hz => by
        obtain ⟨e1, e2, -⟩ := split f hf z hz
        have e4 := hfeq z ⟨ha1.trans hz.1, hz.2.trans hb2⟩
        rw [zero_add] at e4
        have e5 : cau id f r2 z = 0 := hA.1 z (mem_ball_zero_iff.2 hz.2)
        show cau id f r1 z = -cau phi (fun w => f w * deriv phi w) r2 (phi z)
        linear_combination e1 + e2 - e4 + 2 * e5)
    apply hh.2
    ext x
    have hx : ‖(x:ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hxa : (x:ℂ) ∈ ann r1 r2 := ⟨hx.symm ▸ h1, hx.symm ▸ h2⟩
    have e1 := (split f hf x hxa).1
    rw [hA.1 x (mem_ball_zero_iff.2 hxa.2), hB x hxa.1, sub_zero] at e1
    rw [ContinuousMap.zero_apply, ← hf0 x, ← hff0 x.2]
    exact e1
  -- solve
  set idc : C(sphere (0:ℂ) 1, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩ with hidc
  have hsolve : ∃ h : C(sphere (0:ℂ) 1, ℂ), h - K h = idc := by
    rcases hKc.hasEigenvalue_or_mem_resolventSet one_ne_zero with h | h
    · exact absurd h hinj
    rw [spectrum.mem_resolventSet_iff] at h
    obtain ⟨v, hv⟩ := h
    refine ⟨(↑v⁻¹ : C(sphere (0:ℂ) 1, ℂ) →L[ℂ] C(sphere (0:ℂ) 1, ℂ)) idc, ?_⟩
    have h3 := congrArg (fun T : C(sphere (0:ℂ) 1, ℂ) →L[ℂ] C(sphere (0:ℂ) 1, ℂ) => T idc)
      v.mul_inv
    simpa [hv, Algebra.algebraMap_eq_smul_one] using h3
  obtain ⟨h, hh⟩ := hsolve
  obtain ⟨f0, hf0c, hf0⟩ := ext0 h
  obtain ⟨f, hf, -, hfeq⟩ := A.extend (g := fun z => z) hf0c differentiableOn_id
    (fun z hz => by
      have h3 := congrArg (fun k : C(sphere (0:ℂ) 1, ℂ) => k ⟨z, hz⟩) hh
      simp only [ContinuousMap.sub_apply] at h3
      rw [hKint h f0 hf0 hf0c ⟨z, hz⟩, ← hf0 ⟨z, hz⟩] at h3
      have h4 : idc ⟨z, hz⟩ = z := rfl
      rw [h4] at h3
      exact sub_eq_iff_eq_add.1 h3)
  obtain ⟨m1, m2, m3, m4⟩ := hcm f hf
  have hA := A.uniq_disk hor h0 ha1 h1 h2 hb2 (P := fun z => cau id f r2 z - z)
    (Q := cau phi (fun w => f w * deriv phi w) r1)
    ((hball f m2).sub differentiableOn_id)
    (fun u hu => A.differentiableAt_cau_phi h0.le ha1 (h1.trans A.hb) m3 hu)
    (A.tendsto_cau_phi h0.le ha1 (h1.trans A.hb) m3)
    (fun z hz => by
      obtain ⟨e1, -, e3⟩ := split f hf z hz
      have e4 := hfeq z ⟨ha1.trans hz.1, hz.2.trans hb2⟩
      show cau id f r2 z - z = cau phi (fun w => f w * deriv phi w) r1 (phi z)
      linear_combination -e1 - e3 + e4)
  refine ⟨fun z => z - cau id f r1 z, cau phi (fun w => f w * deriv phi w) r2, fun z hz =>
    differentiableAt_id.sub (A.differentiableAt_cau_id h0.le m1 hz.ne'), fun u hu =>
    A.differentiableAt_cau_phi hr20 (A.ha.trans h2) hb2 m4 hu, ?_, fun z hz => ?_⟩
  · -- the behaviour at infinity
    obtain ⟨C, hC⟩ := (isCompact_sphere (0:ℂ) r1).exists_bound_of_continuousOn m1
    refine IsBigO.of_bound (2 * (‖(2 * π * I : ℂ)⁻¹‖ * (2 * π * r1 * |C|))) ?_
    filter_upwards [(hasBasis_cobounded_norm (E := ℂ)).mem_of_mem (i := 2 * r1) trivial]
      with z hz
    have hz' : 2 * r1 ≤ ‖z‖ := hz
    have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by linarith) hz'
    have hI : ‖∮ w in C(0, r1), f w / (id w - z)‖ ≤ 2 * π * r1 * (|C| / (‖z‖ / 2)) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const h0.le fun w hw => ?_
      have hw' : ‖w‖ = r1 := mem_sphere_zero_iff_norm.1 hw
      have h3 : ‖z‖ / 2 ≤ ‖w - z‖ := by
        have h4 := norm_sub_norm_le z w
        rw [norm_sub_rev] at h4
        linarith
      rw [id_eq, norm_div]
      exact div_le_div₀ (abs_nonneg _) ((hC w hw).trans (le_abs_self _)) (half_pos hz0) h3
    rw [show z - cau id f r1 z - z = -cau id f r1 z by ring, norm_neg, norm_inv, cau, norm_mul]
    refine (mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans (le_of_eq ?_)
    simp only [norm_inv]
    ring
  · obtain ⟨e1, e2, -⟩ := split f hf z hz
    have e4 := hfeq z ⟨ha1.trans hz.1, hz.2.trans hb2⟩
    have e5 : cau id f r2 z - z = 0 := hA.1 z (mem_ball_zero_iff.2 hz.2)
    show z - cau id f r1 z = cau phi (fun w => f w * deriv phi w) r2 (phi z)
    linear_combination -e1 - e2 + e4 - 2 * e5

end Annular

end IGBlueprint.PrintedIV.Sew
