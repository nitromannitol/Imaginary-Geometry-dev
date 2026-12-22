import IGBlueprint.Lib.N8_4FinPush
import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N8_4FinBot

/-!
# Node 8.4: charts of small pieces

`cc_small`: the zipping charts of a fixed piece, dilated by factors that tend to `0`, converge to the
identity. `ax_near`, `small_lim`: the same for the boundary homeomorphisms.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Stop sign_ne realPt_mem)
open IGBlueprint.Lib.N6_4Fin (Cut)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {s : Side} {W : ℝ → ℝ} {t : ℝ} {D : Set ℂ} {Z : SphereMap} {x : ℝ} {c : Curve}

theorem half_pt {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im := by
  constructor
  · intro h
    by_contra hz
    rw [not_le] at hz
    have h1 : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨p, ⟨u, hu, rfl⟩, ⟨v, hv, h2⟩⟩ := mem_closure_iff.1 h _ h1 ⟨z, hz, rfl⟩
    have h3 : v = u := OnePoint.coe_injective h2
    subst h3
    exact absurd (show 0 < v.im from hv) (not_lt.2 (le_of_lt hu))
  · intro h
    have h1 : z ∈ closure H := by
      rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
      exact h
    exact (OnePoint.continuous_coe.continuousWithinAt.mem_closure_image h1)

/-- **The zipping chart moves the points of the plane by a bounded amount.** -/
theorem zip_near (h : Cut W t D Z) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.im →
    ∃ z', Z (pt z) = pt z' ∧ ‖z' - z‖ ≤ C := by
  obtain ⟨C, hC⟩ := QuantumZipper.R18.exists_norm_fwdMapInv_sub_le h.cont h.zero h.pos.le
  refine ⟨|C| + 2, by positivity, fun z hz => ?_⟩
  have h1 : IsClosed (pt '' Metric.closedBall z (|C| + 2)) :=
    ((isCompact_closedBall z _).image OnePoint.continuous_coe).isClosed
  have hmem := half_pt.2 hz
  have hne : (𝓝[half] (pt z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
  have h2 : Tendsto Z (𝓝[half] (pt z)) (𝓝 (Z (pt z))) :=
    (h.chart _ hmem).mono_left (nhdsWithin_mono _ subset_closure)
  have h3 : ∀ᶠ p in 𝓝[half] (pt z), Z p ∈ pt '' Metric.closedBall z (|C| + 2) := by
    have h4 : pt '' Metric.ball z 1 ∈ 𝓝 (pt z) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds z one_pos)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with p h5 h6
    obtain ⟨u, hu, rfl⟩ := h5
    obtain ⟨v, hv, h7⟩ := h6
    have h8 : v = u := OnePoint.coe_injective h7
    subst h8
    refine ⟨_, ?_, (h.inv v hv).symm⟩
    rw [mem_closedBall_iff_norm]
    have h9 := hC v hv
    have h10 : ‖v - z‖ < 1 := mem_ball_iff_norm.1 hu
    calc _ = ‖(QuantumZipper.fwdMapInv W t v - v) + (v - z)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ |C| + 2 := by linarith [le_abs_self C]
  obtain ⟨z', h4, h5⟩ := h1.mem_of_tendsto h2 h3
  exact ⟨z', h5.symm, mem_closedBall_iff_norm.1 h4⟩

/-- **The charts of the dilated pieces converge to the identity.** -/
theorem cc_small (h : Cut W t D Z) (hi : Z pole = pole) {d : ℕ → ℝ} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto d atTop (𝓝 0)) : CC (fun j => dilation (d j) ∘ Z ∘ dilation (d j)⁻¹) id := by
  obtain ⟨C, hC0, hC⟩ := zip_near h
  have key : ∀ j, ∀ z : ℂ, 0 ≤ z.im → ∃ z', (dilation (d j) ∘ Z ∘ dilation (d j)⁻¹) (pt z) = pt z' ∧
      ‖z' - z‖ ≤ d j * C := fun j z hz => by
    have e : ∀ (r : ℝ) (z : ℂ), dilation r (pt z) = pt ((r : ℂ) * z) := fun r z => by
      rw [N17_2Chart.dilation_eq]
      show pt _ = pt _
      push_cast
      rw [add_zero]
    have hdj := hd0 j
    obtain ⟨z', h1, h2⟩ := hC (((d j)⁻¹ : ℝ) * z) (by
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg (inv_pos.2 hdj).le hz)
    refine ⟨(d j : ℂ) * z', ?_, ?_⟩
    · simp only [Function.comp_apply]
      rw [e, h1, e]
    · have h3 : (d j : ℂ) * z' - z = (d j : ℂ) * (z' - ((d j)⁻¹ : ℝ) * z) := by
        have : (d j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdj.ne'
        push_cast
        field_simp
      rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdj.le]
      exact mul_le_mul_of_nonneg_left h2 hdj.le
  have hpole : ∀ j, (dilation (d j) ∘ Z ∘ dilation (d j)⁻¹) pole = pole := fun j => by
    have e : ∀ r : ℝ, dilation r pole = pole := fun r => by rw [N17_2Chart.dilation_eq]; rfl
    simp only [Function.comp_apply]
    rw [e, hi, e]
  have hdC : Tendsto (fun j => d j * C) atTop (𝓝 0) := by simpa using hd.mul_const C
  intro q hq
  show Tendsto _ _ (𝓝 q)
  rw [Metric.tendsto_nhds]
  intro ε hε
  induction q using OnePoint.rec with
  | infty =>
    obtain ⟨R, hR⟩ := far_near hε
    have h1 : ∀ᶠ p in 𝓝[closure half] pole, p = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ R + 1 ≤ ‖z‖ ∧ p = pt z := by
      have h2 : (pt '' Metric.closedBall 0 (|R| + 1))ᶜ ∈ 𝓝 pole :=
        (((isCompact_closedBall (0 : ℂ) _).image OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds
          (by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with p h3 h4
      induction p using OnePoint.rec with
      | infty => exact .inl rfl
      | coe z =>
        refine .inr ⟨z, half_pt.1 h4, ?_, rfl⟩
        by_contra h5
        refine h3 ⟨z, mem_closedBall_zero_iff.2 ?_, rfl⟩
        linarith [le_abs_self R]
    have h3 : ∀ᶠ j in atTop, d j * C < 1 := hdC.eventually (gt_mem_nhds one_pos)
    filter_upwards [h3.prod_mk h1] with ⟨j, p⟩ ⟨h4, h5⟩
    rcases h5 with rfl | ⟨z, h6, h7, rfl⟩
    · show dist ((dilation (d j) ∘ Z ∘ dilation (d j)⁻¹) pole) pole < ε
      rw [hpole, dist_self]
      exact hε
    · obtain ⟨z', h8, h9⟩ := key j z h6
      show dist ((dilation (d j) ∘ Z ∘ dilation (d j)⁻¹) (pt z)) pole < ε
      rw [h8]
      refine hR _ ?_
      have h10 := norm_sub_norm_le z z'
      rw [norm_sub_rev] at h10
      have h4' : d j * C < 1 := h4
      linarith
  | coe z₀ =>
    have h1 : ∀ᶠ z in 𝓝 z₀, dist (pt z) (pt z₀) < ε :=
      (OnePoint.continuous_coe.tendsto z₀).eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h3 : ∀ᶠ j in atTop, d j * C < δ / 2 := hdC.eventually (gt_mem_nhds (by linarith))
    have h4 : ∀ᶠ p in 𝓝[closure half] (pt z₀), ∃ z : ℂ, 0 ≤ z.im ∧ ‖z - z₀‖ < δ / 2 ∧ p = pt z := by
      have h5 : pt '' Metric.ball z₀ (δ / 2) ∈ 𝓝 (pt z₀) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds z₀ (by linarith))
      filter_upwards [mem_nhdsWithin_of_mem_nhds h5, self_mem_nhdsWithin] with p h6 h7
      obtain ⟨z, h8, rfl⟩ := h6
      exact ⟨z, half_pt.1 h7, mem_ball_iff_norm.1 h8, rfl⟩
    filter_upwards [h3.prod_mk h4] with ⟨j, p⟩ ⟨h5, z, h6, h7, h8⟩
    have h8' : p = pt z := h8
    subst h8'
    obtain ⟨z', h9, h10⟩ := key j z h6
    show dist ((dilation (d j) ∘ Z ∘ dilation (d j)⁻¹) (pt z)) (pt z₀) < ε
    rw [h9]
    refine h2 ?_
    rw [dist_eq_norm]
    have h5' : d j * C < δ / 2 := h5
    calc _ = ‖(z' - z) + (z - z₀)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < δ := by linarith

/-- **The boundary homeomorphism moves the points by a bounded amount.** -/
theorem ax_near (h : Cut W t D Z) {A : ℝ ≃o ℝ} (hA : Ax s Z x c A) : ∃ C : ℝ, ∀ q, |A q - q| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := zip_near h
  have h1 : ∀ q, 0 ≤ s.sign * q ∨ s.sign * A q ≤ 0 → |A q - q| ≤ C := fun q hq => by
    obtain ⟨z', h2, h3⟩ := hC (q : ℂ) (by simp)
    have h4 : pt (A q : ℂ) = pt z' := (hA.real q hq).symm.trans h2
    have h5 : ((A q : ℝ) : ℂ) = z' := OnePoint.coe_injective h4
    rw [← h5, ← Complex.ofReal_sub, Complex.norm_real] at h3
    exact h3
  refine ⟨C + |x| + |A.symm 0|, fun q => ?_⟩
  by_cases hq : 0 ≤ s.sign * q ∨ s.sign * A q ≤ 0
  · have := h1 q hq
    linarith [abs_nonneg x, abs_nonneg (A.symm 0)]
  · rw [not_or, not_le, not_le] at hq
    have h2 : s.sign * A q ≤ s.sign * x := by
      rw [← hA.zero]
      exact (sign_mv s q 0).2 (by rw [mul_zero]; exact hq.1.le)
    have h3 : s.sign * A.symm 0 ≤ s.sign * q :=
      (sign_mv (T := A) s _ _).1 (by rw [OrderIso.apply_symm_apply, mul_zero]; exact hq.2.le)
    have h4 : |A q| ≤ |x| := by
      have h5 : ∀ r, |s.sign * r| = |r| := fun r => by
        rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]
      rw [← h5 (A q), ← h5 x, abs_of_pos hq.2, abs_of_pos hA.pos]
      exact h2
    have h5 : |q| ≤ |A.symm 0| := by
      have h6 : ∀ r, |s.sign * r| = |r| := fun r => by
        rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]
      rw [← h6 q, ← h6 (A.symm 0), abs_of_neg hq.1, abs_of_nonpos (h3.trans hq.1.le)]
      linarith
    have := abs_sub (A q) q
    linarith

theorem small_lim (h : Cut W t D Z) {A : ℝ ≃o ℝ} (hA : Ax s Z x c A) {d : ℕ → ℝ≥0} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto (fun j => (d j : ℝ)) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun j => (dl A (d j) (hd0 j)).symm y) atTop (𝓝 y) := by
  obtain ⟨C, hC⟩ := ax_near h hA
  have h1 : Tendsto (fun j => (d j : ℝ) * C) atTop (𝓝 0) := by simpa using hd.mul_const C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) h1
  have hdj : (0 : ℝ) < d j := NNReal.coe_pos.2 (hd0 j)
  set q := (dl A (d j) (hd0 j)).symm y with hq
  have h2 : (d j : ℝ) * A ((d j : ℝ)⁻¹ * q) = y := by
    rw [← dl_apply A (d j) (hd0 j), hq, OrderIso.apply_symm_apply]
  have h3 := hC ((d j : ℝ)⁻¹ * q)
  rw [Real.dist_eq, abs_sub_comm]
  have h4 : y - q = d j * (A ((d j : ℝ)⁻¹ * q) - (d j : ℝ)⁻¹ * q) := by
    rw [mul_sub, h2, mul_inv_cancel_left₀ hdj.ne']
  rw [h4, abs_mul, abs_of_pos hdj]
  exact mul_le_mul_of_nonneg_left h3 hdj.le

end IGBlueprint.Lib.N8_4Fin
