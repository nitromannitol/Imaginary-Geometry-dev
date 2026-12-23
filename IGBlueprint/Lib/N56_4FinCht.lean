import IGBlueprint.Lib.N56_4FinDefs
import IGBlueprint.Lib.N56_4FinAcc
import IGBlueprint.Lib.N56_1FinTrn

/-!
# Node 56.4: the chart in the angle

`Crt.bank`: the chart of the previous file, read in the angle `ζ = exp (i w)`, is a chart of the bank in the sense of node 56.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib

/-- The angle, for complex values. -/
def An (w : ℂ) : ℂ := Complex.exp (Complex.I * w)

theorem an_real (x : ℝ) : An x = cis x := N45_1Fin.cis_eq x

theorem an_norm (w : ℂ) : ‖An w‖ = Real.exp (-w.im) := by unfold An; rw [Complex.norm_exp]; simp

theorem an_D {w : ℂ} : An w ∈ D ↔ 0 < w.im := by
  show An w ∈ ball (0:ℂ) 1 ↔ _
  rw [mem_ball_zero_iff, an_norm, Real.exp_lt_one_iff, neg_lt_zero]

theorem an_cl {w : ℂ} (h : 0 ≤ w.im) : An w ∈ closure D := N45_1Fin.exp_cl h

theorem an_cont : Continuous An := by unfold An; fun_prop

theorem an_diff : Differentiable ℂ An := by unfold An; fun_prop

theorem an_inj {v w : ℂ} (h : An v = An w) (hd : dist v w < 1) : v = w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : v = w + n * (2 * π) := by
    have : Complex.I * v = Complex.I * (w + n * (2 * π)) := by rw [hn]; ring
    exact mul_left_cancel₀ Complex.I_ne_zero this
  rw [h1, dist_eq_norm, add_sub_cancel_left] at hd
  have h2 : ‖(n:ℂ) * (2 * π)‖ = |(n:ℝ)| * (2 * π) := by
    rw [norm_mul, Complex.norm_intCast, show (2 * (π:ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h2] at hd
  have h3 : n = 0 := by
    by_contra h0
    have h4 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h0
    nlinarith [Real.pi_gt_three]
  rw [h1, h3]; simp

theorem closure_H {w : ℂ} : w ∈ closure H ↔ 0 ≤ w.im := by
  show w ∈ closure {z : ℂ | 0 < z.im} ↔ _
  rw [Complex.closure_setOfPred_lt_im]; exact Iff.rfl

/-- Points of the disk near a circle point have an angle near the real angle. -/
theorem an_back (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ ζ ∈ D ∩ ball (cis x) η, ∃ w ∈ ball (x:ℂ) δ ∩ H, An w = ζ := by
  set g : ℂ → ℂ := fun ζ => x - Complex.I * Complex.log (ζ * cis (-x)) with hg
  have h1 : cis x * cis (-x) = 1 := by rw [← N38_6Fin.cis_mul, add_neg_cancel, N56_1Fin.cis_zero']
  have hc : ContinuousAt g (cis x) := by
    refine continuousAt_const.sub (continuousAt_const.mul (ContinuousAt.clog (by fun_prop) ?_))
    rw [h1]; exact Complex.one_mem_slitPlane
  have h2 : g (cis x) = x := by simp only [hg]; rw [h1, Complex.log_one, mul_zero, sub_zero]
  have h3 : ∀ᶠ ζ in 𝓝 (cis x), g ζ ∈ ball (x:ℂ) δ ∧ ζ ≠ 0 :=
    (hc.eventually_mem (by rw [h2]; exact ball_mem_nhds _ hδ)).and (isOpen_ne.mem_nhds (N56_1Fin.cis_ne x))
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨η, hη, fun ζ hζ => ?_⟩
  obtain ⟨h5, h6⟩ := h4 hζ.2
  have h7 : An (g ζ) = ζ := by
    have e : Complex.I * g ζ = Complex.I * x + Complex.log (ζ * cis (-x)) := by
      simp only [hg]; linear_combination (-Complex.log (ζ * cis (-x))) * Complex.I_mul_I
    unfold An
    rw [e, Complex.exp_add, N45_1Fin.cis_eq, Complex.exp_log (mul_ne_zero h6 (N56_1Fin.cis_ne _)), mul_left_comm, h1, mul_one]
  exact ⟨g ζ, ⟨h5, an_D.1 (by rw [h7]; exact hζ.1)⟩, h7⟩

variable {u z : ℂ} {S : Set ℂ} {g : ℝ → ℂ} {P U : Region} {F : ℂ ≃ₜ ℂ} {ε δ : ℝ} {f : SphereMap}

/-- **The chart of the bank.** -/
theorem Crt.bank (C : Crt f u z (range g) S F ε δ) (B : Nbh u (range g) S P F ε) (hf : Extended f disc U)
    (hd : DifferentiableOn ℂ (fun ζ => value (f (pt ζ))) D) {θ : ℝ} (hθ : cis θ = z) :
    ∃ I : Set ℝ, IsOpen I ∧ θ ∈ I ∧ (∀ x ∈ I, cis x ∈ circle ∩ ball z δ) ∧ ∀ I' ⊆ I, Ch g S I' fun w => lgm u (f (pt (An w))) := by
  have hcir : ∀ x : ℝ, cis x ∈ circle := fun x => mem_sphere_zero_iff_norm.2 (norm_cis x)
  have h1 : ∀ᶠ w in 𝓝 (θ:ℂ), An w ∈ ball z δ :=
    an_cont.continuousAt.eventually_mem (by rw [an_real, hθ]; exact ball_mem_nhds _ C.pos)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hsub : ∀ x ∈ Ioo (θ - η) (θ + η), (x:ℂ) ∈ ball (θ:ℂ) η := fun x hx => by
    rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt]; constructor <;> simp <;> linarith [hx.1, hx.2]
  refine ⟨Ioo (θ - η) (θ + η), isOpen_Ioo, ⟨by linarith, by linarith⟩, fun x hx => ⟨hcir x, by rw [← an_real]; exact h2 (hsub x hx)⟩, ?_⟩
  intro I' hI' x hx
  obtain ⟨δ₁, h3, h4⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := (θ:ℂ)) (ε := η)) x (hsub x (hI' hx))
  set δ₂ := min δ₁ (1/2) with hδ₂
  have h5 : 0 < δ₂ := lt_min h3 (by norm_num)
  have hb : ∀ w ∈ ball (x:ℂ) δ₂, An w ∈ ball z δ := fun w hw => h2 (h4 (ball_subset_ball (min_le_left _ _) hw))
  have hm : ∀ w ∈ ball (x:ℂ) δ₂ ∩ closure H, An w ∈ closure D ∩ ball z δ := fun w hw => ⟨an_cl (closure_H.1 hw.2), hb w hw.1⟩
  have hmD : ∀ w ∈ ball (x:ℂ) δ₂ ∩ H, An w ∈ D ∩ ball z δ := fun w hw => ⟨an_D.2 hw.2, hb w hw.1⟩
  have hreal : ∀ w ∈ ball (x:ℂ) δ₂ ∩ closure H, w ∉ H → An w ∈ circle ∩ ball z δ := fun w hw hn => by
    have h6 : w.im = 0 := le_antisymm (not_lt.1 hn) (closure_H.1 hw.2)
    exact ⟨mem_sphere_zero_iff_norm.2 (by rw [an_norm, h6]; simp), hb w hw.1⟩
  have hdis : ∀ v, v ∈ S → v ∉ range g := fun v h h' => by
    have h6 : 0 < (F v).im := (B.side v).1 h
    rw [(B.real v).1 h'] at h6; exact lt_irrefl _ h6
  have hfv : ∀ {v w : ℂ}, v ∈ ball (x:ℂ) δ₂ ∩ closure H → w ∈ ball (x:ℂ) δ₂ ∩ closure H → lgm u (f (pt (An v))) = lgm u (f (pt (An w))) →
      f (pt (An v)) = f (pt (An w)) := fun {v w} hv hw h => by
    rw [(C.val _ (hm v hv)).1, (C.val _ (hm w hw)).1, h]
  have hdist : ∀ {v w : ℂ}, v ∈ ball (x:ℂ) δ₂ → w ∈ ball (x:ℂ) δ₂ → dist v w < 1 := fun {v w} hv hw => by
    have h6 := dist_triangle_right v w (x:ℂ)
    have h7 : δ₂ ≤ 1/2 := min_le_right _ _
    rw [mem_ball] at hv hw; linarith
  refine ⟨δ₂, h5, ?_, C.cont.comp an_cont.continuousOn hm, fun v hv w hw h => ?_, fun y hy => ?_, ?_, ?_⟩
  · intro w hw
    have h6 := hmD w hw
    have h7 := C.val _ (hm w ⟨hw.1, subset_closure hw.2⟩)
    have h8 : DifferentiableAt ℂ (fun w => value (f (pt (An w)))) w :=
      DifferentiableAt.comp (g := fun ζ => value (f (pt ζ))) w (hd.differentiableAt (isOpen_ball.mem_nhds h6.1)) an_diff.differentiableAt
    refine (DifferentiableAt.const_add _ ((h8.mul_const _).clog ?_)).differentiableWithinAt
    rw [h7.1]
    have h9 := (B.near _ h7.2).1
    set v := lgm u (f (pt (An w)))
    show Complex.exp v * Complex.exp (-u) ∈ Complex.slitPlane
    rw [← Complex.exp_add, ← sub_eq_add_neg]
    have h10 : |(v - u).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact h9)
    rw [abs_lt] at h10
    have hπ := Real.pi_gt_three
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [Complex.arg_exp, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]
    linarith
  · have h6 := hfv hv hw h
    by_cases h7 : v ∈ H <;> by_cases h8 : w ∈ H
    · exact an_inj (OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨_, (hmD v ⟨hv.1, h7⟩).1, rfl⟩ ⟨_, (hmD w ⟨hw.1, h8⟩).1, rfl⟩ h6)) (hdist hv.1 hw.1)
    · exact absurd (C.out _ (hreal w hw h8)) (hdis _ ((show lgm u (f (pt (An v))) = lgm u (f (pt (An w))) from h) ▸ C.inn _ (hmD v ⟨hv.1, h7⟩)))
    · exact absurd (C.out _ (hreal v hv h7)) (hdis _ ((show lgm u (f (pt (An v))) = lgm u (f (pt (An w))) from h).symm ▸ C.inn _ (hmD w ⟨hw.1, h8⟩)))
    · exact an_inj (C.uniq _ (hreal w hw h8) _ (hreal v hv h7).1 h6 (C.acl _ (hreal v hv h7))) (hdist hv.1 hw.1)
  · have h6 : (y:ℂ) ∈ ball (x:ℂ) δ₂ := by
      rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt]; constructor <;> simp <;> linarith [hy.1, hy.2]
    exact C.out _ (hreal y ⟨h6, closure_H.2 (by simp)⟩ fun h => lt_irrefl _ (show (0:ℝ) < 0 from by simpa using (show 0 < (y:ℂ).im from h)))
  · rintro _ ⟨w, hw, rfl⟩; exact C.inn _ (hmD w hw)
  · obtain ⟨η₁, h6, h7⟩ := an_back x h5
    obtain ⟨ε', h8, h9⟩ := C.cov (cis x) ⟨hcir x, by rw [← an_real]; exact hb x (mem_ball_self h5)⟩ η₁ h6
    refine ⟨ε', h8, fun v hv => ?_⟩
    beta_reduce at hv
    rw [an_real] at hv
    obtain ⟨ζ, hζ, e⟩ := h9 hv
    obtain ⟨w, hw, rfl⟩ := h7 ζ hζ
    exact ⟨w, hw, e⟩

end IGBlueprint.Lib.N56_4Fin
