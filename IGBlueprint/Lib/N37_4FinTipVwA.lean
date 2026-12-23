import IGBlueprint.Lib.N37_4FinViA
import IGBlueprint.Lib.N37_4FinViw

/-!
# Node 37.4: slit views from maps of the half-plane

`jm δ`: a conformal map of the half-plane into its part in the disc of radius `δ`; it takes the interval `(-1, ∞)` to `(-δ, δ)` and fixes `0`.
`view_of_map`: an injective holomorphic map of the half-plane into `B`, which is continuous up to an interval and has no value of `B` there,
is a slit view.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib

/-! ### The map into a half disc -/

/-- The square root of `1 + z`. -/
def rt (z : ℂ) : ℂ := cexp (Complex.log (1 + z) / 2)

/-- The map into a half disc. -/
def jm (δ : ℝ) (z : ℂ) : ℂ := δ * ((rt z - 1) / (rt z + 1))

def jr (δ x : ℝ) : ℝ := δ * ((Real.exp (Real.log (1 + x) / 2) - 1) / (Real.exp (Real.log (1 + x) / 2) + 1))

theorem rt_sq {z : ℂ} (hz : 1 + z ≠ 0) : rt z * rt z = 1 + z := by
  unfold rt; rw [← Complex.exp_add, add_halves, Complex.exp_log hz]

theorem rt_re {z : ℂ} (hz : z ∈ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioi (-1)) : 0 < (rt z).re := by
  have h1 := one_add_slit hz
  have h2 : |(Complex.log (1 + z)).im| < π := by
    rw [Complex.log_im, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 h1).1⟩
  unfold rt
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h3 := abs_lt.1 h2
  have h4 : (Complex.log (1 + z) / 2).im = (Complex.log (1 + z)).im / 2 := by simp
  rw [h4]; constructor <;> linarith [h3.1, h3.2]

theorem rt_im {z : ℂ} (hz : z ∈ H) : 0 < (rt z).im := by
  have h1 : 0 < (1 + z).im := by simpa using (show (0 : ℝ) < z.im from hz)
  have h2 : 0 < (Complex.log (1 + z)).im ∧ (Complex.log (1 + z)).im < π := by
    rw [Complex.log_im]
    refine ⟨(Complex.arg_nonneg_iff.2 h1.le).lt_of_ne' fun h => ?_, (Complex.arg_le_pi _).lt_of_ne fun h => ?_⟩
    · exact h1.ne' (Complex.arg_eq_zero_iff.1 h).2
    · exact h1.ne' (Complex.arg_eq_pi_iff.1 h).2
  unfold rt
  rw [Complex.exp_im]
  have h4 : (Complex.log (1 + z) / 2).im = (Complex.log (1 + z)).im / 2 := by simp
  rw [h4]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo ⟨by linarith [h2.1], by linarith [h2.2, Real.pi_pos]⟩)

theorem rt_add_ne {z : ℂ} (hz : z ∈ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioi (-1)) : rt z + 1 ≠ 0 := fun h => by
  have h1 := rt_re hz
  have h2 : (rt z + 1).re = 0 := by rw [h]; rfl
  simp only [add_re, one_re] at h2; linarith

theorem rt_cont : ContinuousOn rt (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioi (-1)) :=
  ((ContinuousOn.clog (by fun_prop) fun _ hz => one_add_slit hz).div_const 2).cexp

theorem rt_diff : DifferentiableOn ℂ rt H :=
  ((DifferentiableOn.clog (by fun_prop) fun _ hz => one_add_slit (Or.inl hz)).div_const 2).cexp

theorem jm_cont (δ : ℝ) : ContinuousOn (jm δ) (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioi (-1)) :=
  continuousOn_const.mul ((rt_cont.sub continuousOn_const).div (rt_cont.add continuousOn_const) fun _ hz => rt_add_ne hz)

theorem jm_diff (δ : ℝ) : DifferentiableOn ℂ (jm δ) H :=
  (differentiableOn_const _).mul ((rt_diff.sub (differentiableOn_const _)).div (rt_diff.add (differentiableOn_const _)) fun _ hz => rt_add_ne (Or.inl hz))

theorem jm_inj {δ : ℝ} (hδ : 0 < δ) : InjOn (jm δ) H := by
  intro z hz w hw h
  have h1 := rt_add_ne (Or.inl hz)
  have h2 := rt_add_ne (Or.inl hw)
  have h3 : (rt z - 1) / (rt z + 1) = (rt w - 1) / (rt w + 1) := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hδ.ne') h
  rw [div_eq_div_iff h1 h2] at h3
  have h4 : rt z = rt w := by linear_combination h3 / 2
  have h5 : ∀ {z : ℂ}, z ∈ H → 1 + z ≠ 0 := fun hz => Complex.slitPlane_ne_zero (one_add_slit (Or.inl hz))
  have h6 : 1 + z = 1 + w := by rw [← rt_sq (h5 hz), ← rt_sq (h5 hw), h4]
  exact add_left_cancel h6

theorem jm_norm {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioi (-1)) : ‖jm δ z‖ < δ := by
  have h1 := rt_re hz
  have h2 : ‖rt z - 1‖ < ‖rt z + 1‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, sub_zero, add_zero]
    nlinarith
  unfold jm
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have h3 : ‖rt z - 1‖ / ‖rt z + 1‖ < 1 := (div_lt_one ((norm_nonneg _).trans_lt h2)).2 h2
  nlinarith

theorem jm_im {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ H) : jm δ z ∈ H := by
  have h1 := rt_im hz
  have h2 := rt_add_ne (Or.inl hz)
  show 0 < (jm δ z).im
  unfold jm
  rw [Complex.im_ofReal_mul, Complex.div_im]
  have h3 : 0 < Complex.normSq (rt z + 1) := Complex.normSq_pos.2 h2
  refine mul_pos hδ ?_
  rw [← sub_div]
  refine div_pos ?_ h3
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, sub_zero, add_zero]
  nlinarith

theorem jm_real (δ : ℝ) {x : ℝ} (hx : -1 < x) : jm δ (x : ℂ) = (jr δ x : ℂ) := by
  have h : rt (x : ℂ) = (Real.exp (Real.log (1 + x) / 2) : ℂ) := by
    unfold rt
    have h1 : (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_log (by linarith)]
    push_cast; ring_nf
  unfold jm jr; rw [h]; push_cast; ring

theorem jr_zero (δ : ℝ) : jr δ 0 = 0 := by simp [jr]

theorem jr_mono {δ : ℝ} (hδ : 0 < δ) : StrictMonoOn (jr δ) (Ioi (-1)) := by
  intro x hx y _ h
  have h1 : Real.exp (Real.log (1 + x) / 2) < Real.exp (Real.log (1 + y) / 2) :=
    Real.exp_lt_exp.2 (by linarith [Real.log_lt_log (by linarith [show (-1 : ℝ) < x from hx]) (show 1 + x < 1 + y by linarith)])
  have h2 := Real.exp_pos (Real.log (1 + x) / 2)
  have h3 := Real.exp_pos (Real.log (1 + y) / 2)
  refine mul_lt_mul_of_pos_left ?_ hδ
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem jr_abs {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : -1 < x) : |jr δ x| < δ := by
  have h1 := jm_norm hδ (Or.inr ⟨x, hx, rfl⟩ : (x : ℂ) ∈ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioi (-1))
  rwa [jm_real δ hx, Complex.norm_real, Real.norm_eq_abs] at h1

theorem jr_cont (δ : ℝ) : ContinuousOn (jr δ) (Ioi (-1)) := by
  have h1 : ContinuousOn (fun x : ℝ => (jm δ (x : ℂ)).re) (Ioi (-1)) :=
    Complex.continuous_re.comp_continuousOn ((jm_cont δ).comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩)
  exact h1.congr fun x hx => by simp only; rw [jm_real δ hx, Complex.ofReal_re]

/-! ### A view from a map -/

/-- **A slit view from a map of the half-plane.** -/
theorem view_of_map {B : Window} {φ : ℂ → ℂ} {I : Set ℝ} (op : IsOpen I) (oc : OrdConnected I) (z0 : 0 ∈ I) (diff : DifferentiableOn ℂ φ H)
    (inj : InjOn φ H) (maps : MapsTo φ H (points B)) (cont : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' I)) (hb : ∀ x ∈ I, φ x ∉ points B) :
    ∃ v : SlitView, v.valid B ∧ v.I = I ∧ ∀ z : ℂ, v.f (pt z) = pt (φ z) := by
  have hWo : IsOpen (φ '' H) := QuantumZipper.CA.isOpen_image_of_injOn open_H diff inj open_H subset_rfl
  have hsub : φ '' H ⊆ points B := maps.image_subset
  set f : SphereMap := fun q => q.elim pole fun z => pt (φ z) with hf
  have hfc : ContinuousOn f (half ∪ realPt '' I) := by
    have h1 : half ∪ realPt '' I = pt '' (H ∪ (fun x : ℝ => (x : ℂ)) '' I) := by
      rw [image_union, image_image]; rfl
    rw [h1]
    exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 (OnePoint.continuous_coe.comp_continuousOn cont)
  refine ⟨⟨⟨φ '' H, hWo⟩, I, f⟩, ⟨fun z hz => hsub hz, op, oc, z0, ⟨N1_2.isRegion_half, ?_, ?_, ?_, ?_⟩, hfc, ?_⟩, rfl, fun z => rfl⟩
  · exact N2_3.isRegion_pt_image ⟨hWo, ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩).image _ diff.continuousOn⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨φ z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
      exact congrArg pt (inj hz hw (OnePoint.coe_injective h))
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · exact hfc.mono subset_union_left
  · rintro z ⟨w, hw, he⟩ -
    obtain rfl := OnePoint.coe_injective he
    exact (diff w hw).differentiableAt (open_H.mem_nhds hw)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : IsOpen (onSphere B) := OnePoint.isOpenEmbedding_coe.isOpenMap _ B.isOpen
    rw [h1.frontier_eq]
    refine ⟨?_, ?_⟩
    · have h2 : ((x : ℝ) : ℂ) ∈ closure H := N29_7Fin.ofReal_clH x
      have h3 : ContinuousWithinAt f half (realPt x) := (hfc _ (Or.inr ⟨x, hx, rfl⟩)).mono subset_union_left
      refine closure_mono ?_ (h3.mem_closure_image (image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h2)))
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨φ z, hsub ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨w, hw, he⟩
      have h2 : w = φ x := OnePoint.coe_injective he
      exact hb x hx (h2 ▸ hw)

end IGBlueprint.Lib.N37_4Fin
