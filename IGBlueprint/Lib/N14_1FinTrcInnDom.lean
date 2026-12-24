import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.Lib.N11_3FinGeo

/-!
# Invariance of domain in the plane, and the inside of a box

* `cover_disc`: a continuous map of the closed disc which is the identity on the circle covers the disc (Brouwer).
* **`open_image`**: a continuous injective map of an open set of the plane has an open image (Schoenflies and Brouwer).
* **`box_open`**: the inside of a valid box is open in the sphere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcInn
open IGBlueprint IGBlueprint.Lib.N30_1Arc

/-- **A map of the disc which is the identity on the circle covers the disc.** -/
theorem cover_disc {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1)) (hid : ∀ z ∈ sphere (0 : ℂ) 1, g z = z)
    {p : ℂ} (hp : p ∈ ball (0 : ℂ) 1) : ∃ z ∈ closedBall (0 : ℂ) 1, g z = p := by
  by_contra hn
  push Not at hn
  let e := Complex.orthonormalBasisOneI.repr
  have he : ∀ x, ‖e.symm x‖ = ‖x‖ := e.symm.norm_map
  have hm : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, e.symm x ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall_zero_iff, he]; exact mem_closedBall_zero_iff.1 x.2
  let q : ℂ → ℂ := fun z => (-(‖g z - p‖ : ℂ)⁻¹) * (g z - p)
  have hq : ∀ z ∈ closedBall (0 : ℂ) 1, ‖q z‖ = 1 := fun z hz => by
    have h1 : ‖g z - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hn z hz))
    simp only [q, norm_mul, norm_neg, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ h1
  have hqc : ContinuousOn q (closedBall 0 1) := by
    refine ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.inv₀ ?_ fun z hz => ?_)) (hc.sub continuousOn_const)
    · exact Complex.continuous_ofReal.comp_continuousOn (hc.sub continuousOn_const).norm
    · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hn z hz)))
  have hfm : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, e (q (e.symm x)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x => by rw [mem_closedBall_zero_iff, e.norm_map, hq _ (hm x)]
  let f : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun x => ⟨e (q (e.symm x)), hfm x⟩,
      (e.continuous.comp (hqc.comp_continuous (e.symm.continuous.comp continuous_subtype_val) hm)).subtype_mk hfm⟩
  obtain ⟨x, hx⟩ := InteractingSLE.Foundations.Jordan.Brouwer.brouwer_disk f
  have h1 : q (e.symm x) = e.symm x := by
    have h2 : e (q (e.symm x)) = x := congrArg Subtype.val hx
    exact (e.symm_apply_apply _).symm.trans (congrArg e.symm h2)
  set z := e.symm (x : EuclideanSpace ℝ (Fin 2)) with hz
  have h2 : ‖z‖ = 1 := by rw [← h1]; exact hq z (hm x)
  have h3 : g z = z := hid z (mem_sphere_zero_iff_norm.2 h2)
  have h4 : ‖z - p‖ ≠ 0 := by rw [← h3]; exact norm_ne_zero_iff.2 (sub_ne_zero.2 (hn z (hm x)))
  have h5 : p = (1 + (‖z - p‖ : ℂ)) * z := by
    have h6 : -(‖z - p‖ : ℂ)⁻¹ * (z - p) = z := by rw [← h3] at h1 ⊢; simpa [q, h3] using h1
    have h7 : (‖z - p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h4
    have h8 : z - p = -(‖z - p‖ : ℂ) * z := by
      calc z - p = -(‖z - p‖ : ℂ) * (-(‖z - p‖ : ℂ)⁻¹ * (z - p)) := by field_simp
        _ = _ := by rw [h6]
    linear_combination -h8
  have h6 : ‖p‖ = 1 + ‖z - p‖ := by
    conv_lhs => rw [h5]
    rw [norm_mul, h2, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have h7 := mem_ball_zero_iff.1 hp
  linarith [norm_nonneg (z - p)]

/-- The image of the disc. -/
theorem open_disc {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1)) :
    IsOpen (f '' ball 0 1) := by
  obtain ⟨G, hG, -⟩ := exists_homeo_param (hc.mono sphere_subset_closedBall) (hi.mono sphere_subset_closedBall)
  set g : ℂ → ℂ := fun z => G.symm (f z) with hg
  have gc : ContinuousOn g (closedBall 0 1) := G.symm.continuous.comp_continuousOn hc
  have gi : InjOn g (closedBall 0 1) := fun z hz w hw h => hi hz hw (G.symm.injective h)
  have gid : ∀ z ∈ sphere (0 : ℂ) 1, g z = z := fun z hz => by
    show G.symm (f z) = z; rw [← hG z hz, G.symm_apply_apply]
  have h1 : ball (0 : ℂ) 1 ⊆ g '' ball 0 1 := fun p hp => by
    obtain ⟨z, hz, e⟩ := cover_disc gc gid hp
    refine ⟨z, ?_, e⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · rw [gid z (mem_sphere_zero_iff_norm.2 h)] at e
      rw [e] at h; exact absurd (mem_ball_zero_iff.1 hp) (by rw [h]; exact lt_irrefl _)
  have h2 : g '' ball 0 1 ⊆ ball 0 1 := by
    have hconn : IsPreconnected (g '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _ (gc.mono ball_subset_closedBall)
    refine hconn.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) ?_ ⟨0, h1 (mem_ball_self one_pos), mem_ball_self one_pos⟩
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy ‖g z‖ 1 with h | h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · have h3 := gi (ball_subset_closedBall hz) (mem_closedBall_zero_iff.2 h.le) (gid _ (mem_sphere_zero_iff_norm.2 h)).symm
      rw [← h3] at h; exact absurd (mem_ball_zero_iff.1 hz) (by rw [h]; exact lt_irrefl _)
    · exact Or.inr fun h4 => absurd (mem_closedBall_zero_iff.1 h4) (not_le.2 h)
  have h3 : f '' ball 0 1 = G '' ball 0 1 := by
    conv_rhs => rw [← h2.antisymm h1, image_image]
    exact image_congr fun z _ => (G.apply_symm_apply (f z)).symm
  rw [h3]
  exact G.isOpenMap _ isOpen_ball

/-- **Invariance of domain in the plane.** -/
theorem open_image {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU z hz
  have hr2 : (0 : ℝ) < r / 2 := by positivity
  have hm : ∀ w ∈ closedBall (0 : ℂ) 1, z + (r / 2 : ℝ) * w ∈ U := fun w hw => hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr2]
    have := mem_closedBall_zero_iff.1 hw
    nlinarith)
  have h1 : IsOpen ((fun w => f (z + (r / 2 : ℝ) * w)) '' ball 0 1) := by
    refine open_disc (hc.comp (by fun_prop) hm) fun w hw w' hw' h => ?_
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr2.ne') (add_left_cancel (hi (hm w hw) (hm w' hw') h))
  refine mem_of_superset (h1.mem_nhds ⟨0, mem_ball_self one_pos, by simp⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, hm w (ball_subset_closedBall hw), rfl⟩

/-- The inside of the frame. -/
def ins : Set ℂ := {z | (-4 < z.re ∧ z.re < 5) ∧ -4 < z.im ∧ z.im < 4}

theorem ins_open : IsOpen ins := by
  exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))

theorem ins_sub : ins ⊆ EndBox.frame := fun _ hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩⟩

/-- **The inside of a valid box is open in the sphere.** -/
theorem box_open {G : EndBox} (hG : G.valid) : IsOpen (G.F '' ins) := by
  have hp : ∀ z ∈ EndBox.frame, G.F z ≠ pole := fun z hz h => by
    obtain ⟨w, -, e⟩ := hG.2.2 ⟨z, hz, rfl⟩
    exact OnePoint.coe_ne_infty w (e.trans h)
  have hv : ∀ z ∈ EndBox.frame, pt (value (G.F z)) = G.F z := fun z hz => N17_2Chart.pt_value (hp z hz)
  have hc : ContinuousOn (fun z => value (G.F z)) EndBox.frame := fun z hz => by
    have h1 : ContinuousAt value (G.F z) := by
      rw [← hv z hz]
      exact (OnePoint.continuousAt_coe).2 (by
        show ContinuousAt (fun w : ℂ => value (pt w)) _
        exact continuousAt_id)
    exact h1.comp_continuousWithinAt (hG.1 z hz)
  have h1 : IsOpen ((fun z => value (G.F z)) '' ins) := open_image ins_open (hc.mono ins_sub) fun z hz w hw h =>
    hG.2.1 (ins_sub hz) (ins_sub hw) (by rw [← hv z (ins_sub hz), ← hv w (ins_sub hw)]; exact congrArg pt h)
  have h2 : G.F '' ins = pt '' ((fun z => value (G.F z)) '' ins) := by
    rw [image_image]; exact image_congr fun z hz => (hv z (ins_sub hz)).symm
  rw [h2]
  exact OnePoint.isOpen_image_coe.2 h1

end IGBlueprint.Lib.N14_1FinTrcInn
