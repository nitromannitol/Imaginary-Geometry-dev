import IGBlueprint.Lib.PrintedP5S6aDefs
import IGBlueprint.Lib.N78_MemberStraight

/-!
# The hypotheses on a ray through an arc can be met

The straight ray `η s = 4 eˢ` is canonical. Its gap is `π` for all times, the point `π` is the fixed
point of the boundary flow, and no boundary point crosses it. The ray runs through `[1,3]`, and near
`2` both sides of this arc are exposed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
open IGBlueprint.Lib.N78Ray

/-- Along the boundary flow with zero driving, `cos (g/2)` decays like `e^(-u/2)`. -/
private theorem cos_flow {s t x y : ℝ} (hst : s < t) (h : ray.oldPoint s t x y) :
    Real.cos (y/2) = Real.exp (-((t - s)/2)) * Real.cos (x/2) := by
  obtain ⟨g, hx, hy, hg⟩ := h
  have hU : ∀ u, ray.U u = 0 := fun _ => rfl
  simp only [hU, add_zero] at hx hy hg
  set F : ℝ → ℝ := fun u => Real.exp (u/2) * Real.cos (g u / 2) with hF
  have hd : ∀ u ∈ Icc s t, HasDerivWithinAt F 0 (Icc s t) u := by
    intro u hu
    obtain ⟨hr, hder⟩ := hg u hu
    have hsin : Real.sin (g u / 2) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) ?_).ne'
      have := hr.2
      unfold fullTurn at this
      linarith
    have h1 : HasDerivWithinAt (fun v => Real.exp (v/2)) (Real.exp (u/2) * (1/2)) (Icc s t) u :=
      (((hasDerivAt_id u).div_const 2).exp).hasDerivWithinAt
    have h2 := (hder.div_const 2).cos
    refine (h1.mul h2).congr_deriv ?_
    rw [Real.cot_eq_cos_div_sin]
    field_simp
    ring
  have hc := constant_of_derivWithin_zero (f := F) (a := s) (b := t)
    (fun u hu => (hd u hu).differentiableWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).derivWithin
      (uniqueDiffOn_Icc hst u (Ico_subset_Icc_self hu))) t (right_mem_Icc.2 hst.le)
  simp only [hF, hx, hy] at hc
  have e : Real.exp (-((t - s)/2)) = Real.exp (s/2) / Real.exp (t/2) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [e, div_mul_eq_mul_div, eq_div_iff (Real.exp_pos _).ne', mul_comm]
  exact hc

private theorem flow_range {s t x y : ℝ} (hst : s < t) (h : ray.oldPoint s t x y) :
    x ∈ Ioo 0 (2*π) ∧ y ∈ Ioo 0 (2*π) := by
  obtain ⟨g, hx, hy, hg⟩ := h
  have h1 := (hg s (left_mem_Icc.2 hst.le)).1
  have h2 := (hg t (right_mem_Icc.2 hst.le)).1
  rw [hx] at h1
  rw [hy] at h2
  exact ⟨h1, h2⟩

private theorem cos_half_pos {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) : 0 < Real.cos (x/2) ↔ x < π := by
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
      (by linarith [hx.2, Real.pi_pos])))
  · intro h
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith⟩

private theorem cos_half_neg {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) : Real.cos (x/2) < 0 ↔ π < x := by
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_lt.2 (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hx.1, Real.pi_pos], by linarith⟩))
  · intro h
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hx.2, Real.pi_pos])

private theorem passive_ray (T : ℝ) : ray.passiveTo T := by
  have hcut : ∀ s, ray.cut s = π := fun s => by
    change 2*π - π = π
    ring
  refine ⟨fun s t hst _ x y h => ?_, fun s t hst _ => ?_⟩
  · have hc := cos_flow hst h
    obtain ⟨hx, hy⟩ := flow_range hst h
    have hp := Real.exp_pos (-((t - s)/2))
    rw [hcut, hcut]
    constructor
    · intro hlt
      rw [← cos_half_pos hy, hc]
      exact mul_pos hp ((cos_half_pos hx).2 hlt)
    · intro hlt
      rw [← cos_half_neg hy, hc]
      exact mul_neg_of_pos_of_neg hp ((cos_half_neg hx).2 hlt)
  · intro S _
    have hfix : ray.oldPoint s t π π := by
      refine ⟨fun _ => π, add_zero _, add_zero _, fun u _ => ?_⟩
      have hU : ray.U u = 0 := rfl
      simp only [hU, add_zero]
      refine ⟨⟨Real.pi_pos, ?_⟩, ?_⟩
      · unfold fullTurn; linarith [Real.pi_pos]
      · rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
        exact hasDerivWithinAt_const _ _ _
    rw [hcut, hcut]
    refine ⟨subset_closure ⟨π, hfix⟩, fun y h => ?_⟩
    have hc := cos_flow hst h
    obtain ⟨_, hy⟩ := flow_range hst h
    rw [Real.cos_pi_div_two, mul_zero] at hc
    rcases lt_trichotomy y π with h1 | h1 | h1
    · exact absurd hc ((cos_half_pos hy).2 h1).ne'
    · exact h1.symm
    · exact absurd hc ((cos_half_neg hy).2 h1).ne

/-- A member: the straight ray `η s = 4 eˢ` on the real axis, with exterior map `z ↦ eˢ (1+z)² / z`,
driver `0` and gap `π`; the arc is `[1,3]`, seen near `2`. -/
theorem p5_S6a_member :
    ArcRay ⟨fun _ => 0, fun _ => π, fun s => (4 * Real.exp s : ℂ)⟩ 0 0
      (fun τ => 1 + 2 * (τ : ℂ)) 2 (1 / 2) := by
  have he : (⟨fun _ => 0, fun _ => π, fun s => (4 * Real.exp s : ℂ)⟩ : PlaneRay) = ray := by
    unfold ray pos
    congr 1
    funext s; push_cast; rfl
  rw [he]
  have hex : ∀ r : ℝ, 0 < r → Real.exp (Real.log r) = r := fun r hr => Real.exp_log hr
  have hη : ∀ s, ray.η s + 0 = ((4 * Real.exp s : ℝ) : ℂ) := fun s => by
    rw [add_zero]; rfl
  have harc : (fun τ : ℝ => (1 : ℂ) + 2 * (τ : ℂ)) '' Icc 0 1 = Complex.ofReal '' Icc 1 3 := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨1 + 2 * τ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by push_cast; ring⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x - 1) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      push_cast; ring
  have himg : (fun s => ray.η s + 0) '' Icc (Real.log (1/4)) (Real.log (3/4))
      = Complex.ofReal '' Icc 1 3 := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨4 * Real.exp s, ⟨?_, ?_⟩, (hη s).symm⟩
      · have := Real.exp_le_exp.2 hs.1
        rw [hex _ (by norm_num)] at this; linarith
      · have := Real.exp_le_exp.2 hs.2
        rw [hex _ (by norm_num)] at this; linarith
    · rintro ⟨x, hx, rfl⟩
      have hx0 : 0 < x / 4 := by linarith [hx.1]
      refine ⟨Real.log (x/4), ⟨?_, ?_⟩, ?_⟩
      · exact Real.log_le_log (by norm_num) (by linarith [hx.1])
      · exact Real.log_le_log hx0 (by linarith [hx.2])
      · change ray.η (Real.log (x/4)) + 0 = (x : ℂ)
        rw [hη, hex _ hx0]; congr 1; ring
  have hball : ∀ x : ℝ, (x : ℂ) ∈ Metric.closedBall (2 : ℂ) (1/2) → x ∈ Icc (1 : ℝ) 3 := by
    intro x hx
    have h2 : (x : ℂ) - 2 = ((x - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [Metric.mem_closedBall, Complex.dist_eq, h2, Complex.norm_real, Real.norm_eq_abs,
      abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨⟨generated_ray 0, passive_ray 0⟩, ⟨Real.log (1/4), Real.log (3/4), ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · exact Real.log_lt_log (by norm_num) (by norm_num)
  · exact (Real.log_neg (by norm_num) (by norm_num)).le
  · intro a _ b _ h
    have h' : ((4 * Real.exp a : ℝ) : ℂ) = ((4 * Real.exp b : ℝ) : ℂ) := h
    rw [Complex.ofReal_inj] at h'
    exact Real.exp_injective (by linarith)
  · rw [hη, hex _ (by norm_num)]; push_cast; ring
  · rw [hη, hex _ (by norm_num)]; push_cast; ring
  · rw [himg, harc]
  · intro z hz htr
    rw [sub_zero, trace_ray] at htr
    obtain ⟨x, _, rfl⟩ := htr
    rw [harc]
    exact mem_image_of_mem _ (hball x hz)
  · intro z hz
    change pt (z - 0) ∈ unboundedComp (ray.trace 0)
    rw [sub_zero, trace_ray, comp_seg]
    rintro ⟨w, ⟨x, _, rfl⟩, h⟩
    have hz' : (x : ℂ) = z := pt_inj.1 h
    subst hz'
    exact hz.2 (harc ▸ mem_image_of_mem _ (hball x (Metric.ball_subset_closedBall hz.1)))

end IGBlueprint
