import IGBlueprint.Lib.N47_2FinDefs
import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.ExtYuBranch
import IGBlueprint.Lib.N20_0Sphere
import IGBlueprint.Lib.N1_2Chart

/-!
# Node 47.2: the round chart

`diskToHalf u` is a homeomorphism of the closed disc onto the closed half-plane, holomorphic inside; `roundIn u` is its inverse, the
chart of the disc with target `0` and opening angle `2 arg u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh hd dh_hd hd_dh dh_im diskToHalf_pt sub_star_ne sub_star_ne')

variable {u : ℂ}

theorem cdisc_eq : closure disc = pt '' closedBall (0 : ℂ) 1 := by
  rw [N20_0.closure_disc_eq_image, show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]

theorem mem_cdisc {z : ℂ} : pt z ∈ closure disc ↔ ‖z‖ ≤ 1 := by
  rw [cdisc_eq]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [← OnePoint.coe_injective h]
    exact mem_closedBall_zero_iff.1 hw
  · exact fun h => ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩

theorem pole_cdisc : pole ∉ closure disc := by
  rw [cdisc_eq]
  rintro ⟨w, -, h⟩
  exact OnePoint.coe_ne_infty w h

theorem compact_cdisc : IsCompact (closure disc) := isClosed_closure.isCompact
theorem compact_chalf : IsCompact (closure half) := isClosed_closure.isCompact

theorem mem_chalf {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im := ExtYu.mem_Hbar_iff

theorem injOn_dth (hu : u ∈ H) : InjOn (diskToHalf u) (closure disc) := by
  intro a ha b hb h
  induction a using OnePoint.rec with
  | infty => exact absurd ha pole_cdisc
  | coe a =>
    induction b using OnePoint.rec with
    | infty => exact absurd hb pole_cdisc
    | coe b =>
      change diskToHalf u (pt a) = diskToHalf u (pt b) at h
      by_cases h1 : a = 1 <;> by_cases h2 : b = 1
      · rw [h1, h2]
      · rw [diskToHalf_pt h2, h1] at h
        simp [diskToHalf, pt, pole] at h
      · rw [diskToHalf_pt h1, h2] at h
        simp [diskToHalf, pt, pole] at h
      · rw [diskToHalf_pt h1, diskToHalf_pt h2] at h
        have h3 := OnePoint.coe_injective h
        rw [← hd_dh hu (sub_ne_zero.2 (Ne.symm h1)), h3, hd_dh hu (sub_ne_zero.2 (Ne.symm h2))]

theorem dth_mem (hu : u ∈ H) {z : ℂ} (hz : ‖z‖ ≤ 1) : diskToHalf u (pt z) ∈ closure half := by
  have hp : (0 : ℝ) < u.im := hu
  by_cases h1 : z = 1
  · subst h1
    simp only [diskToHalf, pt, OnePoint.elim_some, ite_true]
    exact N1_1.pole_mem_closure_half
  · rw [diskToHalf_pt h1, mem_chalf, dh_im]
    have h2 : Complex.normSq z ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    exact div_nonneg (mul_nonneg hp.le (by linarith)) (Complex.normSq_nonneg _)

theorem norm_hd (hu : u ∈ H) {y : ℂ} (hy : 0 ≤ y.im) : ‖hd u y‖ ≤ 1 := by
  have hp : (0 : ℝ) < u.im := hu
  unfold hd
  rw [norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [← abs_norm (y-u), ← abs_norm (y - star u), ← sq_le_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith

theorem dth_hd (hu : u ∈ H) {y : ℂ} (hy : 0 ≤ y.im) : diskToHalf u (pt (hd u y)) = pt y := by
  have h0 : y - star u ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    have hp : (0 : ℝ) < u.im := hu
    simp at h1; linarith
  have h1 : hd u y ≠ 1 := fun h => by
    unfold hd at h
    rw [div_eq_one_iff_eq h0] at h
    exact sub_star_ne hu (by linear_combination -h)
  rw [diskToHalf_pt h1, dh_hd hu h0]

theorem dth_one : diskToHalf u (pt 1) = pole := by simp [diskToHalf, pt]

theorem image_dth (hu : u ∈ H) : diskToHalf u '' closure disc = closure half := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    induction x using OnePoint.rec with
    | infty => exact absurd hx pole_cdisc
    | coe z => exact dth_mem hu (mem_cdisc.1 hx)
  · intro y hy
    induction y using OnePoint.rec with
    | infty => exact ⟨pt 1, mem_cdisc.2 (by simp), dth_one⟩
    | coe y => exact ⟨pt (hd u y), mem_cdisc.2 (norm_hd hu (mem_chalf.1 hy)), dth_hd hu (mem_chalf.1 hy)⟩

/-! ### The inverse -/

theorem roundIn_dth (hu : u ∈ H) {x : Sph} (hx : x ∈ closure disc) : roundIn u (diskToHalf u x) = x :=
  N6_4Fin.inverseOn_eq (injOn_dth hu) hx

theorem roundIn_pt (hu : u ∈ H) {y : ℂ} (hy : 0 ≤ y.im) : roundIn u (pt y) = pt (hd u y) := by
  have h := roundIn_dth hu (mem_cdisc.2 (norm_hd hu hy))
  rwa [dth_hd hu hy] at h

theorem roundIn_pole (hu : u ∈ H) : roundIn u pole = pt 1 := by
  rw [← dth_one (u := u), roundIn_dth hu (mem_cdisc.2 (by simp))]

theorem roundIn_self (hu : u ∈ H) : roundIn u (pt u) = pt 0 := by
  rw [roundIn_pt hu (le_of_lt hu)]; simp [hd]

theorem dth_roundIn (hu : u ∈ H) {y : Sph} (hy : y ∈ closure half) :
    roundIn u y ∈ closure disc ∧ diskToHalf u (roundIn u y) = y :=
  N14_1.inverseOn_spec (by rwa [image_dth hu])

theorem continuousOn_roundIn (hu : u ∈ H) : ContinuousOn (roundIn u) (closure half) := by
  rw [← image_dth hu]
  exact N14_1.continuousOn_inverseOn compact_cdisc (N59_2Fin.continuous_diskToHalf u hu).continuousOn (injOn_dth hu)

theorem injOn_roundIn (hu : u ∈ H) : InjOn (roundIn u) (closure half) := fun x hx y hy h => by
  rw [← (dth_roundIn hu hx).2, h, (dth_roundIn hu hy).2]

theorem norm_hd_lt (hu : u ∈ H) {y : ℂ} (hy : 0 < y.im) : ‖hd u y‖ < 1 := by
  have hp : (0 : ℝ) < u.im := hu
  have h0 : y - star u ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    simp at h1; linarith
  unfold hd
  rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
  rw [← abs_norm (y-u), ← abs_norm (y - star u), ← sq_lt_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith

theorem norm_hd_real (hu : u ∈ H) (x : ℝ) : ‖hd u x‖ = 1 := by
  have hp : (0 : ℝ) < u.im := hu
  have h0 : (x : ℂ) - star u ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    simp at h1; linarith
  unfold hd
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h0)]
  have : (x : ℂ) - u = star ((x : ℂ) - star u) := by simp
  rw [this, norm_star]

theorem bijOn_roundIn (hu : u ∈ H) : BijOn (roundIn u) half disc := by
  refine ⟨?_, (injOn_roundIn hu).mono subset_closure, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [roundIn_pt hu (le_of_lt hy)]
    exact ⟨_, mem_ball_zero_iff.2 (norm_hd_lt hu hy), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : z ≠ 1 := fun h => by rw [h] at hz; simp [D] at hz
    refine ⟨pt (dh u z), ⟨_, N33_1Fin.dh_mem hu hz, rfl⟩, ?_⟩
    rw [← diskToHalf_pt h1]
    exact roundIn_dth hu (mem_cdisc.2 (mem_ball_zero_iff.1 hz).le)

theorem hd_zero (hu : u ∈ H) : hd u 0 = cis (2*u.arg) := by
  have h0 : u ≠ 0 := fun h => by
    have hp : (0 : ℝ) < u.im := hu
    rw [h] at hp; simp at hp
  have h1 : hd u 0 = u / star u := by unfold hd; rw [zero_sub, zero_sub, neg_div_neg_eq]
  have h2 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  have h3 : (‖u‖ : ℂ) * Complex.exp (u.arg * Complex.I) = u := Complex.norm_mul_exp_arg_mul_I u
  have h4 : star u = ‖u‖ * Complex.exp (-(u.arg * Complex.I)) := by
    have h5 := congrArg star h3
    rw [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I] at h5
    rw [Complex.star_def, ← h5, mul_neg]
  have h6 : u / star u = Complex.exp (u.arg * Complex.I) / Complex.exp (-(u.arg * Complex.I)) := by
    rw [h4]
    nth_rw 1 [← h3]
    exact mul_div_mul_left _ _ h2
  rw [h1, h6, ← Complex.exp_sub]
  unfold cis
  congr 1; push_cast; ring

theorem roundIn_zero (hu : u ∈ H) : roundIn u (pt 0) = pt (cis (2*u.arg)) := by
  rw [roundIn_pt hu (by simp), hd_zero hu]

theorem isRegion_disc : IsRegion disc :=
  ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
    ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.2 one_pos)).image _ OnePoint.continuous_coe.continuousOn⟩

/-- **The round chart is a chart of the open disc.** -/
theorem strip_roundIn (hu : u ∈ H) : StripChart (roundIn u) disc (roundIn u (pt 0)) (roundIn u pole) := by
  refine ⟨⟨⟨⟨N1_2.isRegion_half, isRegion_disc, bijOn_roundIn hu, (continuousOn_roundIn hu).mono subset_closure, ?_⟩,
    continuousOn_roundIn hu⟩, rfl, rfl⟩, injOn_roundIn hu⟩
  rintro z ⟨y, hy, h⟩ -
  obtain rfl : y = z := OnePoint.coe_injective h
  have hy' : 0 < y.im := hy
  have h0 : y - star u ≠ 0 := sub_star_ne' hu (subset_closure hy)
  have h1 : localCoord (roundIn u) =ᶠ[𝓝 y] hd u := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hy'] with x hx
    show value (roundIn u (pt x)) = _
    rw [roundIn_pt hu (le_of_lt hx)]; rfl
  exact DifferentiableAt.congr_of_eventuallyEq
    (((differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _) h0)) h1

end IGBlueprint.Lib.N47_2Fin
