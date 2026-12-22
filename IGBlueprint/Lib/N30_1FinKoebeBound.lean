import IGBlueprint.Lib.N30_1FinKoebeDefs
import IGBlueprint.Lib.KoebeScaling
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The uniform bound of the normalized exterior maps (`GoalBound`)

For `f` univalent on `R < ‖z‖` with `f z - z → 0`, `‖f z - z‖ ≤ 20 R` for `2 R ≤ ‖z‖`.

Put `e u = f (1/u) - 1/u`, `e 0 = 0`; it is holomorphic on `‖u‖ < 1/R`. The value `w = f (3R/2)` is
omitted on `‖z‖ > 3R/2` by injectivity, so `g u = 1/(f (1/u) - w) = u/(1 + u (e u - w))` is univalent
on `‖u‖ < 2/(3R)` with `g 0 = 0`, `g' 0 = 1`. By the quarter theorem on `‖u‖ < 1/(2R)` and injectivity
`‖g u‖ ≥ 1/(8R)` for `‖u‖ = 1/(2R)`, so `‖e u - w‖ ≤ 10 R` there, hence on the whole disc by the
maximum principle; at `u = 0` this is `‖w‖ ≤ 10 R`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N30_1FinKoebe

/-- The error `f z - z` in the coordinate `u = 1/z`, with the value `0` at `0`. -/
def errAt (f : ℂ → ℂ) (u : ℂ) : ℂ := if u = 0 then 0 else f u⁻¹ - u⁻¹

theorem errAt_zero (f : ℂ → ℂ) : errAt f 0 = 0 := ite_eq_left rfl

theorem errAt_of_ne (f : ℂ → ℂ) {u : ℂ} (hu : u ≠ 0) : errAt f u = f u⁻¹ - u⁻¹ := ite_eq_right hu

theorem inv_mem_compl_closedBall {R : ℝ} {u : ℂ} (hu : u ≠ 0) (h : ‖u‖ < R⁻¹) (hR : 0 < R) :
    u⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := by
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
  exact (lt_inv_comm₀ hR (norm_pos_iff.2 hu)).2 h

/-- The error is holomorphic at infinity. -/
theorem differentiableOn_errAt {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R) (hf : Uni (closedBall 0 R) f) :
    DifferentiableOn ℂ (errAt f) (ball 0 R⁻¹) := by
  have hn : ball (0 : ℂ) R⁻¹ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (inv_pos.2 hR)
  refine (differentiableOn_compl_singleton_and_continuousAt_iff hn).1 ⟨?_, ?_⟩
  · have h : DifferentiableOn ℂ (fun u : ℂ => f u⁻¹ - u⁻¹) (ball 0 R⁻¹ \ {0}) := by
      have hi : DifferentiableOn ℂ (fun u : ℂ => u⁻¹) (ball 0 R⁻¹ \ {0}) :=
        fun u hu => (differentiableAt_inv (𝕜 := ℂ) hu.2).differentiableWithinAt
      exact (hf.diff.comp hi fun u hu =>
        inv_mem_compl_closedBall hu.2 (mem_ball_zero_iff.1 hu.1) hR).sub hi
    exact h.congr fun u hu => errAt_of_ne f hu.2
  · rw [continuousAt_iff_punctured_nhds, errAt_zero]
    refine (hf.inf.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (errAt_of_ne f hu).symm

/-- **Uniform bound of the normalized maps.** -/
theorem norm_sub_le_of_uni {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R) (hf : Uni (closedBall 0 R) f)
    {z : ℂ} (hz : 2 * R ≤ ‖z‖) : ‖f z - z‖ ≤ 20 * R := by
  set e := errAt f with he
  have hed := differentiableOn_errAt hR hf
  rw [← he] at hed
  set p : ℂ := ((3 / 2 * R : ℝ) : ℂ) with hp
  have hpn : ‖p‖ = 3 / 2 * R := by
    rw [hp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpm : p ∈ (closedBall (0 : ℂ) R)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, hpn]; linarith
  set w := f p with hw
  set s : ℝ := (3 / 2 * R)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hsR : s < R⁻¹ := inv_strictAnti₀ hR (by linarith)
  have hsub : ball (0 : ℂ) s ⊆ ball 0 R⁻¹ := ball_subset_ball hsR.le
  have hmem : ∀ u ∈ ball (0 : ℂ) s, u ≠ 0 → u⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := fun u hu h0 =>
    inv_mem_compl_closedBall h0 (mem_ball_zero_iff.1 (hsub hu)) hR
  let d : ℂ → ℂ := fun u => 1 + u * (e u - w)
  have hdv : ∀ u, u ≠ 0 → d u = u * (f u⁻¹ - w) := by
    intro u hu
    simp only [d, he, errAt_of_ne f hu]
    field_simp
    ring
  have hfw : ∀ u ∈ ball (0 : ℂ) s, u ≠ 0 → f u⁻¹ - w ≠ 0 := by
    intro u hu h0 h
    have h1 := hf.inj (hmem u hu h0) hpm (sub_eq_zero.1 h)
    have h2 : ‖u‖ = s := by rw [← inv_inv u, h1, norm_inv, hpn]
    exact (mem_ball_zero_iff.1 hu).ne h2
  have hd0 : ∀ u ∈ ball (0 : ℂ) s, d u ≠ 0 := by
    intro u hu
    by_cases h0 : u = 0
    · simp [d, h0]
    · rw [hdv u h0]; exact mul_ne_zero h0 (hfw u hu h0)
  have hdd : DifferentiableOn ℂ d (ball 0 s) :=
    (differentiableOn_id.mul ((hed.mono hsub).sub_const w)).const_add 1
  let g : ℂ → ℂ := fun u => u / d u
  have hgd : DifferentiableOn ℂ g (ball 0 s) := differentiableOn_id.div hdd hd0
  have hgv : ∀ u, u ≠ 0 → g u = (f u⁻¹ - w)⁻¹ := by
    intro u hu
    simp only [g, hdv u hu]
    rw [div_mul_eq_div_div, div_self hu, one_div]
  have hg0 : g 0 = 0 := zero_div _
  have hgn : ∀ u ∈ ball (0 : ℂ) s, g u = 0 → u = 0 := fun u hu h =>
    (div_eq_zero_iff.1 h).resolve_right (hd0 u hu)
  have hgi : InjOn g (ball 0 s) := by
    intro u hu v hv h
    by_cases hu0 : u = 0
    · rw [hu0, hg0] at h; rw [hu0, hgn v hv h.symm]
    by_cases hv0 : v = 0
    · rw [hv0, hg0] at h; rw [hv0, hgn u hu h]
    rw [hgv u hu0, hgv v hv0, inv_inj, sub_left_inj] at h
    exact inv_injective (hf.inj (hmem u hu hu0) (hmem v hv hv0) h)
  have h0s : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs0
  have hg' : deriv g 0 = 1 := by
    have h1 := (hdd.differentiableAt (isOpen_ball.mem_nhds h0s)).hasDerivAt
    have h2 := (hasDerivAt_id (0 : ℂ)).fun_div h1 (hd0 0 h0s)
    refine h2.deriv.trans ?_
    simp [d]
  set r : ℝ := (2 * R)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hrs : r < s := inv_strictAnti₀ (by positivity) (by linarith)
  have hrsub : ball (0 : ℂ) r ⊆ ball 0 s := ball_subset_ball hrs.le
  have hq := KoebeScaling.ball_subset_image_quarter_disk hr0 (hgd.mono hrsub) (hgi.mono hrsub)
  rw [hg0, hg', norm_one, mul_one] at hq
  have hbd : ∀ u ∈ sphere (0 : ℂ) r, ‖e u - w‖ ≤ 10 * R := by
    intro u hu
    have hun : ‖u‖ = r := mem_sphere_zero_iff_norm.1 hu
    have hu0 : u ≠ 0 := norm_pos_iff.1 (hun ▸ hr0)
    have hus : u ∈ ball (0 : ℂ) s := mem_ball_zero_iff.2 (hun ▸ hrs)
    have hge : r / 4 ≤ ‖g u‖ := by
      by_contra! hlt
      obtain ⟨v, hv, hvu⟩ := hq (mem_ball_zero_iff.2 hlt)
      have := hgi (hrsub hv) hus hvu
      rw [← this] at hun
      exact (mem_ball_zero_iff.1 hv).ne hun
    rw [hgv u hu0, norm_inv] at hge
    have hle : ‖f u⁻¹ - w‖ ≤ (r / 4)⁻¹ :=
      (le_inv_comm₀ (by positivity) (norm_pos_iff.2 (hfw u hus hu0))).1 hge
    have h8 : (r / 4)⁻¹ = 8 * R := by rw [hr]; field_simp; norm_num
    have h2 : ‖u⁻¹‖ = 2 * R := by rw [norm_inv, hun, hr, inv_inv]
    calc ‖e u - w‖ = ‖(f u⁻¹ - w) - u⁻¹‖ := by rw [he, errAt_of_ne f hu0]; ring_nf
      _ ≤ ‖f u⁻¹ - w‖ + ‖u⁻¹‖ := norm_sub_le _ _
      _ ≤ 10 * R := by rw [h2]; linarith
  have hmax : ∀ u ∈ closedBall (0 : ℂ) r, ‖e u - w‖ ≤ 10 * R := by
    intro u hu
    have hc : DiffContOnCl ℂ (fun u => e u - w) (ball 0 r) := by
      have : DifferentiableOn ℂ (fun u => e u - w) (closure (ball 0 r)) :=
        (hed.sub_const w).mono (closure_ball_subset_closedBall.trans
          ((closedBall_subset_ball hrs).trans hsub))
      exact this.diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc ?_
      ((closure_ball (0 : ℂ) hr0.ne').symm ▸ hu)
    rw [frontier_ball (0 : ℂ) hr0.ne']
    exact hbd
  have hw10 : ‖w‖ ≤ 10 * R := by
    have h := hmax 0 (mem_closedBall_self hr0.le)
    rwa [he, errAt_zero, zero_sub, norm_neg] at h
  have hzp : 0 < ‖z‖ := by linarith
  have hz0 : z⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 hzp)
  have hzr : z⁻¹ ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_anti₀ (by positivity) hz
  have h := hmax _ hzr
  rw [he, errAt_of_ne f hz0, inv_inv] at h
  calc ‖f z - z‖ = ‖(f z - z - w) + w‖ := by rw [sub_add_cancel]
    _ ≤ ‖f z - z - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ 20 * R := by linarith

theorem goalBound : GoalBound :=
  ⟨20, by norm_num, fun _ _ hR hf _ hz => norm_sub_le_of_uni hR hf hz⟩

end IGBlueprint.Lib.N30_1FinKoebe

