import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N29_8FinTrk
import InteractingSLE.Spec.Sec5.Aux61TwoSReflect

/-!
# Node 48.3, `DriveStep`: two boundary readings of one half path

`seam`: near a real point whose value at the time `t` is not in the exterior of the time `s`, the readings at the times `s ≤ t` differ by
an increasing change of the real line. `fi_ncst`: the boundary values are not constant on an interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal
open QuantumZipper (isOpen_H)

namespace IGBlueprint.Lib.N48_3Fin

local notation "QH" => QuantumZipper.H
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin InteractingSLE InteractingSLE.Sec5.Aux61TwoS

variable {a : HalfPath} {s t : ℝ≥0}

/-- The change of coordinates from the time `t` to the time `s`. -/
def Tr (a : HalfPath) (s t : ℝ≥0) (z : ℂ) : ℂ := Gf a s (Fi a t z)

theorem fi_mem (ha : a.valid) (hst : s ≤ t) {z : ℂ} (hz : z ∈ QH) : Fi a t z ∈ QH \ Kf a s := by
  have h1 := (Fi_conf ha t).2.mapsTo hz
  exact ⟨h1.1, fun h => h1.2 (Kf_mono (a := a) hst h)⟩

theorem tr_diff (ha : a.valid) (hst : s ≤ t) : DifferentiableOn ℂ (Tr a s t) QH :=
  (mapOut ha s).1.1.comp (Fi_conf ha t).1 fun _ hz => fi_mem ha hst hz

theorem tr_maps (ha : a.valid) (hst : s ≤ t) : MapsTo (Tr a s t) QH QH := fun _ hz => (mapOut ha s).1.2.mapsTo (fi_mem ha hst hz)

theorem tr_inj (ha : a.valid) (hst : s ≤ t) : InjOn (Tr a s t) QH := fun _ hz _ hw h =>
  (Fi_conf ha t).2.injOn hz hw ((mapOut ha s).1.2.injOn (fi_mem ha hst hz) (fi_mem ha hst hw) h)

theorem fi_tr (ha : a.valid) (hst : s ≤ t) {z : ℂ} (hz : z ∈ QH) : Fi a s (Tr a s t z) = Fi a t z := Fi_Gf ha (fi_mem ha hst hz)

/-- A boundary value which the path does not see between the times `s` and `t` is no point of the exterior of the time `s`. -/
theorem fi_old (ha : a.valid) {B : Set ℂ} (hB : ∀ u, s ≤ u → u ≤ t → a.η u ∈ B) {x : ℝ} (hx : Fi a t x ∉ B) :
    Fi a t x ∉ QH \ Kf a s := fun h => by
  rcases (Fi_bdry ha (t := t) x).2.2 with h1 | ⟨u, hu, h1⟩
  · exact absurd (show 0 < (Fi a t x).im from h.1) (by rw [h1]; exact lt_irrefl _)
  · rcases le_total s u with h2 | h2
    · exact hx (h1 ▸ hB u h2 hu.2)
    · exact (HalfPlaneSep.H_diff_fillH_subset_H_diff (N29_3.isCompact_image ha.1 s).isClosed h).2 ⟨u, ⟨zero_le, h2⟩, h1⟩

/-- **The two readings differ by an increasing change of the real line.** -/
theorem seam (ha : a.valid) (hst : s ≤ t) {x₀ r : ℝ} (hr : 0 < r) (hx : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) r → Fi a t x ∉ QH \ Kf a s) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Ioo (x₀ - r) (x₀ + r)) ∧ ContinuousOn g (Ioo (x₀ - r) (x₀ + r)) ∧
      ∀ x ∈ Ioo (x₀ - r) (x₀ + r), Tendsto (Tr a s t) (𝓝[QH] (x : ℂ)) (𝓝 (g x)) ∧ Fi a s (g x) = Fi a t x := by
  have hb : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) r ↔ x ∈ Ioo (x₀ - r) (x₀ + r) := fun x => by
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hsub : QH ∩ ball (x₀ : ℂ) r ⊆ QH := inter_subset_left
  obtain ⟨G, hG⟩ := exists_isPosReflect (Ξ := Tr a s t) hr ((tr_diff ha hst).mono hsub) (fun z hz => tr_maps ha hst hz.1)
    ((tr_inj ha hst).mono hsub) fun x hxb => by
      have h1 : Tendsto (Fi a t) (𝓝[QH] (x : ℂ)) (𝓝[QH \ Kf a s] (Fi a t x)) := tendsto_nhdsWithin_iff.2 ⟨Fi_lim ha t x, by
        filter_upwards [self_mem_nhdsWithin] with z hz using fi_mem ha hst hz⟩
      exact (IsMapOut.tendsto_im_nhdsWithin (hull ha s) (mapOut ha s) (hx x hxb)).comp h1
  have hG0 : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), G x = ((G x).re : ℂ) := fun x hx =>
    Complex.ext rfl (by rw [ofReal_im]; exact hG.im_eq_zero ((hb x).2 hx))
  have hGt : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), Tendsto (Tr a s t) (𝓝[QH] (x : ℂ)) (𝓝 ((G x).re : ℂ)) := fun x hx => by
    rw [← hG0 x hx]; exact hG.tendsto ((hb x).2 hx)
  have hd : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), HasDerivAt (fun x : ℝ => (G x).re) (deriv G x).re x := fun x hx =>
    ((hG.diff.differentiableAt (isOpen_ball.mem_nhds ((hb x).2 hx))).hasDerivAt).real_of_complex
  have hc : ContinuousOn (fun x : ℝ => (G x).re) (Ioo (x₀ - r) (x₀ + r)) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨fun x => (G x).re, strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc fun x hx => ?_, hc, fun x hx => ⟨hGt x hx, ?_⟩⟩
  · rw [isOpen_Ioo.interior_eq] at hx
    rw [(hd x hx).deriv]; exact (hG.deriv_pos ((hb x).2 hx)).2
  · have hne : (𝓝[QH] (x : ℂ)).NeBot := N29_3R.neBot x
    have h1 : Tendsto (Tr a s t) (𝓝[QH] (x : ℂ)) (𝓝[QH] ((G x).re : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hGt x hx, by
      filter_upwards [self_mem_nhdsWithin] with z hz using tr_maps ha hst hz⟩
    refine tendsto_nhds_unique ((Fi_lim ha s _).comp h1) ((Fi_lim ha t x).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (fi_tr ha hst hz).symm

/-- **The boundary values are not constant on an interval.** -/
theorem fi_ncst (ha : a.valid) {x₁ x₂ : ℝ} (h : x₁ < x₂) (c : ℂ) : ¬ ∀ x ∈ Icc x₁ x₂, Fi a t x = c := fun hc => by
  set m := (x₁ + x₂) / 2 with hm
  set r := (x₂ - x₁) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hreal : ∀ z ∈ ball (m : ℂ) r, z.im = 0 → Fi a t z = c := fun z hz h0 => by
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
    rw [e] at hz ⊢
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    exact hc _ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨g, hg, hgf, -⟩ := N4_1.reflection_conj (fun z => Fi a t z - c) m r hr0
    (((Fi_nearId ha t).cont.mono fun z hz => hz.2).sub continuousOn_const) (((Fi_conf ha t).1.mono fun z hz => hz.2).sub_const c)
    fun z hz h0 => by simp [hreal z hz h0]
  have h0 : EqOn g 0 (ball (m : ℂ) r) := by
    refine (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const (convex_ball _ _).isPreconnected
      (mem_ball_self hr0) (N4_1.frequently_real (fun y hy => ?_) hr0)
    show g y = 0
    rw [hgf y hy (by simp), hreal y hy (by simp), sub_self]
  have hp : ∀ e : ℝ, 0 < e → e < r → (m : ℂ) + e * I ∈ ball (m : ℂ) r ∧ (m : ℂ) + e * I ∈ QH := fun e h1 h2 => by
    refine ⟨?_, by show 0 < ((m : ℂ) + e * I).im; simpa using h1⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]; exact h2
  have h1 := hp (r / 2) (by linarith) (by linarith)
  have h2 := hp (r / 3) (by linarith) (by linarith)
  have e : ∀ z ∈ ball (m : ℂ) r, z ∈ QH → Fi a t z = c := fun z hz hzH => by
    have := h0 hz
    rw [hgf z hz (le_of_lt hzH)] at this
    exact sub_eq_zero.1 this
  have h3 := (Fi_conf ha t).2.injOn h1.2 h2.2 ((e _ h1.1 h1.2).trans (e _ h2.1 h2.2).symm)
  have h4 := congrArg Complex.im h3
  simp at h4
  linarith

end IGBlueprint.Lib.N48_3Fin
