import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Pockets
import Mathlib.Topology.Order.IntermediateValue

/-!
# `ChartPart` of node 79.1: a flat side does not reach the end of a shore

`size p = ‖p‖ / (1 + ‖p‖)` is a coordinate of the closed shore of one side: it is 0 at 0 and 1 at `∞`. `inner_ray`: a continuous injective map from an open
interval to the closed shore never takes the values 0 and `∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedRwc

open IGBlueprint

/-- The size of a point of the sphere, in `[0,1]`. -/
def size (p : Sph) : ℝ := p.elim 1 fun z => ‖z‖ / (1 + ‖z‖)

theorem size_pt (z : ℂ) : size (pt z) = ‖z‖ / (1 + ‖z‖) := rfl

theorem size_pole : size pole = 1 := rfl

theorem size_eq (z : ℂ) : size (pt z) = 1 - (1 + ‖z‖)⁻¹ := by
  have : (1 + ‖z‖) ≠ 0 := by positivity
  rw [size_pt]; field_simp; ring

theorem size_cont : Continuous size := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  induction p using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    rw [coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => 1 - (1 + ‖z‖)⁻¹) (cocompact ℂ) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.add_atTop tendsto_norm_cocompact_atTop).inv_tendsto_atTop)
    rw [sub_zero] at h1
    exact h1.congr fun z => (size_eq z).symm
  | coe z =>
    refine OnePoint.continuousAt_coe.2 ?_
    have h1 : Continuous fun z : ℂ => ‖z‖ / (1 + ‖z‖) := continuous_norm.div (by fun_prop) fun z => by positivity
    exact h1.continuousAt

theorem size_nonneg (p : Sph) : 0 ≤ size p := by
  induction p using OnePoint.rec with
  | infty => exact zero_le_one
  | coe z => exact div_nonneg (norm_nonneg z) (by positivity)

theorem size_lt (z : ℂ) : size (pt z) < 1 := by
  rw [size_eq]; have : 0 < (1 + ‖z‖)⁻¹ := by positivity
  linarith

theorem size_le (p : Sph) : size p ≤ 1 := by
  induction p using OnePoint.rec with
  | infty => exact le_rfl
  | coe z => exact (size_lt z).le

/-- The closed shore of one side. -/
def shore (s : Side) : Set Sph := {p | p = pole ∨ p = pt 0 ∨ p ∈ s.physicalRay}

theorem size_inj (s : Side) : InjOn size (shore s) := by
  have h1 : ∀ p ∈ shore s, p = pole ∨ ∃ x : ℝ, 0 ≤ s.sign * x ∧ p = pt x := by
    rintro p (rfl | rfl | ⟨x, hx, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨0, by simp, by simp⟩
    · exact .inr ⟨x, le_of_lt hx, rfl⟩
  intro p hp p' hp' e
  rcases h1 p hp with rfl | ⟨x, hx, rfl⟩ <;> rcases h1 p' hp' with rfl | ⟨y, hy, rfl⟩
  · rfl
  · exact absurd e (size_lt _).ne'
  · exact absurd e (size_lt _).ne
  · rw [size_eq, size_eq, sub_right_inj, inv_inj, add_right_inj, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at e
    have : x = y := by
      cases s
      · simp only [Side.sign] at hx hy
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at e; linarith
      · simp only [Side.sign] at hx hy
        rwa [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at e
    rw [this]

/-- **A continuous injective map from an open interval to the closed shore does not reach the ends.** -/
theorem inner_ray {s : Side} {g : ℝ → Sph} {a b : ℝ} (hc : ContinuousOn g (Ioo a b)) (hi : InjOn g (Ioo a b)) (hg : ∀ x ∈ Ioo a b, g x ∈ shore s) :
    ∀ x ∈ Ioo a b, g x ∈ s.physicalRay := by
  intro x hx
  obtain ⟨u, hu1, hu2⟩ := exists_between hx.1
  obtain ⟨v, hv1, hv2⟩ := exists_between hx.2
  have hs : Icc u v ⊆ Ioo a b := fun t ht => ⟨hu1.trans_le ht.1, ht.2.trans_lt hv2⟩
  have hc' : ContinuousOn (size ∘ g) (Icc u v) := size_cont.comp_continuousOn (hc.mono hs)
  have hi' : InjOn (size ∘ g) (Icc u v) := fun y hy z hz e => hi (hs hy) (hs hz) (size_inj s (hg y (hs hy)) (hg z (hs hz)) e)
  have mu : u ∈ Icc u v := ⟨le_rfl, (hu2.trans hv1).le⟩
  have mv : v ∈ Icc u v := ⟨(hu2.trans hv1).le, le_rfl⟩
  have mx : x ∈ Icc u v := ⟨hu2.le, hv1.le⟩
  have key : 0 < size (g x) ∧ size (g x) < 1 := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (hu2.trans hv1).le hc' hi' with h | h
    · exact ⟨(size_nonneg _).trans_lt (h mu mx hu2), (h mx mv hv1).trans_le (size_le _)⟩
    · exact ⟨(size_nonneg _).trans_lt (h mx mv hv1), (h mu mx hu2).trans_le (size_le _)⟩
  rcases hg x hx with h | h | h
  · rw [h] at key; exact absurd key.2 (lt_irrefl _)
  · rw [h, size_pt] at key; simp at key
  · exact h

end IGBlueprint.Lib.N79_1FedRwc
