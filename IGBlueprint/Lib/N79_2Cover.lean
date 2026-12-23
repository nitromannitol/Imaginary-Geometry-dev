import IGBlueprint.Lib.N79_2OuterEdge
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import QuantumZipper.Proofs.Complex.KoebeBasic
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! Periodic functions on the strip read through a map `E` of period `2πi` which is univalent modulo the
period. `σ` is any choice of preimage. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_2

/-- What is used of `E` and its section `σ`. -/
structure Cover (m : ℝ) (E σ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ E (strip m)
  per : ∀ w ∈ strip m, E (w + (2 * π : ℝ) * I) = E w
  inj : ∀ w ∈ strip m, ∀ w' ∈ strip m, E w = E w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I
  mem : ∀ z ∈ E '' strip m, σ z ∈ strip m
  right : ∀ z ∈ E '' strip m, E (σ z) = z

variable {m : ℝ} {E σ : ℂ → ℂ}

/-- On a disk of radius less than `π` inside the strip the map is injective. -/
theorem Cover.injOn_small (hE : Cover m E σ) {w0 : ℂ} {r : ℝ} (hr : r ≤ 3)
    (hsub : ball w0 r ⊆ strip m) : InjOn E (ball w0 r) := by
  intro a ha b hb h
  obtain ⟨j, hj⟩ := hE.inj a (hsub ha) b (hsub hb) h
  have hd : ‖b - a‖ < 6 := by
    have h1 := norm_sub_le (b - w0) (a - w0)
    rw [sub_sub_sub_cancel_right] at h1
    rw [mem_ball_iff_norm] at ha hb
    linarith
  have hn : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
    rw [hj, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos Real.two_pi_pos]
  have hj0 : j = 0 := by
    by_contra h0
    have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 := mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le
    linarith [Real.pi_gt_three]
  rw [hj, hj0]; simp

theorem Cover.exists_ball (hE : Cover m E σ) {w0 : ℂ} (hw0 : w0 ∈ strip m) :
    ∃ r > 0, ball w0 r ⊆ strip m ∧ InjOn E (ball w0 r) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_strip m) w0 hw0
  have h := (ball_subset_ball (min_le_left r 3)).trans hsub
  exact ⟨min r 3, lt_min hr (by norm_num), h, hE.injOn_small (min_le_right _ _) h⟩

theorem Cover.deriv_ne_zero (hE : Cover m E σ) {w : ℂ} (hw : w ∈ strip m) : deriv E w ≠ 0 := by
  obtain ⟨r, hr, hsub, hi⟩ := hE.exists_ball hw
  exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (hE.diff.mono hsub) hi (mem_ball_self hr)

theorem Cover.isOpen_image (hE : Cover m E σ) : IsOpen (E '' strip m) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨r, hr, hsub, hi⟩ := hE.exists_ball hw
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hE.diff.mono hsub) hi
  exact mem_of_superset (ho.mem_nhds (mem_image_of_mem E (mem_ball_self hr))) (image_mono hsub)

/-- Near each point of the image, a periodic function read through `σ` is the function read through a
holomorphic local inverse. -/
theorem Cover.local_inverse (hE : Cover m E σ) {z0 : ℂ} (hz0 : z0 ∈ E '' strip m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z0 ∧ g z0 ∈ strip m ∧
      ∀ f : ℂ → ℝ, (∀ w ∈ strip m, f (w + (2 * π : ℝ) * I) = f w) →
        (fun z => f (σ z)) =ᶠ[𝓝 z0] fun z => f (g z) := by
  obtain ⟨w0, hw0, rfl⟩ := hz0
  obtain ⟨r, hr, hsub, hi⟩ := hE.exists_ball hw0
  have hd := hE.diff.mono hsub
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hd hi
  set g := Function.invFunOn E (ball w0 r) with hg
  have hgE {w : ℂ} (hw : w ∈ ball w0 r) : g (E w) = w := hi.leftInvOn_invFunOn hw
  have hga : AnalyticAt ℂ g (E w0) := by
    refine DifferentiableOn.analyticAt (s := E '' ball w0 r) ?_
      (ho.mem_nhds (mem_image_of_mem E (mem_ball_self hr)))
    rintro _ ⟨w, hw, rfl⟩
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hd hi
      hw).differentiableAt.differentiableWithinAt
  refine ⟨g, hga, by rw [hgE (mem_ball_self hr)]; exact hw0, fun f hf => ?_⟩
  filter_upwards [ho.mem_nhds (mem_image_of_mem E (mem_ball_self hr))] with z hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hz : E w ∈ E '' strip m := mem_image_of_mem E (hsub hw)
  obtain ⟨j, hj⟩ := hE.inj w (hsub hw) (σ (E w)) (hE.mem _ hz) (hE.right _ hz).symm
  rw [hgE hw, hj]
  -- the period, `j` times
  have h : ∀ k : ℤ, ∀ w ∈ strip m, f (w + (k * (2 * π) : ℝ) * I) = f w := fun k w hw => by
    have h := periodic_int (m := m) (g := fun w => (f w : ℂ))
      (fun w hw => by simp only [hf w hw]) k w hw
    exact_mod_cast h
  exact h j w (hsub hw)

theorem Cover.continuousOn_comp (hE : Cover m E σ) {f : ℂ → ℝ}
    (hf : ContinuousOn f (strip m)) (hper : ∀ w ∈ strip m, f (w + (2 * π : ℝ) * I) = f w) :
    ContinuousOn (fun z => f (σ z)) (E '' strip m) := fun z0 hz0 => by
  obtain ⟨g, hga, hg0, h⟩ := hE.local_inverse hz0
  have h1 : ContinuousAt (fun z => f (g z)) z0 :=
    (hf.continuousAt ((isOpen_strip m).mem_nhds hg0)).comp hga.continuousAt
  exact (h1.congr (h f hper).symm).continuousWithinAt

theorem Cover.harmonicOnNhd_comp (hE : Cover m E σ) {f : ℂ → ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f (strip m))
    (hper : ∀ w ∈ strip m, f (w + (2 * π : ℝ) * I) = f w) :
    InnerProductSpace.HarmonicOnNhd (fun z => f (σ z)) (E '' strip m) := fun z0 hz0 => by
  obtain ⟨g, hga, hg0, h⟩ := hE.local_inverse hz0
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 (isOpen_strip m) _ hg0
  have hft : InnerProductSpace.HarmonicOnNhd f (ball (g z0) t) := fun u hu => hf u (hsub hu)
  obtain ⟨F, hFa, hFe⟩ := hft.exists_analyticOnNhd_ball_re_eq
  have ha : AnalyticAt ℂ (fun z => F (g z)) z0 := (hFa _ (mem_ball_self ht)).comp_of_eq hga rfl
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_re
  have hev : ∀ᶠ z in 𝓝 z0, g z ∈ ball (g z0) t :=
    hga.continuousAt.eventually_mem (ball_mem_nhds _ ht)
  filter_upwards [hev, h f hper] with z hz hz'
  rw [hz']
  exact hFe hz

#print axioms Cover.continuousOn_comp
#print axioms Cover.harmonicOnNhd_comp

end IGBlueprint.Lib.N79_2
