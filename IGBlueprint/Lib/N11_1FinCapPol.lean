import IGBlueprint.Lib.N11_1FinCapRim
import IGBlueprint.Lib.N11_1FinArg

/-! # Node 11.1, `CapDensity`: the argument of the derivative near the pole

A conformal map of the half-plane into itself which fixes the pole and is real near it has there a bounded
argument of the derivative (`arg_pole`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinRail (IsArg isArg_arg)
open QuantumZipper (H)

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

theorem isArg_inv_sq {z : ℂ} (hz : z ≠ 0) : IsArg (-(2 * z.arg)) (z⁻¹ * z⁻¹) := by
  refine ⟨mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hz), ?_⟩
  have h : z⁻¹ = (‖z⁻¹‖ : ℂ) * Complex.exp ((-z.arg : ℝ) * Complex.I) := by
    conv_lhs => rw [(isArg_arg hz).2]
    rw [mul_inv, ← Complex.exp_neg, norm_inv]
    push_cast
    ring_nf
  conv_lhs => rw [h]
  rw [norm_mul]
  push_cast
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  ring

theorem slit_H {z : ℂ} (hz : z ∈ H) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr (show 0 < z.im from hz).ne')

theorem iv_cont : ContinuousOn iv H := fun _ hz =>
  (iv_deriv (ne_zero_H hz)).continuousAt.continuousWithinAt

/-- The argument is bounded near the pole. -/
theorem arg_pole {f : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H H)
    (ha : Lift H f a) (hinf : Tendsto (fun z => ‖f z‖) (comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 H) atTop)
    {R : ℝ} (hreal : ∀ t : ℝ, R < |t| → ∃ y : ℝ, y ≠ 0 ∧ Tendsto f (𝓝[H] (t : ℂ)) (𝓝 (y : ℂ))) :
    ∃ R' B : ℝ, ∀ z ∈ H, R' < ‖z‖ → |a z| ≤ B := by
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  set g : ℂ → ℂ := fun w => iv (f (iv w)) with hg
  have hgm : MapsTo g H H := fun w hw => iv_H (hm (iv_H hw))
  have hgi : InjOn g H := fun w hw v hv e => by
    have h1 := congrArg iv e
    simp only [hg, iv_iv] at h1
    have h2 := congrArg iv (hi (iv_H hw) (iv_H hv) h1)
    rwa [iv_iv, iv_iv] at h2
  have hgd' : ∀ w ∈ H, HasDerivAt g ((f (iv w))⁻¹ * (f (iv w))⁻¹ * (deriv f (iv w) * (w⁻¹ * w⁻¹))) w :=
    fun w hw => by
      have h1 := (hd.differentiableAt (hHo.mem_nhds (iv_H hw))).hasDerivAt
      have h2 := (h1.comp w (iv_deriv (ne_zero_H hw)))
      exact HasDerivAt.comp (h₂ := iv) (h := f ∘ iv) w (iv_deriv (ne_zero_H (hm (iv_H hw)))) h2
  have hgd : DifferentiableOn ℂ g H := fun w hw => (hgd' w hw).differentiableAt.differentiableWithinAt
  set a' : ℂ → ℝ := fun w => -(2 * (f (iv w)).arg) + (a (iv w) + -(2 * w.arg)) with ha'
  have hL : Lift H g a' := by
    refine ⟨?_, fun w hw => ?_⟩
    · have c1 : ContinuousOn (fun w => (f (iv w)).arg) H := fun w hw =>
        ((Complex.continuousAt_arg (slit_H (hm (iv_H hw)))).comp
          (hd.differentiableAt (hHo.mem_nhds (iv_H hw))).continuousAt |>.comp
            (iv_deriv (ne_zero_H hw)).continuousAt).continuousWithinAt
      have c2 : ContinuousOn (fun w => a (iv w)) H := ha.1.comp iv_cont fun w hw => iv_H hw
      have c3 : ContinuousOn (fun w : ℂ => w.arg) H := fun w hw =>
        (Complex.continuousAt_arg (slit_H hw)).continuousWithinAt
      exact ((c1.const_mul 2).neg).add (c2.add (c3.const_mul 2).neg)
    · rw [(hgd' w hw).deriv]
      have h1 : IsArg (a (iv w)) (deriv f (iv w)) := ha.2 _ (iv_H hw)
      exact (isArg_inv_sq (ne_zero_H (hm (iv_H hw)))).mul (h1.mul (isArg_inv_sq (ne_zero_H hw)))
  -- the boundary values of `g`
  set r : ℝ := (|R| + 1)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hbig : ∀ w : ℝ, 0 < w → w < r → R < w⁻¹ := fun w hw hwr => by
    have h1 : |R| + 1 < w⁻¹ := by rwa [lt_inv_comm₀ (by positivity) hw]
    linarith [le_abs_self R]
  have hlim : ∀ t : ℝ, |t| < r → ∃ y : ℝ, Tendsto g (𝓝[H] (t : ℂ)) (𝓝 (y : ℂ)) := fun t ht => by
    by_cases h0 : t = 0
    · subst h0
      refine ⟨0, ?_⟩
      have h1 : Tendsto iv (𝓝[H] ((0 : ℝ) : ℂ)) (comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 H) := by
        refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
        · have h2 : Tendsto (fun z : ℂ => ‖z‖) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have h3 := (continuous_norm (E := ℂ)).tendsto ((0 : ℝ) : ℂ)
              rw [Complex.ofReal_zero, norm_zero] at h3
              exact h3.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with z hz using norm_pos_iff.2 (ne_zero_H hz)
          refine (tendsto_inv_nhdsGT_zero.comp h2).congr fun z => ?_
          simp only [comp_apply, iv_norm]
        · filter_upwards [self_mem_nhdsWithin] with z hz using iv_H hz
      have h2 := hinf.comp h1
      have h3 : Tendsto (fun z => f (iv z)) (𝓝[H] ((0 : ℝ) : ℂ)) (comap (fun z : ℂ => ‖z‖) atTop ⊓ 𝓟 H) :=
        tendsto_inf.2 ⟨tendsto_comap_iff.2 h2, tendsto_principal.2 (by
          filter_upwards [self_mem_nhdsWithin] with z hz using hm (iv_H hz))⟩
      exact ((iv_far inf_le_right (tendsto_comap.mono_left inf_le_left)).comp h3).mono_right
        nhdsWithin_le_nhds
    · obtain ⟨y, hy, hl⟩ := hreal (-t⁻¹) (by rw [abs_neg, abs_inv]; exact hbig _ (abs_pos.2 h0) ht)
      rw [← iv_real] at hl
      refine ⟨-y⁻¹, ?_⟩
      rw [← iv_real]
      exact ((iv_deriv (by exact_mod_cast hy)).continuousAt.tendsto.comp hl).comp
        (iv_lim (by exact_mod_cast h0))
  have hcl : ∀ z : ℂ, 0 ≤ z.im → z ∈ closure H := fun z hz => by
    show z ∈ closure QuantumZipper.H
    rw [InteractingSLE.closure_H]; exact hz
  have hlim' : ∀ z ∈ ball ((0 : ℝ) : ℂ) r ∩ {z | 0 ≤ z.im}, ∃ y, Tendsto g (𝓝[H] z) (𝓝 y) := fun z hz => by
    rcases eq_or_lt_of_le (show 0 ≤ z.im from hz.2) with h1 | h1
    · have h2 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h1.symm)
      have h3 := hz.1
      rw [mem_ball, Complex.ofReal_zero, dist_zero_right, h2, Complex.norm_real] at h3
      obtain ⟨y, hy⟩ := hlim z.re h3
      exact ⟨y, by rwa [h2]⟩
    · exact ⟨_, hgd.continuousOn z h1⟩
  set G : ℂ → ℂ := extendFrom H g with hG
  have hGc : ContinuousOn G (ball ((0 : ℝ) : ℂ) r ∩ {z | 0 ≤ z.im}) :=
    continuousOn_extendFrom (fun z hz => hcl z hz.2) hlim'
  have hGg : EqOn G g H := fun z hz => extendFrom_eq (subset_closure hz) (hgd.continuousOn z hz)
  have hGr : ∀ z ∈ ball ((0 : ℝ) : ℂ) r, z.im = 0 → (G z).im = 0 := fun z hz h1 => by
    have h2 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h1)
    have h3 := hz
    rw [mem_ball, Complex.ofReal_zero, dist_zero_right, h2, Complex.norm_real] at h3
    obtain ⟨y, hy⟩ := hlim z.re h3
    rw [h2, hG, extendFrom_eq (hcl _ (by simp)) hy, Complex.ofReal_im]
  obtain ⟨F, h1, h2, -⟩ := N4_1.reflection_conj G 0 r hr0 hGc
    ((hgd.congr hGg).mono fun z hz => hz.2) hGr
  have h3 : EqOn F g (ball ((0 : ℝ) : ℂ) r ∩ H) := fun z hz =>
    (h2 z hz.1 (le_of_lt hz.2)).trans (hGg hz.2)
  obtain ⟨δ, hδ, n, hn⟩ := N4_6BoundaryTurn.local_boundary_turn hL hr0 h1 h3
    (fun z hz h0 => by rw [h2 z hz h0.ge]; exact hGr z hz h0)
    (fun z hz => by rw [h3 hz]; exact hgm hz.2) ((hgi.mono inter_subset_right).congr h3.symm)
  have h4 := hn 0 (mem_ball_self hδ)
  set c : ℝ := (n : ℝ) * (2 * Real.pi) with hc
  have h5 : ∀ᶠ w in 𝓝[H] ((0 : ℝ) : ℂ), |a' w| < |c| + 1 :=
    h4.abs.eventually (gt_mem_nhds (lt_add_one _))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h5
  obtain ⟨ε, hε, h6⟩ := h5
  refine ⟨ε⁻¹, |c| + 1 + 4 * Real.pi, fun z hz hzR => ?_⟩
  have h7 := h6 (y := iv z) (by
    rw [Complex.ofReal_zero, dist_zero_right, iv_norm]
    exact inv_lt_of_inv_lt₀ hε hzR) (iv_H hz)
  simp only [ha', iv_iv] at h7
  have e1 := Complex.abs_arg_le_pi (f z)
  have e2 := Complex.abs_arg_le_pi (iv z)
  rw [abs_le] at e1 e2 ⊢
  rw [abs_lt] at h7
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h7.1, h7.2]

end IGBlueprint.Lib.N11_1FinCap
