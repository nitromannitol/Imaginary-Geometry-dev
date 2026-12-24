import IGBlueprint.Lib.N78_MuaHul
import IGBlueprint.Lib.N78_MhdDef

/-!
# Node 78.1: the side chart above a lift

`ze M w = exp (-(π/M) i (w - M))` maps the strip `0 < re < M` onto the half plane: the outer edge goes to the positive reals, the bank to the negative ones, and the
upper end to infinity; `om M` is its inverse. `side_chart`: a compact connected set `E` in the closed strip, which meets the bank and has no point of the outer edge
above the height `y₀`, has a side chart for the component which reaches the outer edge above `y₀`. The chart is `om ∘ h` with the chart `h` of `hull_chart`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint
open IGBlueprint.E3 (SideChart)
open QuantumZipper.K3 (IsConformalOnto)

variable {M : ℝ}

/-- The strip onto the half plane. -/
def ze (M : ℝ) (w : ℂ) : ℂ := Complex.exp (-(((π / M : ℝ) : ℂ) * Complex.I * (w - M)))

/-- The half plane onto the strip. -/
def om (M : ℝ) (z : ℂ) : ℂ := M + ((M / π : ℝ) : ℂ) * Complex.I * Complex.log z

theorem ze_cont (M : ℝ) : Continuous (ze M) := by unfold ze; fun_prop

theorem ze_arg (hM : 0 < M) (w : ℂ) : -(((π / M : ℝ) : ℂ) * Complex.I * (w - M)) = ((π / M * w.im : ℝ) : ℂ) + ((π * (1 - w.re / M) : ℝ) : ℂ) * Complex.I := by
  have : M ≠ 0 := hM.ne'
  apply Complex.ext <;> simp
  field_simp; ring

theorem ze_eq (hM : 0 < M) (w : ℂ) : ze M w = ((Real.exp (π / M * w.im) : ℝ) : ℂ) * cis (π * (1 - w.re / M)) := by
  unfold ze cis
  rw [ze_arg hM, Complex.exp_add, Complex.ofReal_exp]

theorem ze_im (hM : 0 < M) (w : ℂ) : (ze M w).im = Real.exp (π / M * w.im) * Real.sin (π * (1 - w.re / M)) := by
  rw [ze_eq hM]; unfold cis
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem ze_mem (hM : 0 < M) {w : ℂ} (h : w.re ∈ Ioo 0 M) : ze M w ∈ H := by
  show 0 < (ze M w).im
  rw [ze_im hM]
  have h1 : w.re / M < 1 := (div_lt_one hM).2 h.2
  have h2 : 0 < w.re / M := div_pos h.1 hM
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos]))

theorem ze_edge (hM : 0 < M) (y : ℝ) : ze M ((M : ℂ) + y * Complex.I) = ((Real.exp (π / M * y) : ℝ) : ℂ) := by
  rw [ze_eq hM]
  have h1 : ((M : ℂ) + y * Complex.I).re = M := by simp
  have h2 : ((M : ℂ) + y * Complex.I).im = y := by simp
  rw [h1, h2, div_self hM.ne']
  simp [cis]

theorem ze_base (hM : 0 < M) {w : ℂ} (h : w.re = 0) : (ze M w).im = 0 := by rw [ze_im hM, h]; simp

theorem ze_base_re (hM : 0 < M) {w : ℂ} (h : w.re = 0) : (ze M w).re < 0 := by
  rw [ze_eq hM, h]; unfold cis
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp [Real.exp_pos]

/-- `om` is the inverse on the closed strip without the bank. -/
theorem om_ze (hM : 0 < M) {w : ℂ} (h : w.re ∈ Ioc 0 M) : om M (ze M w) = w := by
  unfold om ze
  have hM' : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : w.re / M ≤ 1 := (div_le_one hM).2 h.2
  have h2 : 0 < w.re / M := div_pos h.1 hM
  have hi : (-(((π / M : ℝ) : ℂ) * Complex.I * (w - M))).im = π * (1 - w.re / M) := by rw [ze_arg hM]; simp
  rw [Complex.log_exp (by rw [hi]; nlinarith [Real.pi_pos]) (by rw [hi]; nlinarith [Real.pi_pos])]
  push_cast
  field_simp
  linear_combination (-(w - M)) * Complex.I_sq

theorem ze_om (hM : 0 < M) {z : ℂ} (hz : z ≠ 0) : ze M (om M z) = z := by
  unfold om ze
  have hM' : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have : -(((π / M : ℝ) : ℂ) * Complex.I * (M + ((M / π : ℝ) : ℂ) * Complex.I * Complex.log z - M)) = Complex.log z := by
    push_cast
    field_simp
    linear_combination (-Complex.log z) * Complex.I_sq
  rw [this, Complex.exp_log hz]

theorem om_re (z : ℂ) (M : ℝ) : (om M z).re = M - M / π * z.arg := by
  unfold om
  simp [Complex.log_im]; ring

theorem H_ne {z : ℂ} (hz : z ∈ H) : z ≠ 0 := by
  rintro rfl; exact absurd (show (0 : ℝ) < (0 : ℂ).im from hz) (by simp)

theorem H_slit {z : ℂ} (hz : z ∈ H) : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inr (ne_of_gt hz))

theorem om_mem (hM : 0 < M) {z : ℂ} (hz : z ∈ H) : (om M z).re ∈ Ioo 0 M := by
  rw [om_re]
  have h0 : 0 < z.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (le_of_lt hz)) fun h => ?_
    exact (ne_of_gt (show 0 < z.im from hz)) (Complex.arg_eq_zero_iff.1 h.symm).2
  have h1 : z.arg < π := Complex.arg_lt_pi_iff.2 (.inr (ne_of_gt hz))
  have h2 : M / π * z.arg < M := by rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]; exact mul_lt_mul_of_pos_left h1 hM
  have h3 : 0 < M / π * z.arg := by have := Real.pi_pos; positivity
  exact ⟨by linarith, by linarith⟩

theorem om_deriv {z : ℂ} (hz : z ∈ Complex.slitPlane) : HasDerivAt (om M) (((M / π : ℝ) : ℂ) * Complex.I * z⁻¹) z := by
  unfold om
  exact ((Complex.hasDerivAt_log hz).const_mul _).const_add _

theorem om_edge (_hM : 0 < M) {p : ℝ} (hp : 0 < p) : om M p = (M : ℂ) + ((M / π * Real.log p : ℝ) : ℂ) * Complex.I := by
  unfold om
  rw [← Complex.ofReal_log hp.le]; push_cast; ring

/-- The image of a component. -/
theorem comp_om (hM : 0 < M) {F : Set ℂ} (hF : ∀ w ∈ F, w.re ∈ Icc 0 M) {w₀ : ℂ} (hw₀ : w₀.re ∈ Ioo 0 M) (hw₀' : w₀ ∉ F) :
    om M '' connectedComponentIn (H \ ze M '' F) (ze M w₀) = connectedComponentIn ({w : ℂ | w.re ∈ Ioo 0 M} \ F) w₀ := by
  have a1 : ∀ w : ℂ, w.re ∈ Ioo 0 M → w ∉ F → ze M w ∈ H \ ze M '' F := fun w hw hwF => by
    refine ⟨ze_mem hM hw, ?_⟩
    rintro ⟨u, hu, e⟩
    have hur : u.re ≠ 0 := fun h0 => by
      have h1 : 0 < (ze M w).im := ze_mem hM hw
      rw [← e, ze_base hM h0] at h1; exact lt_irrefl _ h1
    have hu' := hF u hu
    have h2 := om_ze hM (w := u) ⟨lt_of_le_of_ne hu'.1 hur.symm, hu'.2⟩
    rw [e, om_ze hM (Ioo_subset_Ioc_self hw)] at h2
    exact hwF (h2 ▸ hu)
  have a2 : ∀ z ∈ H \ ze M '' F, om M z ∈ {w : ℂ | w.re ∈ Ioo 0 M} \ F := fun z hz => ⟨om_mem hM hz.1, fun h => hz.2 ⟨_, h, ze_om hM (H_ne hz.1)⟩⟩
  have omc : ContinuousOn (om M) H := fun z hz => (om_deriv (H_slit hz)).continuousAt.continuousWithinAt
  apply Subset.antisymm
  · have h1 : IsPreconnected (om M '' connectedComponentIn (H \ ze M '' F) (ze M w₀)) :=
      isPreconnected_connectedComponentIn.image _ (omc.mono ((connectedComponentIn_subset _ _).trans sdiff_subset))
    refine h1.subset_connectedComponentIn ⟨_, mem_connectedComponentIn (a1 w₀ hw₀ hw₀'), om_ze hM (Ioo_subset_Ioc_self hw₀)⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact a2 z (connectedComponentIn_subset _ _ hz)
  · intro w hw
    have hw' := connectedComponentIn_subset _ _ hw
    have h1 : IsPreconnected (ze M '' connectedComponentIn ({w : ℂ | w.re ∈ Ioo 0 M} \ F) w₀) :=
      isPreconnected_connectedComponentIn.image _ (ze_cont M).continuousOn
    have h2 := h1.subset_connectedComponentIn ⟨w₀, mem_connectedComponentIn ⟨hw₀, hw₀'⟩, rfl⟩ (by
      rintro _ ⟨u, hu, rfl⟩
      have hu' := connectedComponentIn_subset _ _ hu
      exact a1 u hu'.1 hu'.2)
    exact ⟨_, h2 ⟨w, hw, rfl⟩, om_ze hM (Ioo_subset_Ioc_self hw'.1)⟩

/-- The records of `h` which are used beside the side chart. -/
structure Hul (Γ : Set ℂ) (p₀ : ℝ) (w₀ : ℂ) (h : ℂ → ℂ) : Prop where
  onto : IsConformalOnto h H (connectedComponentIn (H \ Γ) w₀)
  inf : Tendsto h (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ)
  beyond : ∀ p ξ ξ' : ℝ, p₀ < p → Tendsto h (𝓝[H] (ξ : ℂ)) (𝓝 (p : ℂ)) → ξ ≤ ξ' → ∃ p', p ≤ p' ∧ Tendsto h (𝓝[H] (ξ' : ℂ)) (𝓝 (p' : ℂ))

/-- **The side chart.** -/
theorem side_chart {I : AnnularCut} (hM : 0 < I.modulus) {E : Curve} (hc : IsCompact (pt ⁻¹' E.trace)) (hcon : IsPreconnected (pt ⁻¹' E.trace))
    (hF : ∀ w : ℂ, pt w ∈ E.trace → w.re ∈ Icc 0 I.modulus) (hb : ∃ w : ℂ, pt w ∈ E.trace ∧ w.re = 0) {y₀ y₁ : ℝ}
    (h0 : ∀ w : ℂ, pt w ∈ E.trace → w.re = I.modulus → w.im ≤ y₀) {w₀ : ℂ} (hw₀ : w₀.re ∈ Ioo 0 I.modulus) (hw₀' : pt w₀ ∉ E.trace) (hy : y₀ < y₁)
    (hcl : (I.modulus : ℂ) + y₁ * Complex.I ∈ closure (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) w₀)) :
    ∃ (h : ℂ → ℂ) (α : ℂ → ℝ), SideChart I E w₀ (fun z => om I.modulus (h z)) α ∧
      Hul (ze I.modulus '' (pt ⁻¹' E.trace)) (Real.exp (π / I.modulus * y₀)) (ze I.modulus w₀) h := by
  set M := I.modulus with hMdef
  set F : Set ℂ := pt ⁻¹' E.trace with hFdef
  set Γ := ze M '' F with hΓ
  have hstrip : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 M} := rfl
  have mono : ∀ {a b : ℝ}, Real.exp (π / M * a) < Real.exp (π / M * b) ↔ a < b := fun {a b} => by
    rw [Real.exp_lt_exp]; exact mul_lt_mul_iff_right₀ (div_pos Real.pi_pos hM)
  -- real positive points of `Γ`
  have real : ∀ p : ℝ, 0 < p → (p : ℂ) ∈ Γ → pt ((M : ℂ) + ((M / π * Real.log p : ℝ) : ℂ) * Complex.I) ∈ E.trace := by
    rintro p hp ⟨u, hu, e⟩
    have hu' := hF u hu
    rcases eq_or_lt_of_le hu'.1 with h1 | h1
    · exfalso
      have h2 := ze_base_re hM h1.symm
      rw [e, Complex.ofReal_re] at h2
      exact lt_asymm hp h2
    · have h2 := om_ze hM (w := u) ⟨h1, hu'.2⟩
      rw [e, om_edge hM hp] at h2
      rw [h2]; exact hu
  have logexp : ∀ y : ℝ, M / π * Real.log (Real.exp (π / M * y)) = y := fun y => by
    rw [Real.log_exp]; have := Real.pi_ne_zero; field_simp
  have h0' : ∀ p : ℝ, Real.exp (π / M * y₀) < p → (p : ℂ) ∉ Γ := fun p hp hpΓ => by
    have hp0 : 0 < p := (Real.exp_pos _).trans hp
    have h1 := h0 _ (real p hp0 hpΓ) (by simp)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] at h1
    have h2 := (Real.log_lt_log (Real.exp_pos _) hp)
    have h3 : M / π * Real.log (Real.exp (π / M * y₀)) < M / π * Real.log p := mul_lt_mul_of_pos_left h2 (div_pos hM Real.pi_pos)
    rw [logexp] at h3; linarith
  have hcon' : IsPreconnected (Γ ∪ {z : ℂ | z.im ≤ 0}) := by
    obtain ⟨u, hu, hu0⟩ := hb
    exact (hcon.image _ (ze_cont M).continuousOn).union (ze M u) ⟨u, hu, rfl⟩ (ze_base hM hu0).le InteractingSLE.isPreconnected_lowerHalf
  have hcomp := comp_om hM (F := F) (fun w hw => hF w hw) hw₀ hw₀'
  have hcl' : ((Real.exp (π / M * y₁) : ℝ) : ℂ) ∈ closure (connectedComponentIn (H \ Γ) (ze M w₀)) := by
    rw [← ze_edge hM]
    refine (closure_mono ?_) (image_closure_subset_closure_image (ze_cont M) (mem_image_of_mem _ hcl))
    rw [hstrip, ← hcomp]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [ze_om hM (H_ne (connectedComponentIn_subset _ _ hz).1)]; exact hz
  obtain ⟨h, θ, h1, h2, h3, h4, h5, h6⟩ := hull_chart (hc.image (ze_cont M)) hcon' h0' (mono.2 hy) hcl'
  have hmH : ∀ z ∈ H, h z ∈ H := fun z hz => (connectedComponentIn_subset _ _ (h1.image_eq ▸ mem_image_of_mem h hz : h z ∈ connectedComponentIn (H \ Γ) (ze M w₀))).1
  have hcoef : ((M / π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos hM Real.pi_pos).ne'
  have hder : ∀ z ∈ H, HasDerivAt (fun z => om M (h z)) (((M / π : ℝ) : ℂ) * Complex.I * (h z)⁻¹ * deriv h z) z := fun z hz =>
    (om_deriv (H_slit (hmH z hz))).comp z (h1.diffOn.differentiableAt (H_open'.mem_nhds hz)).hasDerivAt
  have omi : InjOn (om M) H := fun a ha b hb e => by rw [← ze_om hM (H_ne ha), e, ze_om hM (H_ne hb)]
  have edge : ∀ ξ y : ℝ, pt ((M : ℂ) + y * Complex.I) ∉ E.trace → Tendsto (fun z => om M (h z)) (𝓝[H] (ξ : ℂ)) (𝓝 ((M : ℂ) + y * Complex.I)) →
      Tendsto (fun z => θ z + π / 2 - (h z).arg) (𝓝[H] (ξ : ℂ)) (𝓝 (π / 2)) := by
    intro ξ y hy1 hy2
    have e1 : Tendsto h (𝓝[H] (ξ : ℂ)) (𝓝 ((Real.exp (π / M * y) : ℝ) : ℂ)) := by
      rw [← ze_edge hM]
      exact (((ze_cont M).tendsto _).comp hy2).congr' (eventually_mem_nhdsWithin.mono fun z hz => ze_om hM (H_ne (hmH z hz)))
    have e2 : ((Real.exp (π / M * y) : ℝ) : ℂ) ∉ Γ := fun h => by
      have := real _ (Real.exp_pos _) h
      rw [logexp] at this; exact hy1 this
    have e3 : Tendsto (fun z => (h z).arg) (𝓝[H] (ξ : ℂ)) (𝓝 0) := by
      have := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 (Real.exp_pos (π / M * y)))).tendsto.comp e1
      rwa [Complex.arg_ofReal_of_nonneg (Real.exp_pos _).le] at this
    simpa using ((h4 ξ _ e2 e1).2.add_const (π / 2)).sub e3
  refine ⟨h, fun z => θ z + π / 2 - (h z).arg, ⟨⟨H_open', fun z hz => (hder z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, edge⟩, ⟨h1, h2, h6⟩⟩
  · exact fun a ha b hb e => h1.injOn ha hb (omi (hmH a ha) (hmH b hb) e)
  · rw [hstrip, ← hcomp, ← h1.image_eq, image_image]; rfl
  · intro z hz
    rw [(hder z hz).deriv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hcoef Complex.I_ne_zero) (inv_ne_zero (H_ne (hmH z hz)))) (h1.deriv_ne z hz)
  · rw [← Metric.cobounded_eq_cocompact] at h2 ⊢
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    have k1 : Tendsto (fun z => M / π * Real.log ‖h z‖ - M) (Bornology.cobounded ℂ ⊓ 𝓟 H) atTop :=
      tendsto_atTop_add_const_right _ _ ((Real.tendsto_log_atTop.comp (tendsto_norm_atTop_iff_cobounded.2 h2)).const_mul_atTop (div_pos hM Real.pi_pos))
    refine tendsto_atTop_mono (fun z => ?_) k1
    have k2 : (om M (h z)).im = M / π * Real.log ‖h z‖ := by unfold om; simp [Complex.log_re]
    have := Complex.abs_im_le_norm (om M (h z))
    rw [k2] at this
    linarith [le_abs_self (M / π * Real.log ‖h z‖)]
  · refine (h3.1.add continuousOn_const).sub fun z hz => ?_
    exact (Complex.continuousAt_arg (H_slit (hmH z hz))).comp_continuousWithinAt (h1.diffOn.continuousOn z hz)
  · intro z hz
    rw [(hder z hz).deriv]
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hcoef Complex.I_ne_zero) (inv_ne_zero (H_ne (hmH z hz)))) (h1.deriv_ne z hz), ?_⟩
    obtain ⟨-, k1⟩ := h3.2 z hz
    have k0 : (0 : ℝ) < M / π := div_pos hM Real.pi_pos
    have hn : ((‖h z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (H_ne (hmH z hz)))
    have k2 : (h z)⁻¹ = ((‖h z‖⁻¹ : ℝ) : ℂ) * Complex.exp (-((h z).arg * Complex.I)) := by
      rw [Complex.exp_neg, Complex.ofReal_inv, ← mul_inv, Complex.norm_mul_exp_arg_mul_I]
    have k3 : cis (θ z + π / 2 - (h z).arg) = cis (θ z) * Complex.I * Complex.exp (-((h z).arg * Complex.I)) := by
      unfold cis
      rw [show ((θ z + π / 2 - (h z).arg : ℝ) : ℂ) * Complex.I = (θ z : ℂ) * Complex.I + (π / 2 * Complex.I) + -((h z).arg * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have k4 : ‖((M / π : ℝ) : ℂ) * Complex.I * (h z)⁻¹ * deriv h z‖ = M / π * ‖h z‖⁻¹ * ‖deriv h z‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos k0]
    rw [k4, k3, k2]
    calc _ = ((M / π : ℝ) : ℂ) * Complex.I * (((‖h z‖⁻¹ : ℝ) : ℂ) * Complex.exp (-((h z).arg * Complex.I))) * ((‖deriv h z‖ : ℂ) * cis (θ z)) := by rw [← k1]
      _ = _ := by push_cast; ring
  · obtain ⟨ξ, hξ⟩ := h5 _ (mono.2 hy)
    refine ⟨ξ, y₁, fun h => absurd (h0 _ h (by rw [hMdef]; simp)) (not_le.2 (by simpa using hy)), ?_⟩
    have k1 : (((Real.exp (π / M * y₁) : ℝ) : ℂ)) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 (Real.exp_pos _)
    have := (om_deriv (M := M) k1).continuousAt.tendsto.comp hξ
    rwa [om_edge hM (Real.exp_pos _), logexp] at this

end IGBlueprint.Lib.N78_Mua
