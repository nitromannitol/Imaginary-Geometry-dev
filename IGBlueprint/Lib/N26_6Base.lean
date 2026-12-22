import IGBlueprint.Lib.N26_2Calc
import IGBlueprint.S24WindowData

/-!
# Node 26.6, first part: the reduction and the transverse profile

* Reduction. By the weak reflection of 26.2 (`removable_of_weak_chart`), `oddAcross r f`
  follows once `∫ Δψ · oddExt f = 0` for every smooth odd test `ψ` in `B(0, r)`
  (`n26_6_of_odd`, through the smooth form `weak_of_odd_smooth` of `weak_of_odd`).
* The profile. For a bump `β` in `(1/2, 1)` with `∫ β = 1` put `B(t) = ∫₀ᵗ s β(s) ds`,
  `G = B / t²` and `θ(t) = ∫₀ᵗ G`. Then `θ` is `C²`, vanishes on `t ≤ 1/2`, and
  `2 θ' + t θ'' = β` (`two_Gp_add`). For `t ≥ 1`: `θ(t) = 1 - B(1)/t`, `t θ'(t) = B(1)/t`,
  `t² θ''(t) = -2 B(1)/t`, and `t θ'` and `t² θ''` are bounded. With `Θ_ε(z) = θ(Im z / ε)` the
  cutoff error of an odd test `ψ` then reads, to leading order, as the transverse test
  `∂_y ψ(x, 0) · ε⁻¹ β(Im z / ε)`. This is the dyadic test of `weakZero` at `ε = 2⁻ⁿ`.
* `bumpIn_spec`: the fixed bump of §24 exists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N26_6

open IGBlueprint IGBlueprint.Lib.N26_2

/-! ### Reduction to smooth odd tests -/

/-- For a single weak test, only its own antisymmetrization must
annihilate the odd reflection. -/
theorem weak_of_odd_smooth_single {r : ℝ} {F : ℂ → ℝ}
    (hF : LocallyIntegrableOn F (Metric.ball (0 : ℂ) r)) (hodd : ∀ z, F (conj z) = -F z)
    {φ : ℂ → ℝ} (hφ : φ ∈ QuantumZipper.zeroSpace (Metric.ball (0 : ℂ) r))
    (h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ - fun y => φ (conj y)) →
      HasCompactSupport (φ - fun y => φ (conj y)) → tsupport (φ - fun y => φ (conj y)) ⊆ Metric.ball (0 : ℂ) r →
      (∀ z, (φ - fun y => φ (conj y)) (conj z) = -(φ - fun y => φ (conj y)) z) →
      ∫ z, Δ (φ - fun y => φ (conj y)) z * F z = 0) :
    ∫ z, Δ φ z * F z = 0 := by
  obtain ⟨hφs, hc, hs⟩ := hφ
  have hφ2 : ContDiff ℝ 2 φ := hφs.of_le (by simp)
  have hφcs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => φ (conj y)) :=
    hφs.comp Complex.conjCLE.contDiff
  have hφc : ContDiff ℝ 2 (fun y => φ (conj y)) := hφ2.comp Complex.conjCLE.contDiff
  have hcc : HasCompactSupport (fun y => φ (conj y)) :=
    hc.comp_homeomorph Complex.conjLIE.toHomeomorph
  have hev : ∀ z, z ∉ Metric.ball (0 : ℂ) r → φ =ᶠ[𝓝 z] 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 fun h' => hz (hs h')
  have hevc : ∀ z, z ∉ Metric.ball (0 : ℂ) r → (fun y => φ (conj y)) =ᶠ[𝓝 z] 0 := by
    intro z hz
    have h1 : conj z ∉ Metric.ball (0 : ℂ) r := fun h' => hz (by
      have := star_mem_ball h'
      rwa [show star (conj z) = z from Complex.conj_conj z] at this)
    exact (Complex.continuous_conj.tendsto z).eventually (hev _ h1)
  have hsc : tsupport (fun y => φ (conj y)) ⊆ Metric.ball (0 : ℂ) r :=
    tsupport_subset_of_eventually hevc
  have hψs : tsupport (φ - fun y => φ (conj y)) ⊆ Metric.ball (0 : ℂ) r :=
    tsupport_subset_of_eventually fun z hz => by simpa using (hev z hz).sub (hevc z hz)
  have hψc : HasCompactSupport (φ - fun y => φ (conj y)) := by
    refine IsCompact.of_isClosed_subset (IsCompact.union hc hcc) (isClosed_tsupport _)
      (tsupport_subset_of_eventually fun z hz => ?_)
    have h1 : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h' => hz (Or.inl h')
    have h2 : (fun y => φ (conj y)) =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h' => hz (Or.inr h')
    simpa using h1.sub h2
  have hψo : ∀ z, (φ - fun y => φ (conj y)) (conj z) = -(φ - fun y => φ (conj y)) z := by
    intro z
    simp only [Pi.sub_apply, Complex.conj_conj]
    ring
  have h0 := h (hφs.sub hφcs) hψc hψs hψo
  have hlap : ∀ z, Δ (φ - fun y => φ (conj y)) z = Δ φ z - Δ (fun y => φ (conj y)) z :=
    fun z => hφ2.contDiffAt.laplacian_sub hφc.contDiffAt
  have h0' : ∫ z, (Δ φ z * F z - Δ (fun y => φ (conj y)) z * F z) = 0 :=
    (integral_congr_ae (Eventually.of_forall fun z => by
      show Δ φ z * F z - Δ (fun y => φ (conj y)) z * F z =
        Δ (φ - fun y => φ (conj y)) z * F z
      rw [hlap, sub_mul])).trans h0
  rw [integral_sub (integrable_lap_mul hF hφ2 hc hs) (integrable_lap_mul hF hφc hcc hsc),
    integral_lap_conj hodd hφ2] at h0'
  linarith

theorem weak_of_odd_smooth {r : ℝ} {F : ℂ → ℝ}
    (hF : LocallyIntegrableOn F (Metric.ball (0 : ℂ) r)) (hodd : ∀ z, F (conj z) = -F z)
    (h : ∀ ψ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : ℂ) r → (∀ z, ψ (conj z) = -ψ z) → ∫ z, Δ ψ z * F z = 0)
    {φ : ℂ → ℝ} (hφ : φ ∈ QuantumZipper.zeroSpace (Metric.ball (0 : ℂ) r)) :
    ∫ z, Δ φ z * F z = 0 :=
  weak_of_odd_smooth_single hF hodd hφ (fun h1 h2 h3 h4 => h _ h1 h2 h3 h4)

/-! ### The fixed bump -/

theorem bumpIn_spec : smoothReal (bumpIn (Ioo (1 / 2) 1)) ∧
    HasCompactSupport (bumpIn (Ioo (1 / 2) 1)) ∧ tsupport (bumpIn (Ioo (1 / 2) 1)) ⊆ Ioo (1 / 2) 1 ∧
    (∀ x, 0 ≤ bumpIn (Ioo (1 / 2) 1) x) ∧ (∫ x, bumpIn (Ioo (1 / 2) 1) x) = 1 := by
  let b : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  refine Classical.epsilon_spec (p := fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧
    tsupport f ⊆ Ioo (1 / 2) 1 ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1)
    ⟨b.normed volume, b.contDiff_normed (n := ⊤), b.hasCompactSupport_normed, ?_,
      b.nonneg_normed, b.integral_normed⟩
  rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc]
  intro x hx
  have h1 : (3 / 4 : ℝ) - b.rOut ≤ x := hx.1
  have h2 : x ≤ (3 / 4 : ℝ) + b.rOut := hx.2
  have h3 : b.rOut = 1 / 8 := rfl
  rw [h3] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-! ### The transverse profile -/

section Profile

variable {β : ℝ → ℝ}

/-- `B(t) = ∫₀ᵗ s β(s) ds`. -/
def Bm (β : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, s * β s

/-- `G(t) = B(t) / t²`, the derivative of the profile. -/
def Gp (β : ℝ → ℝ) (t : ℝ) : ℝ := Bm β t / t ^ 2

/-- `G'(t)`. -/
def Gd (β : ℝ → ℝ) (t : ℝ) : ℝ := β t / t - 2 * Bm β t / t ^ 3

/-- The profile `θ(t) = ∫₀ᵗ G`. -/
def th (β : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Gp β s

theorem β_zero_of_le (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {t : ℝ} (ht : t ≤ 1 / 2) :
    β t = 0 :=
  hs t fun h => by linarith [h.1]

theorem β_zero_of_ge (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {t : ℝ} (ht : 1 ≤ t) :
    β t = 0 :=
  hs t fun h => by linarith [h.2]

theorem Bm_zero (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {t : ℝ} (ht : t ≤ 1 / 2) :
    Bm β t = 0 := by
  unfold Bm
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
  intro s hs'
  have hs1 : s ≤ 1 / 2 := by
    rcases Set.mem_uIcc.1 hs' with h | h <;> linarith [h.1, h.2]
  show s * β s = 0
  rw [β_zero_of_le hs hs1, mul_zero]

theorem hasDerivAt_Bm (hc : Continuous β) (t : ℝ) : HasDerivAt (Bm β) (t * β t) t :=
  ((continuous_id.mul hc).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_Bm (hc : Continuous β) : Continuous (Bm β) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Bm hc t).continuousAt

theorem Bm_nonneg (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) (hn : ∀ t, 0 ≤ β t) (t : ℝ) :
    0 ≤ Bm β t := by
  by_cases ht : 0 ≤ t
  · exact intervalIntegral.integral_nonneg ht fun s hs' => mul_nonneg hs'.1 (hn s)
  · rw [Bm_zero hs (by linarith)]

theorem Bm_const (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {t : ℝ}
    (ht : 1 ≤ t) : Bm β t = Bm β 1 := by
  have hI : Continuous fun s : ℝ => s * β s := continuous_id.mul hc
  unfold Bm
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (hI.intervalIntegrable (μ := volume) 0 1) (hI.intervalIntegrable (μ := volume) 1 t)]
  have h0 : ∫ s in (1 : ℝ)..t, s * β s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro s hs'
    have hs1 : 1 ≤ s := by
      rcases Set.mem_uIcc.1 hs' with h | h <;> linarith [h.1, h.2]
    show s * β s = 0
    rw [β_zero_of_ge hs hs1, mul_zero]
  rw [h0, add_zero]

theorem Bm_le (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (hn : ∀ t, 0 ≤ β t) (t : ℝ) : Bm β t ≤ Bm β 1 := by
  rcases le_total 1 t with h | h
  · rw [Bm_const hc hs h]
  · rcases le_total 0 t with h0 | h0
    · have hI : Continuous fun s : ℝ => s * β s := continuous_id.mul hc
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hI.intervalIntegrable (μ := volume) 0 t) (hI.intervalIntegrable (μ := volume) t 1)
      have hnn : 0 ≤ ∫ s in t..1, s * β s :=
        intervalIntegral.integral_nonneg h fun s hs' => mul_nonneg (h0.trans hs'.1) (hn s)
      unfold Bm
      linarith
    · rw [Bm_zero hs (by linarith)]
      exact Bm_nonneg hs hn 1

theorem Gp_zero (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {t : ℝ} (ht : t ≤ 1 / 2) :
    Gp β t = 0 := by
  rw [Gp, Bm_zero hs ht, zero_div]

theorem Gd_zero (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {t : ℝ} (ht : t ≤ 1 / 2) :
    Gd β t = 0 := by
  rw [Gd, Bm_zero hs ht, β_zero_of_le hs ht]
  simp

theorem hasDerivAt_Gp (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) (t : ℝ) :
    HasDerivAt (Gp β) (Gd β t) t := by
  rcases lt_or_ge 0 t with h | h
  · have ht0 : t ≠ 0 := h.ne'
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    refine ((hasDerivAt_Bm hc t).div h2 (pow_ne_zero 2 ht0)).congr_deriv ?_
    rw [Gd]
    field_simp
  · have hloc : Gp β =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show t < 1 / 2 by linarith)] with s hs'
      exact Gp_zero hs (le_of_lt hs')
    rw [Gd_zero hs (by linarith)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc

theorem continuous_Gp (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) :
    Continuous (Gp β) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Gp hc hs t).continuousAt

theorem continuous_Gd (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) :
    Continuous (Gd β) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases lt_or_ge 0 t with h | h
  · exact (hc.continuousAt.div continuousAt_id h.ne').sub
      ((continuousAt_const.mul (continuous_Bm hc).continuousAt).div (continuousAt_id.pow 3)
        (pow_ne_zero 3 h.ne'))
  · have hloc : Gd β =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show t < 1 / 2 by linarith)] with s hs'
      exact Gd_zero hs hs'.le
    exact continuousAt_const.congr hloc.symm

theorem hasDerivAt_th (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) (t : ℝ) :
    HasDerivAt (th β) (Gp β t) t :=
  ((continuous_Gp hc hs).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem contDiff_th (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) :
    ContDiff ℝ 2 (th β) := by
  have hd : deriv (th β) = Gp β := funext fun t => (hasDerivAt_th hc hs t).deriv
  have hd2 : deriv (Gp β) = Gd β := funext fun t => (hasDerivAt_Gp hc hs t).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_th hc hs t).differentiableAt, by simp, ?_⟩
  rw [hd, contDiff_one_iff_deriv, hd2]
  exact ⟨fun t => (hasDerivAt_Gp hc hs t).differentiableAt, continuous_Gd hc hs⟩

theorem Gp_nonneg (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) (hn : ∀ t, 0 ≤ β t) (t : ℝ) :
    0 ≤ Gp β t :=
  div_nonneg (Bm_nonneg hs hn t) (sq_nonneg t)

/-- **The profile equation** `2 θ' + t θ'' = β`. -/
theorem two_Gp_add (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) (t : ℝ) :
    2 * Gp β t + t * Gd β t = β t := by
  rcases lt_or_ge 0 t with h | h
  · have ht0 : t ≠ 0 := h.ne'
    rw [Gp, Gd]
    field_simp
    ring
  · rw [Gp_zero hs (by linarith), Gd_zero hs (by linarith), β_zero_of_le hs (by linarith)]
    ring

theorem th_zero (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {t : ℝ} (ht : t ≤ 1 / 2) :
    th β t = 0 := by
  unfold th
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
  intro s hs'
  have hs1 : s ≤ 1 / 2 := by
    rcases Set.mem_uIcc.1 hs' with h | h <;> linarith [h.1, h.2]
  exact Gp_zero hs hs1

theorem th_large (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (hi : ∫ t, β t = 1) {T : ℝ} (hT : 1 ≤ T) : th β T = 1 - Bm β 1 / T := by
  have hT0 : T ≠ 0 := by positivity
  have hH : ∀ t, HasDerivAt (fun t => th β t + t * Gp β t) (β t) t := fun t => by
    refine ((hasDerivAt_th hc hs t).add ((hasDerivAt_id t).mul (hasDerivAt_Gp hc hs t))).congr_deriv ?_
    have e := two_Gp_add hs t
    simp only [id, one_mul]
    linarith
  have hint : ∫ t in (0 : ℝ)..T, β t = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t (ht : t ∉ Ioc (0 : ℝ) T) =>
        hs t fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩, hi]
  have hftc : ∫ t in (0 : ℝ)..T, β t = (th β T + T * Gp β T) - (th β 0 + 0 * Gp β 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH t) (hc.intervalIntegrable 0 T)
  have e : T * (Bm β 1 / T ^ 2) = Bm β 1 / T := by
    field_simp
  rw [hint, th_zero hs (t := 0) (by norm_num), zero_mul, add_zero, sub_zero, Gp, Bm_const hc hs hT, e]
    at hftc
  linarith

theorem th_nonneg (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) (hn : ∀ t, 0 ≤ β t) (t : ℝ) :
    0 ≤ th β t := by
  by_cases ht : 0 ≤ t
  · exact intervalIntegral.integral_nonneg ht fun s _ => Gp_nonneg hs hn s
  · rw [th_zero hs (by linarith)]

theorem th_le_one (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (hn : ∀ t, 0 ≤ β t) (hi : ∫ t, β t = 1) (t : ℝ) : th β t ≤ 1 := by
  have hm := Bm_nonneg hs hn 1
  rcases le_total 1 t with h | h
  · rw [th_large hc hs hi h]
    have : 0 ≤ Bm β 1 / t := div_nonneg hm (by linarith)
    linarith
  · have h1 := th_large hc hs hi (le_refl 1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_Gp hc hs).intervalIntegrable (μ := volume) 0 t)
      ((continuous_Gp hc hs).intervalIntegrable (μ := volume) t 1)
    have hnn : 0 ≤ ∫ s in t..1, Gp β s :=
      intervalIntegral.integral_nonneg h fun s _ => Gp_nonneg hs hn s
    unfold th at h1 ⊢
    rw [div_one] at h1
    linarith

/-- `t θ'(t)` is bounded. -/
theorem abs_mul_Gp_le (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (hn : ∀ t, 0 ≤ β t) (t : ℝ) : |t * Gp β t| ≤ 2 * Bm β 1 := by
  have hm := Bm_nonneg hs hn 1
  rcases le_or_gt t (1 / 2) with h | h
  · rw [Gp_zero hs h, mul_zero, abs_zero]
    linarith
  · have ht0 : t ≠ 0 := by positivity
    have e : t * Gp β t = Bm β t / t := by
      rw [Gp]
      field_simp
    rw [e, abs_of_nonneg (div_nonneg (Bm_nonneg hs hn t) (by linarith)), div_le_iff₀ (by linarith)]
    have := Bm_le hc hs hn t
    nlinarith

theorem exists_bound_mul (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |t * β t| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_id.mul hc).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (1 / 2 : ℝ) 1
  · have := hK t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [hs t fun h => ht ⟨h.1.le, h.2.le⟩, mul_zero, abs_zero]
    exact le_max_right _ _

/-- `t² θ''(t)` is bounded. -/
theorem abs_sq_mul_Gd_le (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (hn : ∀ t, 0 ≤ β t) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t, |t * β t| ≤ K) (t : ℝ) :
    |t ^ 2 * Gd β t| ≤ K + 4 * Bm β 1 := by
  have hm := Bm_nonneg hs hn 1
  rcases le_or_gt t (1 / 2) with h | h
  · rw [Gd_zero hs h, mul_zero, abs_zero]
    linarith
  · have ht0 : t ≠ 0 := by positivity
    have e : t ^ 2 * Gd β t = t * β t - 2 * (Bm β t / t) := by
      rw [Gd]
      field_simp
    have hB : Bm β t / t ≤ 2 * Bm β 1 := by
      rw [div_le_iff₀ (by linarith)]
      have := Bm_le hc hs hn t
      nlinarith
    have hB0 : 0 ≤ Bm β t / t := div_nonneg (Bm_nonneg hs hn t) (by linarith)
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (Bm β t / t))]
    linarith [hK t]

theorem mul_Gp_large (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {T : ℝ}
    (hT : 1 ≤ T) : T * Gp β T = Bm β 1 / T := by
  have hT0 : T ≠ 0 := by positivity
  rw [Gp, Bm_const hc hs hT]
  field_simp

theorem sq_mul_Gd_large (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {T : ℝ}
    (hT : 1 ≤ T) : T ^ 2 * Gd β T = -(2 * Bm β 1 / T) := by
  have hT0 : T ≠ 0 := by positivity
  rw [Gd, Bm_const hc hs hT, β_zero_of_ge hs hT]
  field_simp
  ring

theorem tendsto_th (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (hi : ∫ t, β t = 1) : Tendsto (th β) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := Bm β 1)).div_atTop tendsto_id)
  rw [sub_zero] at h
  exact h.congr' ((eventually_ge_atTop 1).mono fun t ht => (th_large hc hs hi ht).symm)

theorem tendsto_mul_Gp (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) :
    Tendsto (fun t => t * Gp β t) atTop (𝓝 0) :=
  ((tendsto_const_nhds (x := Bm β 1)).div_atTop tendsto_id).congr'
    ((eventually_ge_atTop 1).mono fun t ht => (mul_Gp_large hc hs ht).symm)

theorem tendsto_sq_mul_Gd (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) :
    Tendsto (fun t => t ^ 2 * Gd β t) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := 2 * Bm β 1)).div_atTop tendsto_id).neg
  rw [neg_zero] at h
  exact h.congr' ((eventually_ge_atTop 1).mono fun t ht => (sq_mul_Gd_large hc hs ht).symm)

end Profile

end IGBlueprint.Lib.N26_6
