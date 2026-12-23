import Mathlib

/-! # Node 11.1, `Conv`: continuous branches of the argument along converging families -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Uniformity

namespace IGBlueprint.Lib.N11_1Rep

/-! ### Locally uniform convergence as convergence of values at converging points -/

theorem cc_of {ι α β : Type*} [TopologicalSpace α] [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι}
    {s : Set α} (h : TendstoLocallyUniformlyOn F f p s) (hf : ContinuousOn f s) {x : α} (hx : x ∈ s) :
    Tendsto (fun y : ι × α => F y.1 y.2) (p ×ˢ 𝓝[s] x) (𝓝 (f x)) := by
  have h1 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h x hx
  have h2 : Tendsto (fun y : ι × α => f y.2) (p ×ˢ 𝓝[s] x) (𝓝 (f x)) := (hf x hx).tendsto.comp tendsto_snd
  exact h2.congr_uniformity h1

theorem of_cc {ι α β : Type*} [TopologicalSpace α] [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι}
    {s : Set α} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, Tendsto (fun y : ι × α => F y.1 y.2) (p ×ˢ 𝓝[s] x) (𝓝 (f x))) : TendstoLocallyUniformlyOn F f p s := by
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx => ?_
  have h2 : Tendsto (fun y : ι × α => f y.2) (p ×ˢ 𝓝[s] x) (𝓝 (f x)) := (hf x hx).tendsto.comp tendsto_snd
  exact (h2.prodMk_nhds (h x hx)).mono_right (nhds_le_uniformity _)

/-! ### Branches -/

/-- A continuous real function whose cosine is positive stays in one period. -/
theorem band {X : Type*} [TopologicalSpace X] {J : Set X} (hJ : IsPreconnected J) {g : X → ℝ} (hg : ContinuousOn g J)
    (hc : ∀ s ∈ J, 0 < Real.cos (g s)) {a : X} (ha : a ∈ J) (h0 : |g a| < Real.pi / 2) :
    ∀ s ∈ J, |g s| < Real.pi / 2 := by
  intro s hs
  by_contra hn
  rcases le_abs'.1 (not_lt.1 hn) with h | h
  · obtain ⟨t, ht, e⟩ := hJ.intermediate_value hs ha hg ⟨h, (abs_lt.1 h0).1.le⟩
    have := hc t ht
    rw [e, Real.cos_neg, Real.cos_pi_div_two] at this
    exact lt_irrefl _ this
  · obtain ⟨t, ht, e⟩ := hJ.intermediate_value ha hs hg ⟨(abs_lt.1 h0).2.le, h⟩
    have := hc t ht
    rw [e, Real.cos_pi_div_two] at this
    exact lt_irrefl _ this

theorem exists_period (x : ℝ) (h : 0 < Real.cos x) : ∃ n : ℤ, |x - n * (2 * Real.pi)| < Real.pi / 2 := by
  refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
  set n := toIocDiv Real.two_pi_pos (-Real.pi) x
  have h1 : x - n * (2 * Real.pi) ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    have := sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (-Real.pi) x
    rwa [zsmul_eq_mul] at this
  have h2 : 0 < Real.cos (x - n * (2 * Real.pi)) := by rwa [Real.cos_sub_int_mul_two_pi]
  by_contra hn
  rcases le_abs'.1 (not_lt.1 hn) with h3 | h3
  · rw [← Real.cos_neg] at h2
    exact absurd h2 (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h1.1])))
  · exact absurd h2 (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le h3 (by linarith [h1.2])))

/-- A continuous angle converges when its point on the circle converges. -/
theorem angle_lim {X : Type*} [TopologicalSpace X] {F : Filter X} [F.NeBot] {g : X → ℝ} {w : ℂ} (hw : ‖w‖ = 1)
    (hc : ∀ S ∈ F, ∃ J ∈ F, J ⊆ S ∧ IsPreconnected J ∧ ContinuousOn g J)
    (h : Tendsto (fun s => Complex.exp (g s * Complex.I)) F (𝓝 w)) :
    ∃ x : ℝ, Tendsto g F (𝓝 x) ∧ Complex.exp (x * Complex.I) = w := by
  set ψ := w.arg with hψ
  have hwe : w = Complex.exp (ψ * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, hw]
    simp [hψ]
  have h1 : Tendsto (fun s => Complex.exp (((g s - ψ : ℝ) : ℂ) * Complex.I)) F (𝓝 1) := by
    have h2 := h.div_const w
    rw [div_self (norm_pos_iff.1 (by rw [hw]; exact one_pos))] at h2
    refine h2.congr fun s => ?_
    rw [hwe, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hre : ∀ x : ℝ, (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x := Complex.exp_ofReal_mul_I_re
  have h3 : ∀ᶠ s in F, 0 < Real.cos (g s - ψ) := by
    have h4 := (Complex.continuous_re.tendsto _).comp h1
    rw [Complex.one_re] at h4
    filter_upwards [h4.eventually (lt_mem_nhds one_pos)] with s hs
    simpa only [Function.comp, hre] using hs
  obtain ⟨J, hJF, hJS, hJp, hJc⟩ := hc _ h3
  obtain ⟨a, ha⟩ := F.nonempty_of_mem hJF
  obtain ⟨n, hn⟩ := exists_period _ (hJS ha)
  have h5 := band hJp (g := fun s => g s - ψ - n * (2 * Real.pi)) ((hJc.sub continuousOn_const).sub continuousOn_const)
    (fun s hs => by rw [Real.cos_sub_int_mul_two_pi]; exact hJS hs) ha hn
  have hp := Real.pi_pos
  have h6 : Tendsto (fun s => g s - ψ - n * (2 * Real.pi)) F (𝓝 0) := by
    have h7 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h1
    rw [Complex.arg_one] at h7
    refine h7.congr' ?_
    filter_upwards [hJF] with s hs
    have h8 := abs_lt.1 (h5 s hs)
    have e : Complex.exp (((g s - ψ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((g s - ψ - n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
      have := Complex.exp_periodic.sub_int_mul_eq (x := ((g s - ψ : ℝ) : ℂ) * Complex.I) n
      rw [← this]
      congr 1; push_cast; ring
    show (Complex.exp _).arg = _
    rw [e, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [h8.1, h8.2]
  refine ⟨ψ + n * (2 * Real.pi), ?_, ?_⟩
  · have := h6.add_const (ψ + n * (2 * Real.pi))
    rw [zero_add] at this
    exact this.congr fun s => by ring
  · rw [hwe]
    have := Complex.exp_periodic.int_mul n (ψ * Complex.I)
    rw [← this]
    congr 1; push_cast; ring

/-- A continuous logarithm of a function near `1` which vanishes at one point is the principal one. -/
theorem log_unique {X : Type*} [TopologicalSpace X] {J : Set X} (hJ : IsPreconnected J) {q : X → ℂ} (hq : ContinuousOn q J)
    (h1 : ∀ s ∈ J, 0 < (Complex.exp (q s)).re) {a : X} (ha : a ∈ J) (h0 : q a = 0) :
    ∀ s ∈ J, q s = Complex.log (Complex.exp (q s)) := by
  intro s hs
  have h2 := band hJ (g := fun s => (q s).im) (Complex.continuous_im.comp_continuousOn hq) (fun t ht => by
    have := h1 t ht
    rw [Complex.exp_re] at this
    exact pos_of_mul_pos_right this (Real.exp_pos _).le) ha (by
    show |(q a).im| < _
    rw [h0, Complex.zero_im, abs_zero]; exact Real.pi_div_two_pos) s hs
  have hp := Real.pi_pos
  have h3 := abs_lt.1 h2
  exact (Complex.log_exp (by linarith [h3.1]) (by linarith [h3.2])).symm

end IGBlueprint.Lib.N11_1Rep
