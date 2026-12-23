import IGBlueprint.Lib.N50_2FinZTrn
import IGBlueprint.Lib.N34_5FinDriF

/-!
# Node 50.2, step `LastStep`: the side of a proper line and its turn

`up_iff`, `down_iff`: the turn is one above the line and zero below. `Trn.move`: the turn under a map close to the identity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {x y : ℝ} {z w ζ ζ' : ℂ} {f h : ℝ → ℂ} {n m : ℤ}

theorem stay {θ : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S) (hc : ContinuousOn θ S) {a b : ℝ} (h1 : ∀ t ∈ S, θ t ≠ a) (h2 : ∀ t ∈ S, θ t ≠ b)
    {t₀ : ℝ} (h0 : t₀ ∈ S) (h3 : θ t₀ ∈ Ioo a b) : ∀ t ∈ S, θ t ∈ Ioo a b := by
  intro t ht
  have ho := (hS.image θ hc).ordConnected
  constructor
  · by_contra h; push Not at h
    obtain ⟨s, hs, e⟩ := ho.out (mem_image_of_mem θ ht) (mem_image_of_mem θ h0) ⟨h, h3.1.le⟩
    exact h1 s hs e
  · by_contra h; push Not at h
    obtain ⟨s, hs, e⟩ := ho.out (mem_image_of_mem θ h0) (mem_image_of_mem θ ht) ⟨h3.2.le, h⟩
    exact h2 s hs e

theorem stay_left {θ : ℝ → ℝ} (hc : Continuous θ) (ha : ∀ t, ArgOf (θ t) (f t - ζ)) {S : Set ℝ} (hS : IsPreconnected S)
    (hr : ∀ t ∈ S, (f t - ζ).re < 0) {t₀ : ℝ} (h0 : t₀ ∈ S) (h3 : θ t₀ ∈ Ioo (π / 2) (3 * π / 2)) : ∀ t ∈ S, θ t ∈ Ioo (π / 2) (3 * π / 2) := by
  have hp := Real.pi_pos
  refine stay hS hc.continuousOn (fun t ht e => ?_) (fun t ht e => ?_) h0 h3
  · have := pin_neg (ha t) (hr t ht) (by rw [e]; constructor <;> linarith)
    rw [e] at this; exact lt_irrefl _ this.1
  · have := pin_neg (ha t) (hr t ht) (by rw [e]; constructor <;> linarith)
    rw [e] at this; exact lt_irrefl _ this.2

theorem exists_trn (hf : ProperLine f) (hζ : ζ ∉ range f) : ∃ n, Trn f ζ n := by
  have hp := Real.pi_pos
  have h0 : ∀ t, f t - ζ ≠ 0 := fun t e => hζ ⟨t, sub_eq_zero.1 e⟩
  obtain ⟨θ, hc, -, ha⟩ := N34_5Fin.exists_angle (ω := fun t => (f t - ζ) / (‖f t - ζ‖ : ℂ))
    ((hf.cont.sub continuous_const).div (Complex.continuous_ofReal.comp (hf.cont.sub continuous_const).norm) fun t =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 t)))
    fun t => by rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 t))]
  have hA : ∀ t, ArgOf (θ t) (f t - ζ) := fun t => ⟨h0 t, by
    rw [ha t, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 t)))]⟩
  obtain ⟨T, hT⟩ := eventually_atBot.1 (re_bot hf ζ)
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (θ T) 0
  let θ' : ℝ → ℝ := fun t => θ t + 2 * π * k
  have hc' : Continuous θ' := hc.add continuous_const
  have hA' : ∀ t, ArgOf (θ' t) (f t - ζ) := fun t => arg_turns k (hA t)
  have hT0 : θ' T ∈ Ico 0 (2 * π) := by
    have e : θ' T = θ T + k • (2 * π) := by show _ + _ = _; rw [zsmul_eq_mul]; ring
    rw [e]; simpa using hk
  have hTn : θ' T ≠ 0 := fun e => by
    have h1 := arg_re (hA' T)
    rw [e, Real.cos_zero, mul_one] at h1
    have := hT T le_rfl
    rw [h1] at this
    exact absurd (norm_nonneg _) (not_le.2 this)
  have hT1 := pin_neg (hA' T) (hT T le_rfl) ⟨lt_of_le_of_ne hT0.1 (Ne.symm hTn), hT0.2⟩
  have hbot : ∀ᶠ t in atBot, θ' t ∈ Ioo (π / 2) (3 * π / 2) := by
    filter_upwards [eventually_le_atBot T] with t ht
    exact stay_left hc' hA' isPreconnected_Iic hT (mem_Iic.2 le_rfl) hT1 t ht
  obtain ⟨R, hR⟩ := eventually_atTop.1 (re_top hf ζ)
  obtain ⟨j, hj, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (θ' R) (-π)
  have hj : θ' R + j * (2 * π) ∈ Ico (-π) (-π + 2 * π) := by simpa [zsmul_eq_mul] using hj
  have e1 : (2 * π * ((-j : ℤ) : ℝ)) = -(j * (2 * π)) := by push_cast; ring
  have hR0 : θ' R ≠ 2 * π * ((-j : ℤ) : ℝ) - π := fun e => by
    have h1 := arg_re (hA' R)
    have h2 : Real.cos (θ' R) = -1 := by
      rw [e, Real.cos_sub_pi, show 2 * π * ((-j : ℤ) : ℝ) = ((-j : ℤ) : ℝ) * (2 * π) by ring, Real.cos_int_mul_two_pi]
    have := hR R le_rfl
    rw [h1, h2] at this
    linarith [norm_nonneg (f R - ζ)]
  have hR1 := pin_pos (n := -j) (hA' R) (hR R le_rfl) ⟨lt_of_le_of_ne (by rw [e1]; linarith [hj.1]) (Ne.symm hR0), by rw [e1]; linarith [hj.2]⟩
  refine ⟨-j, θ', hc', hA', hbot, ?_⟩
  filter_upwards [eventually_ge_atTop R] with t ht
  refine stay isPreconnected_Ici hc'.continuousOn (fun s hs e => ?_) (fun s hs e => ?_) (mem_Ici.2 le_rfl) hR1 t ht
  · have := pin_pos (n := -j) (hA' s) (hR s hs) (by rw [e]; constructor <;> linarith)
    rw [e] at this; exact lt_irrefl _ this.1
  · have := pin_pos (n := -j) (hA' s) (hR s hs) (by rw [e]; constructor <;> linarith)
    rw [e] at this; exact lt_irrefl _ this.2

/-- **The turn does not change** if the lines correspond to each other on the right of the centre. -/
theorem Trn.move (hf : ProperLine f) (hh : ProperLine h) {r₀ s₀ : ℝ} (φ : Ici r₀ ≃o Ici s₀) (h1 : ∀ t ≤ r₀, (f t).re < ζ.re)
    (h2 : ∀ s ≤ s₀, (h s).re < ζ'.re) (h3 : ∀ t : Ici r₀, ‖(h (φ t) - ζ') / (f t - ζ) - 1‖ ≤ 1 / 3) (T : Trn f ζ n) : Trn h ζ' n := by
  have hp := Real.pi_pos
  obtain ⟨θ, hc, hA, hb, ht⟩ := T
  have hl : ∀ t ≤ r₀, θ t ∈ Ioo (π / 2) (3 * π / 2) := fun t ht => by
    obtain ⟨u, hu, hu'⟩ := (hb.and (eventually_le_atBot r₀)).exists
    exact stay_left hc hA isPreconnected_Iic (fun s hs => by rw [Complex.sub_re]; linarith [h1 s hs]) hu' hu t ht
  let ψ : ℝ → ℝ := fun s => φ.symm (projIci s₀ s)
  have hψ : Continuous ψ := continuous_subtype_val.comp (φ.symm.continuous.comp ((continuous_const.max continuous_id).subtype_mk _))
  have hφψ : ∀ s, ((φ ⟨ψ s, (φ.symm (projIci s₀ s)).2⟩ : Ici s₀) : ℝ) = max s₀ s := fun s => by
    have : (⟨ψ s, (φ.symm (projIci s₀ s)).2⟩ : Ici r₀) = φ.symm (projIci s₀ s) := rfl
    rw [this, φ.apply_symm_apply]; rfl
  let Q : ℝ → ℂ := fun s => (h (max s₀ s) - ζ') / (f (ψ s) - ζ)
  have hQ : ∀ s, ‖Q s - 1‖ ≤ 1 / 3 := fun s => by
    have := h3 ⟨ψ s, (φ.symm (projIci s₀ s)).2⟩
    rw [hφψ s] at this; exact this
  have hQc : Continuous Q := ((hh.cont.comp (continuous_const.max continuous_id)).sub continuous_const).div
    ((hf.cont.comp hψ).sub continuous_const) fun s => (hA _).1
  have hQ0 : ∀ s, Q s ≠ 0 := fun s => Complex.slitPlane_ne_zero (quot_arg (hQ s)).1
  let A : ℝ → ℝ := fun s => θ (ψ s) + (Q s).arg
  have hAc : Continuous A := (hc.comp hψ).add (continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_arg (quot_arg (hQ s)).1).comp hQc.continuousAt)
  have hAA : ∀ s, ArgOf (A s) (h (max s₀ s) - ζ') := fun s => by
    have := arg_mul (hA (ψ s)) (arg_self (hQ0 s))
    rwa [mul_div_cancel₀ _ (hA (ψ s)).1] at this
  let N : ℝ → ℂ := fun s => -(h (min s s₀) - ζ')
  have hN : ∀ s, 0 < (N s).re := fun s => by
    have := h2 (min s s₀) (min_le_right _ _)
    show 0 < (-(h (min s s₀) - ζ')).re
    rw [Complex.neg_re, Complex.sub_re]; linarith
  have hNc : Continuous N := ((hh.cont.comp (continuous_id.min continuous_const)).sub continuous_const).neg
  have hNa : ∀ s, |(N s).arg| < π / 2 := fun s => Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hN s))
  let B : ℝ → ℝ := fun s => (N s).arg + π
  have hBc : Continuous B := (continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_arg (Or.inl (hN s))).comp hNc.continuousAt).add continuous_const
  have hBB : ∀ s, ArgOf (B s) (h (min s s₀) - ζ') := fun s => by
    have h0 : N s ≠ 0 := fun e => by have := hN s; rw [e] at this; exact lt_irrefl _ this
    have := arg_mul (arg_self h0) (arg_cis π)
    have e : N s * cis π = h (min s s₀) - ζ' := by
      have : cis π = -1 := by unfold cis; exact Complex.exp_pi_mul_I
      rw [this]; show -(_) * -1 = _; ring
    rwa [e] at this
  have hBi : ∀ s, B s ∈ Ioo (π / 2) (3 * π / 2) := fun s => by
    have := abs_lt.1 (hNa s); constructor <;> show _ < _ <;> simp only [B] <;> linarith [this.1, this.2]
  have hψ0 : ψ s₀ = r₀ := by
    have e1 : projIci s₀ s₀ = (⟨s₀, mem_Ici.2 le_rfl⟩ : Ici s₀) := Subtype.ext (max_self s₀)
    show ((φ.symm (projIci s₀ s₀) : Ici r₀) : ℝ) = r₀
    rw [e1]
    refine le_antisymm ?_ (φ.symm _).2
    have h5 : φ.symm ⟨s₀, mem_Ici.2 le_rfl⟩ ≤ ⟨r₀, mem_Ici.2 le_rfl⟩ := by
      rw [φ.symm_apply_le]; exact (φ _).2
    exact h5
  have hglue : B s₀ = A s₀ := by
    have a1 := hAA s₀
    have a2 := hBB s₀
    rw [max_self] at a1
    rw [min_self] at a2
    obtain ⟨k, hk⟩ := arg_diff a1 a2
    have b1 := hBi s₀
    have b2 := hl r₀ le_rfl
    have b3 := abs_lt.1 (quot_arg (hQ s₀)).2
    have b4 : A s₀ = θ r₀ + (Q s₀).arg := by show θ (ψ s₀) + _ = _; rw [hψ0]
    have b5 : A s₀ ∈ Ioo (π / 2) (3 * π / 2) := pin_neg a1 (by rw [Complex.sub_re]; linarith [h2 s₀ le_rfl])
      ⟨by rw [b4]; linarith [b2.1, b3.1], by rw [b4]; linarith [b2.2, b3.2]⟩
    have c1 : (k : ℝ) < 1 := by nlinarith [b1.2, b5.1]
    have c2 : (-1 : ℝ) < k := by nlinarith [b1.1, b5.2]
    have c1 : k < 1 := by exact_mod_cast c1
    have c2 : -1 < k := by exact_mod_cast c2
    have : k = 0 := by omega
    rw [hk, this]; simp
  let β : ℝ → ℝ := fun s => if s ≤ s₀ then B s else A s
  refine ⟨β, Continuous.if_le hBc hAc continuous_id continuous_const fun s e => by
    have e : s = s₀ := e
    rw [e]; exact hglue, fun s => ?_, ?_, ?_⟩
  · by_cases hs : s ≤ s₀
    · have := hBB s
      rw [min_eq_left hs] at this
      show ArgOf (if s ≤ s₀ then B s else A s) _
      rwa [ite_eq_left hs]
    · have := hAA s
      rw [max_eq_right (not_le.1 hs).le] at this
      show ArgOf (if s ≤ s₀ then B s else A s) _
      rwa [ite_eq_right hs]
  · filter_upwards [eventually_le_atBot s₀] with s hs
    show (if s ≤ s₀ then B s else A s) ∈ _
    rw [ite_eq_left hs]; exact hBi s
  · obtain ⟨M, hM⟩ := eventually_atTop.1 ht
    let M' : Ici r₀ := ⟨max M r₀, mem_Ici.2 (le_max_right _ _)⟩
    filter_upwards [eventually_gt_atTop s₀, eventually_ge_atTop ((φ M' : Ici s₀) : ℝ), re_top hh ζ'] with s hs hs' hr
    show (if s ≤ s₀ then B s else A s) ∈ _
    rw [ite_eq_right (not_le.2 hs)]
    have h5 : M ≤ ψ s := by
      have h6 : M' ≤ φ.symm (projIci s₀ s) := by
        rw [← φ.symm_apply_apply M']
        exact φ.symm.monotone (show ((φ M' : Ici s₀) : ℝ) ≤ max s₀ s from hs'.trans (le_max_right _ _))
      exact (le_max_left M r₀).trans h6
    have h7 := hM _ h5
    have h8 := abs_lt.1 (quot_arg (hQ s)).2
    have := hAA s
    rw [max_eq_right hs.le] at this
    exact pin_pos this hr ⟨by show _ < θ (ψ s) + _; linarith [h7.1, h8.1], by show θ (ψ s) + _ < _; linarith [h7.2, h8.2]⟩

end IGBlueprint.Lib.N50_2Fin.LastZ
