import IGBlueprint.Lib.LbMeanA
import IGBlueprint.Lib.LbGen

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

/-! # Lyapunov data for the mean delay

`LyD q κ m h h1 h2 V lo hi g0 Osc`: `h` is `C³` on an open `V ⊇ [lo, hi]` with derivatives
`h1, h2`, the gap generator of `h` is `≤ -g0` on `[lo, hi]`, and `h` oscillates by at most `Osc`
there. The observable `Φ((a, τ), b) = h(a + e b)` has Itô generator
`h1(a + e b) v_a + (e²/2) h2(a + e b)` (`itoGen_Φ`). The function `fL` of `LbMeanA` gives data
on `[0, b₂]` (`upLy`), and its reflection `y ↦ fL(-ℓ)(2π - y)` gives data on `[b₂, 2π]`
(`downLy`). -/

namespace IGBlueprint.Lib.LbMean

open InteractingSLE

/-- Lyapunov data. -/
structure LyD (q κ m : ℝ) (h h1 h2 : ℝ → ℝ) (V : Set ℝ) (lo hi g0 Osc : ℝ) : Prop where
  hV : IsOpen V
  hR : Icc lo hi ⊆ V
  hC : ContDiffOn ℝ 3 h V
  hd1 : ∀ y ∈ V, HasDerivAt h (h1 y) y
  hd2 : ∀ y ∈ V, HasDerivAt h1 (h2 y) y
  hgen : ∀ y ∈ Icc lo hi, q / 2 * h2 y + (κ * Real.cot (y / 2) - m) * h1 y ≤ -g0
  hosc : ∀ y ∈ Icc lo hi, ∀ z ∈ Icc lo hi, h y - h z ≤ Osc

/-- The observable on `((a, τ), b)`. -/
def Φ (e : ℝ) (h : ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ := h (p.1.1 + e * p.2)

theorem contDiffOn_Φ {e : ℝ} {h : ℝ → ℝ} {V : Set ℝ} (hC : ContDiffOn ℝ 3 h V) :
    ContDiffOn ℝ 3 (Φ e h) {p | p.1.1 + e * p.2 ∈ V} := by
  have hL : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × ℝ => p.1.1 + e * p.2) := by fun_prop
  exact hC.comp hL.contDiffOn fun p hp => hp

/-- **The generator of `h(a + e b)`.** -/
theorem itoGen_Φ {e : ℝ} {h h1 h2 : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hC : ContDiffOn ℝ 3 h V) (hd1 : ∀ y ∈ V, HasDerivAt h (h1 y) y)
    (hd2 : ∀ y ∈ V, HasDerivAt h1 (h2 y) y) {a τ b va vτ : ℝ} (hp : a + e * b ∈ V) :
    Ito.itoGen (Φ e h) ((a, τ), b) (va, vτ) = h1 (a + e * b) * va + e ^ 2 / 2 * h2 (a + e * b) := by
  have hL : ContDiff ℝ 3 (fun p : (ℝ × ℝ) × ℝ => p.1.1 + e * p.2) := by fun_prop
  have hU : IsOpen {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ V} :=
    hV.preimage (by fun_prop)
  have hΦ3 := contDiffOn_Φ (e := e) hC
  have hH2 : ContDiffAt ℝ 2 (Φ e h) ((a, τ), b) :=
    ((hΦ3.contDiffAt (hU.mem_nhds hp)).of_le (by norm_num))
  have hfst : Ito.partialFst (Φ e h) ((a, τ), b) (va, vτ) = h1 (a + e * b) * va := by
    refine Ito.partialFst_eq_of_hasDerivAt (hH2.differentiableAt (by norm_num)) ?_
    have hline : HasDerivAt (fun t : ℝ => a + t * va + e * b) va 0 := by
      have := (((hasDerivAt_id' (0 : ℝ)).mul_const va).const_add a).add_const (e * b)
      simpa using this
    have hc := (hd1 _ hp).comp_of_eq (x := (0 : ℝ)) hline (by simp)
    have e1 : (fun t : ℝ => Φ e h ((((a, τ), b) : (ℝ × ℝ) × ℝ).1 + t • (va, vτ),
        (((a, τ), b) : (ℝ × ℝ) × ℝ).2)) = h ∘ fun t : ℝ => a + t * va + e * b := by
      funext t
      simp only [Φ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Function.comp]
    rw [e1]
    exact hc
  have hev : ∀ᶠ y in 𝓝 b, a + e * y ∈ V :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.preimage_mem_nhds
      (hV.mem_nhds hp)
  have hsnd : ∀ᶠ y in 𝓝 b, Ito.partialSnd (Φ e h) ((a, τ), y) = h1 (a + e * y) * e := by
    filter_upwards [hev] with y hy
    have hU' : ((a, τ), y) ∈ {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ V} := hy
    refine Ito.partialSnd_eq_of_hasDerivAt
      (((hΦ3.contDiffAt (hU.mem_nhds hU')).differentiableAt (by norm_num))) ?_
    have hline : HasDerivAt (fun y' : ℝ => a + e * y') e y := by
      simpa using ((hasDerivAt_id' y).const_mul e).const_add a
    exact (hd1 _ hy).comp y hline
  have hss : Ito.partialSndSnd (Φ e h) ((a, τ), b) = h2 (a + e * b) * e * e := by
    refine Ito.partialSndSnd_eq_of_hasDerivAt hH2 hsnd ?_
    have hline : HasDerivAt (fun y' : ℝ => a + e * y') e b := by
      simpa using ((hasDerivAt_id' b).const_mul e).const_add a
    exact ((hd2 _ hp).comp b hline).mul_const e
  rw [Ito.itoGen, hfst, hss]
  ring

/-! ### The two instances -/

/-- The rate. -/
def g0C (q l : ℝ) : ℝ := q / 16 * Real.exp (-(2 * π * |l|))

theorem g0C_pos {q : ℝ} (hq : 0 < q) (l : ℝ) : 0 < g0C q l := by
  unfold g0C; positivity

/-- **Data on `[0, b₂]`.** -/
theorem upLy {q κ m l β b2 : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) (hl : q * l = 2 * m)
    (hβ : q * β = -4 * κ) (hβ0 : -1 < β) (hβ1 : β ≤ 1) (hb2 : b2 < 2 * π) :
    LyD q κ m (fL l β) (fun y => -ψF l β y) (fun y => -dψF l β y) VV 0 b2 (g0C q l)
      (oscC l β) := by
  refine ⟨isOpen_VV, fun y hy => ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩,
    contDiffOn_fL l β, fun y hy => hasDerivAt_fL l β hy,
    fun y hy => (hasDerivAt_ψF l β hy).neg, fun y hy => ?_, fun y hy z hz => ?_⟩
  · have := gen_bound (m := m) hq hκ hl hβ hβ1 ⟨hy.1, by linarith [hy.2]⟩
    unfold g0C
    linarith
  · exact fL_sub_le hβ0 ⟨hy.1, by linarith [hy.2]⟩ ⟨hz.1, by linarith [hz.2]⟩

theorem cot_two_pi_sub (z : ℝ) : Real.cot ((2 * π - z) / 2) = -Real.cot (z / 2) := by
  rw [show (2 * π - z) / 2 = π - z / 2 by ring, Real.cot_eq_cos_div_sin,
    Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- The reflected open set. -/
def VR : Set ℝ := {y | 2 * π - y ∈ VV}

theorem isOpen_VR : IsOpen VR := isOpen_VV.preimage (by fun_prop)

/-- **Data on `[b₂, 2π]`** (reflection). -/
theorem downLy {q κ m l β b2 : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) (hl : q * l = 2 * m)
    (hβ : q * β = -4 * κ) (hβ0 : -1 < β) (hβ1 : β ≤ 1) (hb2 : 0 < b2) :
    LyD q κ m (fun y => fL (-l) β (2 * π - y)) (fun y => ψF (-l) β (2 * π - y))
      (fun y => -dψF (-l) β (2 * π - y)) VR b2 (2 * π) (g0C q l) (oscC l β) := by
  have hl' : q * (-l) = 2 * (-m) := by linarith
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 2 * π - y) (-1) y := fun y => by
    simpa using (hasDerivAt_id' y).const_sub (2 * π)
  refine ⟨isOpen_VR, fun y hy => ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy z hz => ?_⟩
  · show 2 * π - y ∈ VV
    exact ⟨by linarith [hy.2, Real.pi_pos], by linarith [hy.1]⟩
  · have hL : ContDiff ℝ 3 (fun y : ℝ => 2 * π - y) := by fun_prop
    exact (contDiffOn_fL (-l) β).comp hL.contDiffOn fun y hy => hy
  · have := (hasDerivAt_fL (-l) β hy).comp y (hd y)
    exact this.congr_deriv (by ring)
  · have := (hasDerivAt_ψF (-l) β hy).comp y (hd y)
    exact this.congr_deriv (by ring)
  · have hz : 2 * π - y ∈ Ico 0 (2 * π) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have := gen_bound (m := -m) hq hκ hl' hβ hβ1 hz
    rw [abs_neg] at this
    have hc : Real.cot (y / 2) = -Real.cot ((2 * π - y) / 2) := by
      rw [cot_two_pi_sub]; ring_nf
    rw [hc]
    unfold g0C
    linarith
  · have h1 : 2 * π - y ∈ Ico 0 (2 * π) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h2 : 2 * π - z ∈ Ico 0 (2 * π) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have := fL_sub_le (l := -l) hβ0 h1 h2
    simpa [oscC, abs_neg] using this

end IGBlueprint.Lib.LbMean
