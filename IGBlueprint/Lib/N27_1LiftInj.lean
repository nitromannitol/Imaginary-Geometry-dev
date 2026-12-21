import IGBlueprint.Lib.N27_1LiftComp

/-! Node 27.1 (board draft, igc-c2): **plane injectivity from lifted injectivity on a log sheet.**

better/27.1 steps 2 and 5 take freshness of the late piece from the *lifted* simplicity of the
ray (23.1 `simpleLiftTo`, available for the flow seed for every `k ∈ (0, 4)`) and the
confinement of that piece to a region carrying a continuous logarithm. This removes the need
for chordal simplicity of the corridor word (hsimp₂, MATH QUESTION 27.1-a).

* `injOn_of_lift`: if `exp ∘ l = η` on a preconnected `I`, with `l` continuous and injective
  there, and `η` maps `I` into a set `S` with a continuous logarithm `L`, then `η` is injective
  on `I`. The difference `l − L ∘ η` lies in `2πiℤ` and is continuous, hence constant.
* `injOn_Icc_of_simpleLift`: the same from the 23.1 `simpleLiftTo T`, on any `Icc s T`.
* `injOn_Icc_of_slit`: the log branch exists whenever the piece lies in a rotated slit plane
  `{w | w / c ∈ slitPlane}`, e.g. in any disk missing `0`. This is the `hinj` input of
  `Fresh.fresh_of_eta_stages`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1

namespace LiftInj

theorem exists_int_of_exp_eq {u v w : ℂ} (hu : Complex.exp u = w) (hv : Complex.exp v = w) :
    ∃ n : ℤ, u - v = n * (2 * π * Complex.I) := by
  apply Complex.exp_eq_one_iff.1
  rw [Complex.exp_sub, hu, hv]
  exact div_self (by rw [← hv]; exact Complex.exp_ne_zero _)

theorem im_int_mul (n : ℤ) : ((n : ℂ) * (2 * π * Complex.I)).im / (2 * π) = n := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have e : (n : ℂ) * (2 * π * Complex.I) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.mul_I_im, Complex.ofReal_re, mul_div_cancel_right₀ _ hπ]

/-- **Lifted injectivity plus a log branch on the image gives injectivity.** -/
theorem injOn_of_lift {η l : ℝ → ℂ} {L : ℂ → ℂ} {S : Set ℂ} {I : Set ℝ} (hI : IsPreconnected I)
    (hl : ContinuousOn l I) (hinj : InjOn l I) (hexp : ∀ t ∈ I, Complex.exp (l t) = η t)
    (hη : ContinuousOn η I) (hL : ContinuousOn L S) (hLexp : ∀ w ∈ S, Complex.exp (L w) = w)
    (hS : MapsTo η I S) : InjOn η I := by
  have hn : ∀ t ∈ I, ∃ n : ℤ, l t - L (η t) = n * (2 * π * Complex.I) := fun t ht =>
    exists_int_of_exp_eq (hexp t ht) (hLexp _ (hS ht))
  set d : ℝ → ℝ := fun t => (l t - L (η t)).im / (2 * π) with hd
  have hdc : ContinuousOn d I :=
    (Complex.continuous_im.comp_continuousOn (hl.sub (hL.comp hη hS))).div_const _
  have hint : MapsTo d I (range ((↑) : ℤ → ℝ)) := by
    intro t ht
    obtain ⟨n, hn'⟩ := hn t ht
    refine ⟨n, ?_⟩
    show (n : ℝ) = (l t - L (η t)).im / (2 * π)
    rw [hn', im_int_mul]
  have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.toIsEmbedding.toIsInducing.isDiscrete_range
  intro t₁ h₁ t₂ h₂ heq
  have hc : d t₁ = d t₂ := hI.constant_of_mapsTo hdisc hdc hint h₁ h₂
  obtain ⟨n₁, e₁⟩ := hn t₁ h₁
  obtain ⟨n₂, e₂⟩ := hn t₂ h₂
  have hn12 : (n₁ : ℝ) = n₂ := by
    have h1 : d t₁ = n₁ := by simp only [hd]; rw [e₁, im_int_mul]
    have h2 : d t₂ = n₂ := by simp only [hd]; rw [e₂, im_int_mul]
    rw [← h1, ← h2, hc]
  have hz : (n₁ : ℂ) = n₂ := by exact_mod_cast hn12
  apply hinj h₁ h₂
  have h3 : l t₁ - L (η t₁) = l t₂ - L (η t₂) := by rw [e₁, e₂, hz]
  rw [heq] at h3
  exact sub_left_inj.1 h3

/-- **Injectivity of a piece from 23.1's lifted simplicity.** -/
theorem injOn_Icc_of_simpleLift {e : PlaneRay} {s T : ℝ} (hsl : e.simpleLiftTo T)
    (hη : ContinuousOn e.η (Icc s T)) {L : ℂ → ℂ} {S : Set ℂ} (hL : ContinuousOn L S)
    (hLexp : ∀ w ∈ S, Complex.exp (L w) = w) (hS : MapsTo e.η (Icc s T) S) :
    InjOn e.η (Icc s T) := by
  obtain ⟨l, hlc, hli, hle⟩ := hsl
  have hsub : Icc s T ⊆ Iic T := fun t ht => ht.2
  exact injOn_of_lift isPreconnected_Icc (hlc.mono hsub) (hli.mono hsub)
    (fun t ht => hle t ht.2) hη hL hLexp hS

open Complex in
/-- A continuous logarithm on a rotated slit plane. -/
theorem slit_log {c : ℂ} (hc : c ≠ 0) :
    ContinuousOn (fun w => Complex.log (w / c) + Complex.log c) {w | w / c ∈ slitPlane} ∧
      ∀ w ∈ {w : ℂ | w / c ∈ slitPlane},
        Complex.exp (Complex.log (w / c) + Complex.log c) = w := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have h1 : ContinuousAt (fun w : ℂ => w / c) w := (continuous_id.div_const c).continuousAt
    have hw' : w / c ∈ slitPlane := hw
    have h2 : ContinuousAt (fun w : ℂ => Complex.log (w / c)) w :=
      ContinuousAt.comp (f := fun w : ℂ => w / c) (g := Complex.log) (continuousAt_clog hw') h1
    exact (h2.add continuousAt_const).continuousWithinAt
  · have hw0 : w / c ≠ 0 := slitPlane_ne_zero (show w / c ∈ slitPlane from hw)
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log hc, div_mul_cancel₀ _ hc]

/-- **Injectivity of a piece lying in a rotated slit plane**, from lifted simplicity. -/
theorem injOn_Icc_of_slit {e : PlaneRay} {s T : ℝ} (hsl : e.simpleLiftTo T)
    (hη : ContinuousOn e.η (Icc s T)) {c : ℂ} (hc : c ≠ 0)
    (hS : ∀ t ∈ Icc s T, e.η t / c ∈ Complex.slitPlane) : InjOn e.η (Icc s T) :=
  injOn_Icc_of_simpleLift hsl hη (slit_log hc).1 (slit_log hc).2 fun t ht => hS t ht

end LiftInj

end IGBlueprint.Lib.N27_1
