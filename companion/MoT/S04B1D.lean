import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# B1, part D: deterministic facts on a clock

`T` is a continuous strictly increasing clock on `[0,∞)` with `T 0 = 0`; `g` is `f` read in the clock: `g (T y) = f y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MoT.S04B1

theorem surj_clock {T : ℝ≥0 → ℝ} (hc : Continuous T) (h0 : T 0 = 0) {u : ℝ≥0} {y₁ : ℝ≥0} (hu : (u : ℝ) ≤ T y₁) :
    ∃ y ≤ y₁, T y = u := by
  obtain ⟨y, hy, h⟩ := intermediate_value_Icc (zero_le (a := y₁)) hc.continuousOn (show (u : ℝ) ∈ Icc (T 0) (T y₁) from ⟨by rw [h0]; exact u.2, hu⟩)
  exact ⟨y, hy.2, h⟩

/-- If `T (σ i) → T y` then `σ i → y`. -/
theorem tendsto_of_clock {ι : Type*} {l : Filter ι} {T : ℝ≥0 → ℝ} (hs : StrictMono T) {σ : ι → ℝ≥0} {y : ℝ≥0}
    (h : Tendsto (fun i => T (σ i)) l (𝓝 (T y))) : Tendsto σ l (𝓝 y) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [(tendsto_order.1 h).1 _ (hs hb)] with i hi using hs.lt_iff_lt.1 hi
  · filter_upwards [(tendsto_order.1 h).2 _ (hs hb)] with i hi using hs.lt_iff_lt.1 hi

/-- If `T (σ i) → ζ` and `T < ζ` then `σ i → ∞`. -/
theorem tendsto_atTop_of_clock {ι : Type*} {l : Filter ι} {T : ℝ≥0 → ℝ} (hs : StrictMono T) {σ : ι → ℝ≥0} {ζ : ℝ} (hζ : ∀ y, T y < ζ)
    (h : Tendsto (fun i => T (σ i)) l (𝓝 ζ)) : Tendsto σ l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_order.1 h).1 _ (hζ b)] with i hi using (hs.lt_iff_lt.1 hi).le

theorem lt_of_tendsto_clock {T : ℝ≥0 → ℝ} (hs : StrictMono T) {ζ : ℝ} (h : Tendsto T atTop (𝓝 ζ)) (y : ℝ≥0) : T y < ζ :=
  (hs (lt_add_one y)).trans_le (hs.monotone.ge_of_tendsto h _)

/-- `g` is continuous before the total clock. -/
theorem continuousAt_read {T f g : ℝ≥0 → ℝ} (hc : Continuous T) (hs : StrictMono T) (h0 : T 0 = 0) (hf : Continuous f)
    (hg : ∀ y u : ℝ≥0, T y = u → g u = f y) {u y₁ : ℝ≥0} (hu : (u : ℝ) < T y₁) : ContinuousAt g u := by
  have hn : ∀ᶠ w : ℝ≥0 in 𝓝 u, (w : ℝ) < T y₁ := (NNReal.continuous_coe.tendsto u).eventually (gt_mem_nhds hu)
  choose! σ hσ using fun w : ℝ≥0 => fun (hw : (w : ℝ) < T y₁) => surj_clock hc h0 hw.le
  have h1 : Tendsto (fun w => T (σ w)) (𝓝 u) (𝓝 (T (σ u))) := by
    rw [(hσ u hu).2]
    exact (NNReal.continuous_coe.tendsto u).congr' (hn.mono fun w hw => (hσ w hw).2.symm)
  have h2 := (hf.tendsto _).comp (tendsto_of_clock hs h1)
  rw [ContinuousAt, hg _ _ (hσ u hu).2]
  exact h2.congr' (hn.mono fun w hw => (hg _ _ (hσ w hw).2).symm)

/-- `g` is continuous on all of `[0,∞)` if it goes on continuously after a finite total clock `ζ`. -/
theorem continuous_read {T f g : ℝ≥0 → ℝ} (hc : Continuous T) (hs : StrictMono T) (h0 : T 0 = 0) (hf : Continuous f)
    (hg : ∀ y u : ℝ≥0, T y = u → g u = f y) {ζ L : ℝ} (hζ : Tendsto T atTop (𝓝 ζ)) (hL : Tendsto f atTop (𝓝 L)) {k : ℝ≥0 → ℝ}
    (hk : Continuous k) (hk0 : ∀ u : ℝ≥0, (u : ℝ) = ζ → k u = 0) (hgk : ∀ u : ℝ≥0, ζ ≤ u → g u = L + k u) : Continuous g := by
  have hlt := lt_of_tendsto_clock hs hζ
  have hsur : ∀ w : ℝ≥0, (w : ℝ) < ζ → ∃ y, T y = w := fun w hw => by
    obtain ⟨y₁, hy₁⟩ := ((tendsto_order.1 hζ).1 _ hw).exists
    obtain ⟨y, -, hy⟩ := surj_clock hc h0 hy₁.le
    exact ⟨y, hy⟩
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases lt_trichotomy (u : ℝ) ζ with hu | hu | hu
  · obtain ⟨y₁, hy₁⟩ := ((tendsto_order.1 hζ).1 _ hu).exists
    exact continuousAt_read hc hs h0 hf hg hy₁
  · rw [ContinuousAt, hgk u hu.ge, hk0 u hu, add_zero, ← nhdsLT_sup_nhdsGE, tendsto_sup]
    constructor
    · choose! σ hσ using hsur
      have hev : ∀ᶠ w : ℝ≥0 in 𝓝[<] u, (w : ℝ) < ζ := by
        filter_upwards [self_mem_nhdsWithin] with w hw
        rw [← hu]; exact NNReal.coe_lt_coe.2 hw
      have h1 : Tendsto (fun w => T (σ w)) (𝓝[<] u) (𝓝 ζ) := by
        rw [← hu]
        exact ((NNReal.continuous_coe.tendsto u).mono_left nhdsWithin_le_nhds).congr' (hev.mono fun w hw => (hσ w hw).symm)
      exact (hL.comp (tendsto_atTop_of_clock hs hlt h1)).congr' (hev.mono fun w hw => (hg _ _ (hσ w hw)).symm)
    · have h1 : Tendsto (fun w => L + k w) (𝓝[≥] u) (𝓝 L) := by
        have := ((continuous_const.add hk).tendsto u (f := fun w => L + k w)).mono_left (nhdsWithin_le_nhds (s := Ici u))
        simpa [hk0 u hu] using this
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hgk w (by rw [← hu]; exact NNReal.coe_le_coe.2 hw)).symm
  · have hn : ∀ᶠ w : ℝ≥0 in 𝓝 u, ζ < (w : ℝ) := (NNReal.continuous_coe.tendsto u).eventually (lt_mem_nhds hu)
    exact ((continuous_const.add hk).continuousAt).congr (hn.mono fun w hw => (hgk w hw.le).symm)

/-- **The approximation, before the total clock.** -/
theorem tendsto_approx_before {Mn Tn : ℕ → ℝ≥0 → ℝ} {M T : ℝ≥0 → ℝ} {c : ℕ → ℝ≥0} (hc : Tendsto c atTop (𝓝 0))
    (hag : ∀ x, ∀ᶠ n in atTop, ∀ y ≤ x, Mn n y = M y ∧ Tn n y = T y) (hTn : ∀ n, Monotone (Tn n)) (hM : Continuous M) (hs : StrictMono T)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) {u : ℝ≥0} {ys : ℝ≥0} (hys : T ys = u) {y : ℕ → ℝ≥0} (hy : ∀ n, Tn n (y n) + c n * y n = u) :
    Tendsto (fun n => Mn n (y n) + (w (c n * y n) - w 0)) atTop (𝓝 (M ys)) := by
  set y₁ := ys + 1
  have hy₁ : (u : ℝ) < T y₁ := by rw [← hys]; exact hs (lt_add_one ys)
  have hle : ∀ᶠ n in atTop, y n ≤ y₁ := by
    filter_upwards [hag y₁] with n hn
    by_contra h
    have h1 := hTn n (not_le.1 h).le
    rw [(hn y₁ le_rfl).2] at h1
    have h2 := hy n
    have : (0 : ℝ) ≤ c n * y n := by positivity
    linarith
  have hsmall : Tendsto (fun n => c n * y n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => c n * y₁) atTop (𝓝 0) := by simpa using hc.mul_const y₁
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le)
      (hle.mono fun n hn => mul_le_mul_right hn _)
  have hT : Tendsto (fun n => T (y n)) atTop (𝓝 (T ys)) := by
    have h1 : Tendsto (fun n => (u : ℝ) - (c n * y n : ℝ≥0)) atTop (𝓝 (u - (0 : ℝ≥0))) :=
      tendsto_const_nhds.sub ((NNReal.continuous_coe.tendsto _).comp hsmall)
    rw [hys]
    simp only [NNReal.coe_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hle, hag y₁] with n hn hn'
    rw [← (hn' _ hn).2, ← hy n]; push_cast; ring
  have h1 := (hM.tendsto _).comp (tendsto_of_clock hs hT)
  have h2 := ((hw.tendsto 0).comp hsmall).sub_const (w 0)
  have h3 := h1.add h2
  rw [sub_self, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hle, hag y₁] with n hn hn'
  simp only [Function.comp, (hn' _ hn).1]

/-- **The approximation, after a finite total clock.** -/
theorem tendsto_approx_after {Mn Tn : ℕ → ℝ≥0 → ℝ} {M T : ℝ≥0 → ℝ} {c : ℕ → ℝ≥0} (hc : Tendsto c atTop (𝓝 0))
    (hag : ∀ᶠ n in atTop, ∀ y, Mn n y = M y ∧ Tn n y = T y) (hs : StrictMono T) {ζ L : ℝ} (hζ : Tendsto T atTop (𝓝 ζ))
    (hL : Tendsto M atTop (𝓝 L)) {w : ℝ≥0 → ℝ} (hw : Continuous w) {u : ℝ≥0} (hu : ζ ≤ u) {y : ℕ → ℝ≥0}
    (hy : ∀ n, Tn n (y n) + c n * y n = u) :
    Tendsto (fun n => Mn n (y n) + (w (c n * y n) - w 0)) atTop (𝓝 (L + (w ((u : ℝ) - ζ).toNNReal - w 0))) := by
  have hlt := lt_of_tendsto_clock hs hζ
  have hyt : Tendsto y atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have h1 : Tendsto (fun n => T b + c n * b) atTop (𝓝 (T b + (0 : ℝ≥0) * b)) :=
      tendsto_const_nhds.add (((NNReal.continuous_coe.tendsto _).comp hc).mul_const _)
    simp only [NNReal.coe_zero, zero_mul, add_zero] at h1
    filter_upwards [hag, (tendsto_order.1 h1).2 _ (hlt b)] with n hn hn'
    by_contra h
    have h2 := hs.monotone (not_le.1 h).le
    have h3 : (c n : ℝ) * y n ≤ c n * b := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (not_le.1 h).le) (c n).2
    have h4 := hy n
    rw [(hn _).2] at h4
    linarith
  have h1 : Tendsto (fun n => c n * y n) atTop (𝓝 ((u : ℝ) - ζ).toNNReal) := by
    have h2 : Tendsto (fun n => ((u : ℝ) - T (y n)).toNNReal) atTop (𝓝 ((u : ℝ) - ζ).toNNReal) :=
      (continuous_real_toNNReal.tendsto _).comp (tendsto_const_nhds.sub (hζ.comp hyt))
    refine h2.congr' ?_
    filter_upwards [hag] with n hn
    rw [← (hn _).2, ← hy n, add_sub_cancel_left, ← NNReal.coe_mul, Real.toNNReal_coe]
  have h3 := (hL.comp hyt).add (((hw.tendsto _).comp h1).sub_const (w 0))
  refine h3.congr' ?_
  filter_upwards [hag] with n hn
  simp only [Function.comp, (hn _).1]

end MoT.S04B1
