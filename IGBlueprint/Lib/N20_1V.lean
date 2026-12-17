import IGBlueprint.Lib.N20_1U
import Mathlib.Analysis.ODE.Gronwall

/-!
# The driver follows a linear segment and the gap follows its deterministic flow

The segment step of the completion of 20.1 (IG.tex 8741-8776): "move the driver linearly; the
separation persists in a uniform tube, charged by Brownian support and bounded Girsanov stopped on
leaving a compact interval about the controlled gaps".

Let `W = w₀ + e β + ∫ a(X)` and `X = x + ∫ f(X) - (W - w₀)` up to time `T`, with `a` continuous and
`f` Lipschitz on `[α, β']`. Let `y` solve `y = x + ∫ f(y) - c t` inside `[α + δ, β' - δ]`. Then with
positive probability `W` stays within `ε` of `w₀ + c t` and `X` within `δ` of `y` on `[0, T]`
(`seg_tube`), as soon as `ε e^{LT} < δ`.

* `gronwall_int`: the integral form of Gronwall's inequality.
* `follow`: the deterministic first-exit argument.
* `seg_tube`: Girsanov removes the drift `a ∘ clamp - c`; the small-ball bound and `follow`
  conclude.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N20_1V

/-- **Gronwall's inequality, integral form.** -/
theorem gronwall_int {D : ℝ → ℝ} (hD : Continuous D) {ε L t₀ : ℝ} (hL : 0 < L) (ht₀ : 0 ≤ t₀)
    (hD0 : ∀ t ∈ Icc 0 t₀, 0 ≤ D t)
    (h : ∀ t ∈ Icc 0 t₀, D t ≤ ε + L * ∫ u in (0 : ℝ)..t, D u) :
    D t₀ ≤ ε * Real.exp (L * t₀) := by
  set U : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, D u with hU
  have hder : ∀ t, HasDerivAt U (D t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable _ _)
      (hD.stronglyMeasurableAtFilter _ _) hD.continuousAt
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  have hU0 : ∀ t ∈ Icc 0 t₀, 0 ≤ U t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun u hu => hD0 u ⟨hu.1, hu.2.trans ht.2⟩
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := U) (f' := D) (δ := 0) (K := L)
    (ε := ε) (a := 0) (b := t₀) hUc.continuousOn (fun t _ => (hder t).hasDerivWithinAt)
    (by simp [hU]) (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD0 t (Ico_subset_Icc_self ht)), Real.norm_eq_abs,
        abs_of_nonneg (hU0 t (Ico_subset_Icc_self ht))]
      linarith [h t (Ico_subset_Icc_self ht)]) t₀ ⟨ht₀, le_rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hU0 t₀ ⟨ht₀, le_rfl⟩), gronwallBound_of_K_ne_0 hL.ne',
    sub_zero] at hg
  have h1 := h t₀ ⟨ht₀, le_rfl⟩
  have h2 : L * U t₀ ≤ L * (0 * Real.exp (L * t₀) + ε / L * (Real.exp (L * t₀) - 1)) :=
    mul_le_mul_of_nonneg_left hg hL.le
  have e : L * (0 * Real.exp (L * t₀) + ε / L * (Real.exp (L * t₀) - 1)) =
      ε * Real.exp (L * t₀) - ε := by field_simp; ring
  linarith

/-- **The deterministic first-exit argument**: a path driven by a perturbation of size `ε` stays
within `δ` of the unperturbed flow, as long as the equation holds while it stays in `[α, β']`. -/
theorem follow {X E y : ℝ≥0 → ℝ} (hX : Continuous X) (hy : Continuous y) {f : ℝ → ℝ}
    {α β' x c δ ε L : ℝ} {T : ℝ≥0} (hL : 0 < L)
    (hf : ∀ u ∈ Icc α β', ∀ v ∈ Icc α β', |f u - f v| ≤ L * |u - v|)
    (hE : ∀ t ≤ T, |E t| ≤ ε) (hεδ : ε * Real.exp (L * T) < δ)
    (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = x + (∫ u in (0 : ℝ)..t, f (y u.toNNReal)) - c * t)
    (hX0 : X 0 = x)
    (hXeq : ∀ t ≤ T, (∀ u ≤ t, X u ∈ Icc α β') →
      X t = x + (∫ u in (0 : ℝ)..t, f (X u.toNNReal)) - c * t - E t) :
    ∀ t ≤ T, |X t - y t| < δ := by
  have hfc : ContinuousOn f (Icc α β') := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun u hu v hv => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]; exact hf u hu v hv
  have hy0 : y 0 = x := by
    have := hyeq 0 bot_le; simpa using this
  have hδ : 0 < δ := lt_of_le_of_lt (mul_nonneg ((abs_nonneg _).trans (hE 0 bot_le))
    (Real.exp_pos _).le) hεδ
  by_contra hne
  simp only [not_forall, not_lt] at hne
  set A : Set ℝ≥0 := {t | t ≤ T ∧ δ ≤ |X t - y t|}
  have hA : A.Nonempty := by obtain ⟨t, ht, h⟩ := hne; exact ⟨t, ht, h⟩
  have hAc : IsClosed A := (isClosed_le continuous_id continuous_const).inter
    (isClosed_le continuous_const (continuous_abs.comp (hX.sub hy)))
  set t₀ := sInf A
  have ht₀A : t₀ ∈ A := hAc.csInf_mem hA (OrderBot.bddBelow A)
  have hbefore : ∀ u < t₀, |X u - y u| < δ := by
    intro u hu
    by_contra h
    exact absurd (csInf_le (OrderBot.bddBelow A) ⟨hu.le.trans ht₀A.1, not_lt.1 h⟩) (not_le.2 hu)
  have hat : |X t₀ - y t₀| ≤ δ := by
    rcases eq_or_ne t₀ 0 with h0 | h0
    · rw [h0, hX0, hy0, sub_self, abs_zero]; exact hδ.le
    · have hc : Tendsto (fun u => |X u - y u|) (𝓝[<] t₀) (𝓝 |X t₀ - y t₀|) :=
        ((continuous_abs.comp (hX.sub hy)).tendsto t₀).mono_left nhdsWithin_le_nhds
      have : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun u hu => (hbefore u hu).le)
  have hin : ∀ u ≤ t₀, X u ∈ Icc α β' := by
    intro u hu
    have hd : |X u - y u| ≤ δ := (eq_or_lt_of_le hu).elim (fun h => h ▸ hat)
      fun h => (hbefore u h).le
    have hyu := hyS u (hu.trans ht₀A.1)
    rw [abs_le] at hd
    exact ⟨by linarith [hyu.1], by linarith [hyu.2]⟩
  set D : ℝ → ℝ := fun r => |X r.toNNReal - y r.toNNReal| with hDdef
  have hDc : Continuous D :=
    continuous_abs.comp ((hX.comp continuous_real_toNNReal).sub (hy.comp continuous_real_toNNReal))
  have hyin : ∀ u : ℝ≥0, u ≤ T → y u ∈ Icc α β' := fun u hu =>
    ⟨by linarith [(hyS u hu).1], by linarith [(hyS u hu).2]⟩
  have hbound : ∀ t ∈ Icc (0 : ℝ) t₀, D t ≤ ε + L * ∫ u in (0 : ℝ)..t, D u := by
    intro t ht
    have htt : t.toNNReal ≤ t₀ := by
      rw [← Real.toNNReal_coe (r := t₀)]; exact Real.toNNReal_le_toNNReal ht.2
    have htT : t.toNNReal ≤ T := htt.trans ht₀A.1
    have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.1
    have hXt := hXeq _ htT fun u hu => hin u (hu.trans htt)
    have hyt := hyeq _ htT
    rw [hcoe] at hXt hyt
    have hsub : ∀ u ∈ uIcc (0 : ℝ) t, u.toNNReal ≤ t₀ := by
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      rw [← Real.toNNReal_coe (r := t₀)]; exact Real.toNNReal_le_toNNReal (hu.2.trans ht.2)
    have hiX : IntervalIntegrable (fun u : ℝ => f (X u.toNNReal)) volume 0 t :=
      (hfc.comp (hX.comp continuous_real_toNNReal).continuousOn
        fun u hu => hin _ (hsub u hu)).intervalIntegrable
    have hiy : IntervalIntegrable (fun u : ℝ => f (y u.toNNReal)) volume 0 t :=
      (hfc.comp (hy.comp continuous_real_toNNReal).continuousOn
        fun u hu => hyin _ ((hsub u hu).trans ht₀A.1)).intervalIntegrable
    have hdiff : X t.toNNReal - y t.toNNReal =
        (∫ u in (0 : ℝ)..t, (f (X u.toNNReal) - f (y u.toNNReal))) - E t.toNNReal := by
      rw [hXt, hyt, intervalIntegral.integral_sub hiX hiy]; ring
    have hint : |∫ u in (0 : ℝ)..t, (f (X u.toNNReal) - f (y u.toNNReal))| ≤
        ∫ u in (0 : ℝ)..t, L * D u := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall
        fun u hu => ?_) ((hDc.const_smul L).intervalIntegrable _ _)
      have hu' : u ∈ uIcc (0 : ℝ) t := by rw [uIcc_of_le ht.1]; exact Ioc_subset_Icc_self hu
      rw [Real.norm_eq_abs]
      exact hf _ (hin _ (hsub u hu')) _ (hyin _ ((hsub u hu').trans ht₀A.1))
    rw [intervalIntegral.integral_const_mul] at hint
    show |X t.toNNReal - y t.toNNReal| ≤ _
    rw [hdiff]
    have := abs_sub (∫ u in (0 : ℝ)..t, (f (X u.toNNReal) - f (y u.toNNReal))) (E t.toNNReal)
    linarith [hE _ htT]
  have hg := gronwall_int hDc hL t₀.2 (fun t _ => abs_nonneg _) hbound
  have hg' : |X t₀ - y t₀| ≤ ε * Real.exp (L * t₀) := by
    have e : D t₀ = |X t₀ - y t₀| := by simp only [hDdef, Real.toNNReal_coe]
    exact e ▸ hg
  have hmono : ε * Real.exp (L * t₀) ≤ ε * Real.exp (L * T) := by
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hE 0 bot_le)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ht₀A.1) hL.le)) hε
  linarith [ht₀A.2, hg']

/-- The clamp to `[α, β']`. -/
def clamp (α β' y : ℝ) : ℝ := max α (min y β')

theorem continuous_clamp (α β' : ℝ) : Continuous (clamp α β') :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clamp_mem {α β' : ℝ} (h : α ≤ β') (y : ℝ) : clamp α β' y ∈ Icc α β' :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clamp_eq {α β' y : ℝ} (hy : y ∈ Icc α β') : clamp α β' y = y := by
  unfold clamp; rw [min_eq_left hy.2, max_eq_right hy.1]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The driver follows a linear segment and the gap its flow, with positive probability.** -/
theorem seg_tube {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ≥0 → Ω → ℝ} (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω))
    (hβ0 : ∀ ω, β 0 ω = 0) {X W : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable[𝓗 t] (X t))
    (hXc : ∀ ω, Continuous (X · ω)) {a f : ℝ → ℝ} {α β' x w₀ e c δ ε L : ℝ} {T : ℝ≥0}
    (he : e ≠ 0) (hε : 0 < ε) (hL : 0 < L) (ha : ContinuousOn a (Icc α β'))
    (hf : ∀ u ∈ Icc α β', ∀ v ∈ Icc α β', |f u - f v| ≤ L * |u - v|)
    {y : ℝ≥0 → ℝ} (hy : Continuous y) (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = x + (∫ u in (0 : ℝ)..t, f (y u.toNNReal)) - c * t)
    (hεδ : ε * Real.exp (L * T) < δ)
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      W t ω = w₀ + e * β t ω + (∫ u in (0 : ℝ)..t, a (X u.toNNReal ω)) ∧
      X t ω = x + (∫ u in (0 : ℝ)..t, f (X u.toNNReal ω)) - (W t ω - w₀)) :
    0 < P {ω | ∀ t ≤ T, |W t ω - w₀ - c * t| ≤ ε ∧ |X t ω - y t| < δ} := by
  have hδ : 0 < δ := lt_of_lt_of_le (mul_pos hε (Real.exp_pos _)) hεδ.le
  have hαβ : α ≤ β' := by linarith [(hyS 0 bot_le).1, (hyS 0 bot_le).2]
  set F : ℝ → ℝ := fun z => (a (clamp α β' z) - c) / e with hF
  have hac : Continuous fun z => a (clamp α β' z) :=
    ha.comp_continuous (continuous_clamp α β') (clamp_mem hαβ)
  have hFc : Continuous F := (hac.sub continuous_const).div_const e
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := α) (b := β')).exists_bound_of_continuousOn ha
  have hFb : ∀ z, |F z| ≤ (M₀ + |c|) / |e| := by
    intro z
    simp only [hF, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg e)
    have := hM₀ _ (clamp_mem hαβ z)
    rw [Real.norm_eq_abs] at this
    linarith [abs_sub (a (clamp α β' z)) c]
  obtain ⟨Q, hPQ, βt, hβt, hβtc, hβteq⟩ :=
    IGBlueprint.Lib.ChartGirs.exists_girsanov hβ hβc hXm hXc hFc hFb T
  have := hPQ.isProb
  have hβtm : ∀ t, Measurable (βt t) := fun t => (hβt.2.1 t).mono (𝓗.le t) le_rfl
  have hβt0 : ∀ ω, βt 0 ω = 0 := by
    intro ω; rw [hβteq ω 0 bot_le, hβ0]; simp
  have hepos : 0 < |e| := abs_pos.2 he
  have hsb := IGBlueprint.Lib.N20_1S.small_ball hβt.1 hβtm hβtc hβt0
    (ε := ε / |e|) (by positivity) (T : ℝ)
  set G : Set Ω := {ω | ∀ t ≤ T,
      W t ω = w₀ + e * β t ω + (∫ u in (0 : ℝ)..t, a (X u.toNNReal ω)) ∧
      X t ω = x + (∫ u in (0 : ℝ)..t, f (X u.toNNReal ω)) - (W t ω - w₀)}
  have hGQ : Q Gᶜ = 0 := hPQ.ac (ae_iff.1 heq)
  set S : Set Ω := {ω | ∀ t : ℝ≥0, (t : ℝ) ≤ T → |βt t ω| ≤ ε / |e|}
  have hsub : S ∩ G ⊆ {ω | ∀ t ≤ T, |W t ω - w₀ - c * t| ≤ ε ∧ |X t ω - y t| < δ} := by
    rintro ω ⟨hS, hG⟩
    -- the driver deviation equals `e βt` while the gap stays in `[α, β']`
    have hdev : ∀ t ≤ T, (∀ u ≤ t, X u ω ∈ Icc α β') → W t ω - w₀ - c * t = e * βt t ω := by
      intro t ht hin
      have hcl : ∫ u in (0 : ℝ)..t, a (clamp α β' (X u.toNNReal ω)) =
          ∫ u in (0 : ℝ)..t, a (X u.toNNReal ω) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        have hut : u.toNNReal ≤ t := by
          have h2 : u ≤ t := by
            rcases Set.mem_uIcc.1 hu with h | h
            · exact h.2
            · exact h.2.trans t.2
          rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal h2
        simp only [clamp_eq (hin _ hut)]
      have hFi : ∫ u in (0 : ℝ)..t, F (X u.toNNReal ω) =
          ((∫ u in (0 : ℝ)..t, a (clamp α β' (X u.toNNReal ω))) - c * t) / e := by
        simp only [hF]
        have hi : IntervalIntegrable (fun u : ℝ => a (clamp α β' (X u.toNNReal ω))) volume 0 t :=
          (hac.comp ((hXc ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
        rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          mul_comm]
      rw [hβteq ω t ht, mul_add, hFi, hcl, (hG t ht).1]
      field_simp
      ring
    have hfol := follow (X := fun u => X u ω) (E := fun u => e * βt u ω) (hXc ω) hy (f := f)
      (x := x) (c := c) hL hf (fun t ht => ?_) hεδ hyS hyeq ?_ (fun t ht hin => ?_)
    · intro t ht
      have hin : ∀ u ≤ t, X u ω ∈ Icc α β' := fun u hu => by
        have h1 := hfol u (hu.trans ht)
        have h2 := hyS u (hu.trans ht)
        rw [abs_lt] at h1
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      refine ⟨?_, hfol t ht⟩
      rw [hdev t ht hin, abs_mul]
      have := hS t (by exact_mod_cast ht)
      calc |e| * |βt t ω| ≤ |e| * (ε / |e|) := by gcongr
        _ = ε := by field_simp
    · rw [abs_mul]
      have := hS t (by exact_mod_cast ht)
      calc |e| * |βt t ω| ≤ |e| * (ε / |e|) := by gcongr
        _ = ε := by field_simp
    · have h0 := hG 0 bot_le
      simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, hβ0, mul_zero] at h0
      rw [h0.1, sub_self, sub_zero] at h0
      exact h0.2
    · show X t ω = _
      have h1 := (hG t ht).2
      have h2 := hdev t ht hin
      rw [h1]
      linarith
  have hQpos : 0 < Q {ω | ∀ t ≤ T, |W t ω - w₀ - c * t| ≤ ε ∧ |X t ω - y t| < δ} := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    have h1 : Q S ≤ Q (S ∩ G) + Q Gᶜ := by
      calc Q S ≤ Q ((S ∩ G) ∪ Gᶜ) := measure_mono fun ω hω => by
              by_cases h : ω ∈ G
              · exact Or.inl ⟨hω, h⟩
              · exact Or.inr h
        _ ≤ _ := measure_union_le _ _
    rw [hGQ, add_zero] at h1
    exact lt_of_lt_of_le hsb h1
  exact pos_iff_ne_zero.2 fun h0 => (pos_iff_ne_zero.1 hQpos) (hPQ.ac h0)

end IGBlueprint.Lib.N20_1V
