import IGBlueprint.Lib.N20_1W
import IGBlueprint.Lib.N20_1G
import IGBlueprint.Lib.RMkMarkov

/-!
# Node 20.1: tubes from a perturbed start, and chaining at a deterministic time

* `follow'`, `seg_tube'`, `radial_seg_off`: the tube lemmas of `N20_1V` and `N20_1W` when the
  start `x` of the gap differs from the start `y₀` of the deterministic flow by at most `ε₀`; the
  condition becomes `(ε + ε₀) e^{LT} < δ`. The start offset is absorbed in the driver deviation.
* `radial_seg_off'`: the same, with the Lipschitz constant of `cot(·/2)` computed.
* `concat`: the Markov property at a deterministic time `T` chains two positive probabilities:
  a past event of probability `p₁` followed, from every record in it, by a restarted event of
  probability at least `p₂`, has probability at least `p₂ p₁`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N20_1X

open IGBlueprint IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
  IGBlueprint.Lib.N20_1V IGBlueprint.Lib.N20_1W

/-- **The deterministic first-exit argument from a perturbed start.** -/
theorem follow' {X E y : ℝ≥0 → ℝ} (hX : Continuous X) (hy : Continuous y) {f : ℝ → ℝ}
    {α β' x c δ ε L : ℝ} {T : ℝ≥0} (hL : 0 < L)
    (hf : ∀ u ∈ Icc α β', ∀ v ∈ Icc α β', |f u - f v| ≤ L * |u - v|)
    (hE : ∀ t ≤ T, |E t| ≤ ε) (hεδ : ε * Real.exp (L * T) < δ)
    (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = x + (∫ u in (0 : ℝ)..t, f (y u.toNNReal)) - c * t)
    (hX0 : |X 0 - y 0| ≤ δ)
    (hXeq : ∀ t ≤ T, (∀ u ≤ t, X u ∈ Icc α β') →
      X t = x + (∫ u in (0 : ℝ)..t, f (X u.toNNReal)) - c * t - E t) :
    ∀ t ≤ T, |X t - y t| < δ := by
  have hfc : ContinuousOn f (Icc α β') := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun u hu v hv => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]; exact hf u hu v hv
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
    · rw [h0]; exact hX0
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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **`seg_tube` from a perturbed start.** -/
theorem seg_tube' {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ≥0 → Ω → ℝ} (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω))
    (hβ0 : ∀ ω, β 0 ω = 0) {X W : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable[𝓗 t] (X t))
    (hXc : ∀ ω, Continuous (X · ω)) {a f : ℝ → ℝ} {α β' x y₀ w₀ e c δ ε ε₀ L : ℝ} {T : ℝ≥0}
    (he : e ≠ 0) (hε : 0 < ε) (hL : 0 < L) (ha : ContinuousOn a (Icc α β'))
    (hf : ∀ u ∈ Icc α β', ∀ v ∈ Icc α β', |f u - f v| ≤ L * |u - v|)
    {y : ℝ≥0 → ℝ} (hy : Continuous y) (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = y₀ + (∫ u in (0 : ℝ)..t, f (y u.toNNReal)) - c * t)
    (hx₀ : |x - y₀| ≤ ε₀) (hεδ : (ε + ε₀) * Real.exp (L * T) < δ)
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      W t ω = w₀ + e * β t ω + (∫ u in (0 : ℝ)..t, a (X u.toNNReal ω)) ∧
      X t ω = x + (∫ u in (0 : ℝ)..t, f (X u.toNNReal ω)) - (W t ω - w₀)) :
    0 < P {ω | ∀ t ≤ T, |W t ω - w₀ - c * t| ≤ ε ∧ |X t ω - y t| < δ} := by
  have hε₀ : 0 ≤ ε₀ := (abs_nonneg _).trans hx₀
  have hδ : 0 < δ := lt_of_lt_of_le (mul_pos (by linarith) (Real.exp_pos _)) hεδ.le
  have hε₀δ : ε₀ ≤ δ := by
    have := Real.add_one_le_exp (L * T)
    have hLT : 0 ≤ L * T := mul_nonneg hL.le T.2
    nlinarith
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
    have hfol := follow' (X := fun u => X u ω) (E := fun u => e * βt u ω - (x - y₀)) (hXc ω) hy
      (f := f) (x := y₀) (c := c) (ε := ε + ε₀) hL hf (fun t ht => ?_) hεδ hyS hyeq ?_
      (fun t ht hin => ?_)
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
    · have := hS t (by exact_mod_cast ht)
      have h1 : |e * βt t ω| ≤ ε := by
        rw [abs_mul]
        calc |e| * |βt t ω| ≤ |e| * (ε / |e|) := by gcongr
          _ = ε := by field_simp
      exact (abs_sub _ _).trans (add_le_add h1 hx₀)
    · have h0 := hG 0 bot_le
      simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, hβ0, mul_zero] at h0
      rw [h0.1, sub_self, sub_zero] at h0
      have hy0 : y 0 = y₀ := by have := hyeq 0 bot_le; simpa using this
      show |X 0 ω - y 0| ≤ δ
      rw [h0.2, hy0]; exact hx₀.trans hε₀δ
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

/-- **`radial_seg` from a perturbed start.** -/
theorem radial_seg_off {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * Real.pi))
    {α β' δ ε ε₀ L c y₀ : ℝ} {T : ℝ≥0} (hα : 0 < α) (hβ : β' < 2 * Real.pi) (hε : 0 < ε)
    (hL : 0 < L)
    (hf : ∀ u ∈ Icc α β', ∀ v ∈ Icc α β',
      |Real.cot (u / 2) - Real.cot (v / 2)| ≤ L * |u - v|)
    {y : ℝ≥0 → ℝ} (hy : Continuous y) (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = y₀ + (∫ u in (0 : ℝ)..t, Real.cot (y u.toNNReal / 2)) - c * t)
    (hx₀ : |x - y₀| ≤ ε₀) (hεδ : (ε + ε₀) * Real.exp (L * T) < δ) :
    0 < OneRadial q ρ μ w x
      {r | ∀ t ≤ T, |r.W t - w - c * t| ≤ ε ∧ |r.oneGap t - y t| < δ} := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  have hH := lbHyp (q := q) (μ := μ) hB hBm hBc hB0 hρ hx
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hx
  have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  set X := Xg q ρ μ x B P
  set W : ℝ≥0 → Ω → ℝ := fun t ω => (radProc q ρ μ w x B ω).W t
  have hcot := continuousOn_cot_half hα hβ
  have hseg := seg_tube' (β := B) (X := X) (W := W) hH.hB hBc hB0 hH.hXm
    hH.hXc (a := fun z => q * μ - ρ / 2 * Real.cot (z / 2)) (f := fun z => Real.cot (z / 2))
    (x := x) (w₀ := w) (c := c) hsq hε hL (continuousOn_const.sub (continuousOn_const.mul hcot))
    hf hy hyS hyeq hx₀ hεδ ?_
  · have hle := Measure.le_map_apply (μ := P)
      (measurable_radProc (q := q) (μ := μ) (w := w) (x := x) hBm hBc hρ).aemeasurable
      {r : Radial | ∀ t ≤ T, |r.W t - w - c * t| ≤ ε ∧ |r.oneGap t - y t| < δ}
    unfold OneRadial
    rw [IGBlueprint.Lib.OneUnique.radial_eq_map hρ hx hB hBm hBc hB0]
    refine lt_of_lt_of_le ?_ hle
    refine lt_of_lt_of_le hseg ?_
    calc P {ω | ∀ t ≤ T, |W t ω - w - c * t| ≤ ε ∧ |X t ω - y t| < δ}
        ≤ P (radProc q ρ μ w x B ⁻¹' {r : Radial | ∀ t ≤ T, |r.W t - w - c * t| ≤ ε ∧
            |r.oneGap t - y t| < δ} ∪ (Gd q ρ μ x B P)ᶜ) := measure_mono fun ω hω => by
          by_cases hG : ω ∈ Gd q ρ μ x B P
          · refine Or.inl fun t ht => ?_
            have h := hω t ht
            refine ⟨h.1, ?_⟩
            rw [radProc_of_mem hG, oneGap_build]
            have : X t ω = gapPath q ρ μ x B ω t := Xg_of_mem hG t
            rw [← this]; exact h.2
          · exact Or.inr hG
      _ ≤ _ := by
          refine (measure_union_le _ _).trans ?_
          rw [hnull, add_zero]
  · have hae : ∀ᵐ ω ∂P, ω ∈ Gd q ρ μ x B P := by rw [ae_iff]; exact hnull
    filter_upwards [hae] with ω hG t ht
    have hgg := goodGap_of_mem (P := P) (μ := μ) hBc hρ hG
    have hWt : W t ω = w + x + cotInt (gapPath q ρ μ x B ω) t - gapPath q ρ μ x B ω t := by
      show (radProc q ρ μ w x B ω).W t = _
      rw [radProc_of_mem hG]; rfl
    have hXt : X t ω = gapPath q ρ μ x B ω t := Xg_of_mem hG t
    have hci := GapContraction.intervalIntegrable_cot hgg.1 (hgg.2.2.1 t)
    have h1 : ∀ u : ℝ, X u.toNNReal ω = gapPath q ρ μ x B ω u.toNNReal := fun u =>
      Xg_of_mem hG _
    simp only [h1]
    refine ⟨?_, ?_⟩
    · rw [hWt, intervalIntegral.integral_sub intervalIntegrable_const (hci.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
        sub_zero]
      have hG := hgg.2.2.2 t
      unfold cotInt at hG ⊢
      linarith
    · rw [hXt, hWt]; unfold cotInt; ring


/-- **`radial_seg_off` with the Lipschitz constant of `cot(·/2)` computed.** -/
theorem radial_seg_off' {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * Real.pi)) {α β' δ ε ε₀ c y₀ : ℝ} {T : ℝ≥0} (hα : 0 < α) (hαβ : α ≤ β')
    (hβ : β' < 2 * Real.pi) (hε : 0 < ε)
    {y : ℝ≥0 → ℝ} (hy : Continuous y) (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = y₀ + (∫ u in (0 : ℝ)..t, Real.cot (y u.toNNReal / 2)) - c * t)
    (hx₀ : |x - y₀| ≤ ε₀)
    (hεδ : (ε + ε₀) * Real.exp (1 / (2 * min (Real.sin (α / 2)) (Real.sin (β' / 2)) ^ 2) * T)
      < δ) :
    0 < OneRadial q ρ μ w x
      {r | ∀ t ≤ T, |r.W t - w - c * t| ≤ ε ∧ |r.oneGap t - y t| < δ} :=
  radial_seg_off hq hρ hx hα hβ hε (by have := sin_half_min_pos hα hαβ hβ; positivity)
    (cot_half_lipschitz hα hαβ hβ) hy hyS hyeq hx₀ hεδ

/-! ### Chaining at a deterministic time -/

theorem atCut_one (r : Radial) (w v ρ : ℝ) (T : ℝ≥0) :
    r.atCut (CircleWord.one w v ρ) T = CircleWord.one (r.W T) (r.V 0 T) ρ := by
  simp [Radial.atCut, CircleWord.one, CircleWord.ρ, CircleWord.turns]

theorem radial_atCut (q ρ μ w x : ℝ) (r : Radial) (T : ℝ≥0) :
    radial q μ (r.atCut (CircleWord.one w (w + x) ρ) T) =
      OneRadial q ρ μ (r.W T) (r.oneGap T) := by
  rw [atCut_one]
  unfold OneRadial Radial.oneGap
  congr 2
  ring

/-- **Chaining at a deterministic time.** If from every path whose past up to `T` lies in `H`,
the restarted one-force law gives the event `B` probability at least `p₂`, then the past event
followed by the restarted event has probability at least `p₂` times that of the past event. -/
theorem concat {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * Real.pi))
    (T : ℝ≥0) {H : Set ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞)} (hH : MeasurableSet H)
    {B : Set Radial} (hB : MeasurableSet B) {p₂ : ℝ≥0∞}
    (h2 : ∀ r : Radial, r.past T ∈ H → p₂ ≤ OneRadial q ρ μ (r.W T) (r.oneGap T) B) :
    p₂ * OneRadial q ρ μ w x {r | r.past T ∈ H} ≤
      OneRadial q ρ μ w x {r | r.past T ∈ H ∧ r.rest T ∈ B} := by
  set a := CircleWord.one w (w + x) ρ
  have hτ : RecordStop (radial q μ a) Radial.past (fun _ => T) := by
    exact ⟨aemeasurable_const, fun t => ⟨{r | T ≤ t}, MeasurableSet.const _,
      ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hg := IGBlueprint.Lib.RMk.markov_given (μ := μ) (w := w) hq hρ hx (fun _ => T) hτ
  set S' : Set Radial := {r | ((fun _ : Radial => T) r : ℝ≥0∞) < r.life}
  have hA : MeasurableSet {z : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord |
      z.2.1 ∈ H} := (measurable_fst.comp measurable_snd) hH
  have heq := hg.2.2.2.2 _ B hA hB
  have hSm : MeasurableSet {r : Radial | r.past T ∈ H} :=
    IGBlueprint.Lib.N20_1Z.measurable_past T hH
  have hlife : (radial q μ a) S'ᶜ = 0 := by
    have hgood := IGBlueprint.Lib.N20_1G.good (q := q) (ρ := ρ) (μ := μ) (w := w) hq hρ hx
    rw [← ae_iff.1 (hgood.mono fun r h => (?_ : r ∈ S'))]
    · rfl
    · show (T : ℝ≥0∞) < r.life
      rw [h.1]; exact ENNReal.coe_lt_top
  have hle1 : (radial q μ a).restrict S' {r | r.past T ∈ H ∧ r.rest T ∈ B} ≤
      radial q μ a {r | r.past T ∈ H ∧ r.rest T ∈ B} :=
    Measure.le_iff'.1 Measure.restrict_le_self _
  have hint : p₂ * (radial q μ a).restrict S' {r | r.past T ∈ H} ≤
      ∫⁻ r in {r | r.past T ∈ H}, radial q μ (r.atCut a T) B ∂(radial q μ a).restrict S' := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hSm fun r hr => ?_
    rw [radial_atCut]
    exact h2 r hr
  have hres : (radial q μ a).restrict S' {r | r.past T ∈ H} = radial q μ a {r | r.past T ∈ H} := by
    rw [Measure.restrict_apply hSm, measure_inter_conull hlife]
  unfold OneRadial
  rw [← hres]
  refine hint.trans (le_trans (le_of_eq ?_) hle1)
  exact heq.symm

/-- **Chaining positive probabilities at a deterministic time.** A past event of positive
probability, followed from each of its paths by a restarted event of positive probability, has
positive probability. -/
theorem concat_pos {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * Real.pi))
    (T : ℝ≥0) {H : Set ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞)} (hH : MeasurableSet H)
    {B : Set Radial} (hB : MeasurableSet B) (h1 : 0 < OneRadial q ρ μ w x {r | r.past T ∈ H})
    (h2 : ∀ r : Radial, r.past T ∈ H → 0 < OneRadial q ρ μ (r.W T) (r.oneGap T) B) :
    0 < OneRadial q ρ μ w x {r | r.past T ∈ H ∧ r.rest T ∈ B} := by
  set a := CircleWord.one w (w + x) ρ
  have hτ : RecordStop (radial q μ a) Radial.past (fun _ => T) :=
    ⟨aemeasurable_const, fun t => ⟨{r | T ≤ t}, MeasurableSet.const _,
      ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hg := IGBlueprint.Lib.RMk.markov_given (μ := μ) (w := w) hq hρ hx (fun _ => T) hτ
  set S' : Set Radial := {r | ((fun _ : Radial => T) r : ℝ≥0∞) < r.life}
  set ν := (radial q μ a).restrict S'
  have hA : MeasurableSet {z : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord |
      z.2.1 ∈ H} := (measurable_fst.comp measurable_snd) hH
  have heq := hg.2.2.2.2 _ B hA hB
  have hSm : MeasurableSet {r : Radial | r.past T ∈ H} :=
    IGBlueprint.Lib.N20_1Z.measurable_past T hH
  have hlife : (radial q μ a) S'ᶜ = 0 := by
    have hgood := IGBlueprint.Lib.N20_1G.good (q := q) (ρ := ρ) (μ := μ) (w := w) hq hρ hx
    rw [← ae_iff.1 (hgood.mono fun r h => (?_ : r ∈ S'))]
    · rfl
    · show (T : ℝ≥0∞) < r.life
      rw [h.1]; exact ENNReal.coe_lt_top
  have hres : ν {r | r.past T ∈ H} = radial q μ a {r | r.past T ∈ H} := by
    rw [Measure.restrict_apply hSm, measure_inter_conull hlife]
  have hfm : AEMeasurable (fun r : Radial => radial q μ (r.atCut a T) B) (ν.restrict
      {r | r.past T ∈ H}) :=
    (((Measure.measurable_coe hB).comp_aemeasurable hg.2.2.1).comp_aemeasurable hg.1).restrict
  have hle1 : ν {r | r.past T ∈ H ∧ r.rest T ∈ B} ≤
      radial q μ a {r | r.past T ∈ H ∧ r.rest T ∈ B} :=
    Measure.le_iff'.1 Measure.restrict_le_self _
  unfold OneRadial
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => ?_) hle1
  have h0' : ∫⁻ r in {r | r.past T ∈ H}, radial q μ (r.atCut a T) B ∂ν = 0 := by
    rw [← h0]; exact heq.symm
  rw [setLIntegral_eq_zero_iff' hSm hfm] at h0'
  have hz : ν {r | r.past T ∈ H} = 0 := by
    rw [← ae_iff.1 (h0'.mono fun r h hr => (h2 r hr).ne' (by rw [← radial_atCut]; exact h hr))]
    congr 1
    ext r; simp
  rw [hres] at hz
  exact (pos_iff_ne_zero.1 h1) hz

/-! ### Tube events on countable time sets, and two chained segments -/

/-- The tube event read from the past: on the countable set `C`, the driver moves by `c t` up to
`ε` from its start and the gap stays within `δ` of `y`. -/
def TubeH (C : Set ℝ≥0) (c ε δ : ℝ) (y : ℝ≥0 → ℝ) :
    Set ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) :=
  {h | ∀ t ∈ C, |h.1 t - h.1 0 - c * t| ≤ ε ∧ |h.2.1 0 t - h.1 t - y t| ≤ δ}

/-- The tube event on paths. -/
def TubeP (C : Set ℝ≥0) (c ε δ : ℝ) (y : ℝ≥0 → ℝ) : Set Radial :=
  {r | ∀ t ∈ C, |r.W t - r.W 0 - c * t| ≤ ε ∧ |r.oneGap t - y t| ≤ δ}

theorem measurableSet_TubeH {C : Set ℝ≥0} (hC : C.Countable) (c ε δ : ℝ) (y : ℝ≥0 → ℝ) :
    MeasurableSet (TubeH C c ε δ y) := by
  have : TubeH C c ε δ y = ⋂ t ∈ C,
      {h : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ | |h.1 t - h.1 0 - c * t| ≤ ε ∧
        |h.2.1 0 t - h.1 t - y t| ≤ δ} := by
    ext h; simp [TubeH]
  rw [this]
  refine MeasurableSet.biInter hC fun t _ => ?_
  have h1 : Measurable fun h : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => h.1 t :=
    (measurable_pi_apply t).comp measurable_fst
  have h0 : Measurable fun h : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => h.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have h2 : Measurable fun h : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => h.2.1 0 t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
  exact (measurableSet_le (((h1.sub h0).sub_const _).abs) measurable_const).inter
    (measurableSet_le (((h2.sub h1).sub_const _).abs) measurable_const)

theorem past_mem_TubeH {C : Set ℝ≥0} {T : ℝ≥0} (hC : C ⊆ Iic T) (c ε δ : ℝ) (y : ℝ≥0 → ℝ)
    (r : Radial) : r.past T ∈ TubeH C c ε δ y ↔ r ∈ TubeP C c ε δ y := by
  have e : ∀ t ∈ C, min T t = t := fun t ht => min_eq_right (hC ht)
  have e0 : min T 0 = 0 := min_eq_right bot_le
  simp only [TubeH, TubeP, Radial.past, Radial.oneGap, mem_ofPred_eq, e0]
  exact forall₂_congr fun t ht => by rw [e t ht]

theorem measurableSet_TubeP {C : Set ℝ≥0} (hC : C.Countable) (c ε δ : ℝ) (y : ℝ≥0 → ℝ) :
    MeasurableSet (TubeP C c ε δ y) := by
  have : TubeP C c ε δ y = ⋂ t ∈ C, {r : Radial | |r.W t - r.W 0 - c * t| ≤ ε ∧
      |r.V 0 t - r.W t - y t| ≤ δ} := by
    ext r; simp [TubeP, Radial.oneGap]
  rw [this]
  refine MeasurableSet.biInter hC fun t _ => ?_
  have hW := IGBlueprint.Lib.N20_1T.measurable_W
  have h1 : Measurable fun r : Radial => r.W t := (measurable_pi_apply t).comp hW
  have h0 : Measurable fun r : Radial => r.W 0 := (measurable_pi_apply 0).comp hW
  have h2 : Measurable fun r : Radial => r.V 0 t := by
    have e : (fun r : Radial => r.V 0 t) = fun r => (r.past t).2.1 0 t := by
      funext r; simp [Radial.past]
    rw [e]
    exact ((measurable_pi_apply t).comp ((measurable_pi_apply 0).comp
      (measurable_fst.comp measurable_snd))).comp (IGBlueprint.Lib.N20_1Z.measurable_past t)
  exact (measurableSet_le (((h1.sub h0).sub_const _).abs) measurable_const).inter
    (measurableSet_le (((h2.sub h1).sub_const _).abs) measurable_const)

/-- **One segment as a tube event on a countable time set.** -/
theorem tubeP_pos {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * Real.pi)) {α β' δ ε ε₀ c y₀ : ℝ} {T : ℝ≥0} (hα : 0 < α) (hαβ : α ≤ β')
    (hβ : β' < 2 * Real.pi) (hε : 0 < ε)
    {y : ℝ≥0 → ℝ} (hy : Continuous y) (hyS : ∀ t ≤ T, y t ∈ Icc (α + δ) (β' - δ))
    (hyeq : ∀ t ≤ T, y t = y₀ + (∫ u in (0 : ℝ)..t, Real.cot (y u.toNNReal / 2)) - c * t)
    (hx₀ : |x - y₀| ≤ ε₀)
    (hεδ : (ε + ε₀) * Real.exp (1 / (2 * min (Real.sin (α / 2)) (Real.sin (β' / 2)) ^ 2) * T)
      < δ) {C : Set ℝ≥0} (hC : C ⊆ Iic T) :
    0 < OneRadial q ρ μ w x (TubeP C c (2 * ε) δ y) := by
  refine lt_of_lt_of_le (radial_seg_off' hq hρ hx hα hαβ hβ hε hy hyS hyeq hx₀ hεδ)
    (measure_mono fun r hr t ht => ?_)
  have h0 := (hr 0 bot_le).1
  have ht' := hr t (hC ht)
  simp only [NNReal.coe_zero, mul_zero, sub_zero] at h0
  refine ⟨?_, ht'.2.le⟩
  have := abs_sub (r.W t - w - c * t) (r.W 0 - w)
  calc |r.W t - r.W 0 - c * t| = |(r.W t - w - c * t) - (r.W 0 - w)| := by ring_nf
    _ ≤ _ := this
    _ ≤ 2 * ε := by linarith [ht'.1]

/-- **Two chained segments**: a first tube up to `T₁`, then from its end state a second tube for
the restarted path, whose flow starts at the end `y₁ T₁` of the first flow. -/
theorem chain2 {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * Real.pi))
    {α₁ β₁ δ₁ ε₁ ε₀ c₁ y₀ : ℝ} {T₁ : ℝ≥0} (hα₁ : 0 < α₁) (hαβ₁ : α₁ ≤ β₁)
    (hβ₁ : β₁ < 2 * Real.pi) (hε₁ : 0 < ε₁)
    {y₁ : ℝ≥0 → ℝ} (hy₁ : Continuous y₁) (hyS₁ : ∀ t ≤ T₁, y₁ t ∈ Icc (α₁ + δ₁) (β₁ - δ₁))
    (hyeq₁ : ∀ t ≤ T₁, y₁ t = y₀ + (∫ u in (0 : ℝ)..t, Real.cot (y₁ u.toNNReal / 2)) - c₁ * t)
    (hx₀ : |x - y₀| ≤ ε₀)
    (hεδ₁ : (ε₁ + ε₀) * Real.exp (1 / (2 * min (Real.sin (α₁ / 2)) (Real.sin (β₁ / 2)) ^ 2) *
      T₁) < δ₁)
    {C₁ : Set ℝ≥0} (hC₁c : C₁.Countable) (hC₁ : C₁ ⊆ Iic T₁) (hT₁ : T₁ ∈ C₁)
    {α₂ β₂ δ₂ ε₂ c₂ : ℝ} {T₂ : ℝ≥0} (hα₂ : 0 < α₂) (hαβ₂ : α₂ ≤ β₂)
    (hβ₂ : β₂ < 2 * Real.pi) (hε₂ : 0 < ε₂)
    {y₂ : ℝ≥0 → ℝ} (hy₂ : Continuous y₂) (hyS₂ : ∀ t ≤ T₂, y₂ t ∈ Icc (α₂ + δ₂) (β₂ - δ₂))
    (hyeq₂ : ∀ t ≤ T₂, y₂ t = y₁ T₁ + (∫ u in (0 : ℝ)..t, Real.cot (y₂ u.toNNReal / 2)) - c₂ * t)
    (hεδ₂ : (ε₂ + δ₁) * Real.exp (1 / (2 * min (Real.sin (α₂ / 2)) (Real.sin (β₂ / 2)) ^ 2) *
      T₂) < δ₂)
    {C₂ : Set ℝ≥0} (hC₂c : C₂.Countable) (hC₂ : C₂ ⊆ Iic T₂) :
    0 < OneRadial q ρ μ w x {r | r ∈ TubeP C₁ c₁ (2 * ε₁) δ₁ y₁ ∧
      r.rest T₁ ∈ TubeP C₂ c₂ (2 * ε₂) δ₂ y₂} := by
  have hp := concat_pos (μ := μ) (w := w) hq hρ hx T₁ (measurableSet_TubeH hC₁c c₁ (2 * ε₁) δ₁ y₁)
    (measurableSet_TubeP hC₂c c₂ (2 * ε₂) δ₂ y₂) ?_ ?_
  · refine lt_of_lt_of_le hp (measure_mono fun r hr => ?_)
    exact ⟨(past_mem_TubeH hC₁ _ _ _ _ r).1 hr.1, hr.2⟩
  · refine lt_of_lt_of_le (tubeP_pos hq hρ hx hα₁ hαβ₁ hβ₁ hε₁ hy₁ hyS₁ hyeq₁ hx₀ hεδ₁ hC₁)
      (measure_mono fun r hr => (past_mem_TubeH hC₁ _ _ _ _ r).2 hr)
  · intro r hr
    have hend := (((past_mem_TubeH hC₁ _ _ _ _ r).1 hr) T₁ hT₁).2
    have hyT := hyS₁ T₁ le_rfl
    have hδ₁ : 0 ≤ δ₁ := (abs_nonneg _).trans hend
    rw [abs_le] at hend
    have hgap : r.oneGap T₁ ∈ Icc 0 (2 * Real.pi) :=
      ⟨by linarith [hyT.1], by linarith [hyT.2]⟩
    exact tubeP_pos hq hρ hgap hα₂ hαβ₂ hβ₂ hε₂ hy₂ hyS₂ hyeq₂ (abs_le.2 hend) hεδ₂ hC₂

end IGBlueprint.Lib.N20_1X
