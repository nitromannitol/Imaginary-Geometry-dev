import IGBlueprint.Lib.N20_1S
import IGBlueprint.Lib.ChartGirs

/-!
# A diffusion stays in a band about its start with positive probability

Let `X_t = x + e β_t + ∫₀ᵗ b(X_u) du` up to time `T`, for a filtered Brownian motion `β`, with `b`
continuous on `[x - δ, x + δ]`. Then `0 < P {∀ t ≤ T, |X_t - x| ≤ δ}` (`tube_pos`). This is the
"Brownian support and bounded Girsanov stopped on leaving a compact interval" step of the completion
of 20.1 (IG.tex 8741-8776), for a band about a constant.

Route: Girsanov (`ChartGirs.exists_girsanov`) removes the bounded continuous drift `b ∘ proj`,
where `proj` clamps to `[x - δ, x + δ]`. Under the new law `X - x - e β̃` is the integral of
`b(X) - b(proj X)`, which vanishes while `X` stays within `δ` of `x` (`confine`). The small-ball
bound `N20_1S.small_ball` for `β̃` and the equivalence of the laws conclude.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N20_1U

/-- The clamp to `[x - δ, x + δ]`. -/
def proj (x δ y : ℝ) : ℝ := max (x - δ) (min y (x + δ))

theorem continuous_proj (x δ : ℝ) : Continuous (proj x δ) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem proj_mem {x δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) : proj x δ y ∈ Icc (x - δ) (x + δ) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem proj_eq {x δ y : ℝ} (h : |y - x| ≤ δ) : proj x δ y = y := by
  rw [abs_le] at h
  unfold proj
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- **The deterministic confinement.** -/
theorem confine {X : ℝ≥0 → ℝ} (hX : Continuous X) {x δ : ℝ} (hδ : 0 < δ) {b : ℝ → ℝ}
    {E : ℝ≥0 → ℝ} {T : ℝ≥0} (hE : ∀ t ≤ T, |E t| ≤ δ / 2)
    (heq : ∀ t ≤ T, X t = x + E t +
      ∫ u in (0 : ℝ)..(t : ℝ), (b (X u.toNNReal) - b (proj x δ (X u.toNNReal)))) :
    ∀ t ≤ T, |X t - x| ≤ δ / 2 := by
  have hzero : ∀ t : ℝ≥0, (∀ u ≤ t, |X u - x| ≤ δ) →
      ∫ u in (0 : ℝ)..(t : ℝ), (b (X u.toNNReal) - b (proj x δ (X u.toNNReal))) = 0 := by
    intro t ht
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_,
      intervalIntegral.integral_zero]
    have hut : u ≤ t := by
      rcases Set.mem_uIcc.1 hu with h | h
      · exact h.2
      · exact h.2.trans (NNReal.coe_nonneg t)
    have : u.toNNReal ≤ t := by
      rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hut
    simp only [proj_eq (ht _ this), sub_self]
  have hval : ∀ t ≤ T, (∀ u ≤ t, |X u - x| ≤ δ) → |X t - x| ≤ δ / 2 := by
    intro t htT ht
    rw [heq t htT, hzero t ht, add_zero, add_sub_cancel_left]
    exact hE t htT
  by_contra hne
  simp only [not_forall, not_le] at hne
  set A : Set ℝ≥0 := {t | t ≤ T ∧ δ / 2 < |X t - x|}
  have hA : A.Nonempty := by
    obtain ⟨t, ht, h⟩ := hne; exact ⟨t, ht, h⟩
  set t₀ := sInf A
  have hbdd : BddBelow A := OrderBot.bddBelow A
  have ht₀T : t₀ ≤ T := (csInf_le hbdd hA.some_mem).trans hA.some_mem.1
  have hbefore : ∀ u < t₀, |X u - x| ≤ δ / 2 := by
    intro u hu
    by_contra h
    exact absurd (csInf_le hbdd ⟨hu.le.trans ht₀T, not_le.1 h⟩) (not_le.2 hu)
  have hat : |X t₀ - x| ≤ δ / 2 := by
    rcases eq_or_ne t₀ 0 with h0 | h0
    · rw [h0]
      have := heq 0 bot_le
      simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at this
      rw [this, add_sub_cancel_left]; exact hE 0 bot_le
    · have hc : Tendsto (fun u => |X u - x|) (𝓝[<] t₀) (𝓝 |X t₀ - x|) :=
        (((continuous_abs.comp (hX.sub continuous_const)).tendsto t₀).mono_left
          nhdsWithin_le_nhds)
      have : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun u hu => hbefore u hu)
  have hupto : ∀ u ≤ t₀, |X u - x| ≤ δ / 2 := fun u hu =>
    (eq_or_lt_of_le hu).elim (fun h => h ▸ hat) (hbefore u)
  obtain ⟨η, hη, hball⟩ := Metric.continuous_iff.1 hX t₀ (δ / 2) (by linarith)
  obtain ⟨a, haA, hlt⟩ := exists_lt_of_csInf_lt hA
    (show t₀ < t₀ + (η / 2).toNNReal from lt_add_of_pos_right _ (by simp; linarith))
  have ht₀a : t₀ ≤ a := csInf_le hbdd haA
  have hall : ∀ u ≤ a, |X u - x| ≤ δ := by
    intro u hu
    rcases le_or_gt u t₀ with h | h
    · linarith [hupto u h]
    · have hd : dist u t₀ < η := by
        rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 h))]
        have : (a : ℝ) < t₀ + η / 2 := by
          have := hlt; rw [← NNReal.coe_lt_coe, NNReal.coe_add,
            Real.coe_toNNReal _ (by linarith)] at this; exact this
        have : (u : ℝ) ≤ a := hu
        linarith
      have := hball u hd
      rw [Real.dist_eq] at this
      have h2 := abs_sub_abs_le_abs_sub (X u - x) (X t₀ - x)
      rw [sub_sub_sub_cancel_right] at h2
      linarith [hupto t₀ le_rfl]
  exact absurd (hval a haA.1 hall) (not_le.2 haA.2)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **A diffusion stays within `δ` of its start up to time `T` with positive probability.** -/
theorem tube_pos {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ≥0 → Ω → ℝ} (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω))
    (hβ0 : ∀ ω, β 0 ω = 0) {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable[𝓗 t] (X t))
    (hXc : ∀ ω, Continuous (X · ω)) {x e δ : ℝ} (he : e ≠ 0) (hδ : 0 < δ) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (x - δ) (x + δ))) (T : ℝ≥0)
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T, IntervalIntegrable (fun u : ℝ => b (X u.toNNReal ω)) volume 0 t ∧
      X t ω = x + e * β t ω + ∫ u in (0 : ℝ)..(t : ℝ), b (X u.toNNReal ω)) :
    0 < P {ω | ∀ t ≤ T, |X t ω - x| ≤ δ} := by
  set F : ℝ → ℝ := fun y => b (proj x δ y) / e with hF
  have hbp : Continuous fun y => b (proj x δ y) :=
    hb.comp_continuous (continuous_proj x δ) (proj_mem hδ.le)
  have hFc : Continuous F := hbp.div_const e
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := x - δ) (b := x + δ)).exists_bound_of_continuousOn hb
  have hFb : ∀ y, |F y| ≤ M₀ / |e| := by
    intro y
    simp only [hF, abs_div]
    exact div_le_div_of_nonneg_right (by simpa using hM₀ _ (proj_mem hδ.le y)) (abs_nonneg e)
  obtain ⟨Q, hPQ, βt, hβt, hβtc, hβteq⟩ :=
    IGBlueprint.Lib.ChartGirs.exists_girsanov hβ hβc hXm hXc hFc hFb T
  have := hPQ.isProb
  have hβtm : ∀ t, Measurable (βt t) := fun t => (hβt.2.1 t).mono (𝓗.le t) le_rfl
  have hβt0 : ∀ ω, βt 0 ω = 0 := by
    intro ω; rw [hβteq ω 0 bot_le, hβ0]; simp
  have hepos : 0 < |e| := abs_pos.2 he
  have hsb := IGBlueprint.Lib.N20_1S.small_ball hβt.1 hβtm hβtc hβt0
    (ε := δ / 2 / |e|) (by positivity) (T : ℝ)
  -- the good set of the equation, conull under `Q`
  set G : Set Ω := {ω | ∀ t ≤ T, IntervalIntegrable (fun u : ℝ => b (X u.toNNReal ω)) volume 0 t ∧
      X t ω = x + e * β t ω + ∫ u in (0 : ℝ)..(t : ℝ), b (X u.toNNReal ω)}
  have hGQ : Q Gᶜ = 0 := hPQ.ac (ae_iff.1 heq)
  set S : Set Ω := {ω | ∀ t : ℝ≥0, (t : ℝ) ≤ T → |βt t ω| ≤ δ / 2 / |e|}
  have hsub : S ∩ G ⊆ {ω | ∀ t ≤ T, |X t ω - x| ≤ δ} := by
    rintro ω ⟨hS, hG⟩ t ht
    have hconf := confine (X := fun u => X u ω) (hXc ω) (x := x) hδ (b := b)
      (E := fun t => e * βt t ω) (T := T) (fun t ht => ?_) (fun t ht => ?_) t ht
    · linarith
    · rw [abs_mul]
      have := hS t (by exact_mod_cast ht)
      calc |e| * |βt t ω| ≤ |e| * (δ / 2 / |e|) := by gcongr
        _ = δ / 2 := by field_simp
    · obtain ⟨hint, hX⟩ := hG t ht
      have hint2 : IntervalIntegrable (fun u : ℝ => b (proj x δ (X u.toNNReal ω))) volume 0 t :=
        (hbp.comp ((hXc ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
      have hβe := hβteq ω t ht
      rw [intervalIntegral.integral_sub hint hint2, hX, hβe]
      have hFi : ∫ s in (0 : ℝ)..(t : ℝ), F (X s.toNNReal ω) =
          (∫ s in (0 : ℝ)..(t : ℝ), b (proj x δ (X s.toNNReal ω))) / e := by
        simp only [hF]; exact intervalIntegral.integral_div _ _
      rw [hFi]
      field_simp
      ring
  have hQpos : 0 < Q {ω | ∀ t ≤ T, |X t ω - x| ≤ δ} := by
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

end IGBlueprint.Lib.N20_1U
