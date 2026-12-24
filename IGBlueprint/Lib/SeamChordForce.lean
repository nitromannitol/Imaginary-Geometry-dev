/-
Hölder arcs for a chordal `SLE_q(ρ)` with one force point, away from collisions of the driver
with the force point: the force drift is bounded there, and Girsanov removes it.
-/
import IGBlueprint.Lib.SeamChordArc
import InteractingSLE.Spec.Sec5.Aux22StripExt
import InteractingSLE.Spec.Supplement.GW0
import InteractingSLE.Spec.Sec2.RestartMarkov

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.SeamCharts

/-- **Arcs of `SLE_q(ρ)` before a collision are Hölder arcs.** For `q < 4` and one right force
point, almost surely every arc of the trace between two positive times `a` and `b` is a Hölder arc,
as long as the driver does not meet the force point before time `b` and `b` is before the stop. -/
theorem ae_holderArc_of_evolution {q ρ xr : ℝ} (hq : 0 < q) (hq4 : q < 4) (hρ : -2 < ρ)
    (hxr : 0 ≤ xr)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W B : ℝ≥0 → Ω → ℝ} {VL : Fin 0 → ℝ≥0 → Ω → ℝ}
    {VR : Fin 1 → ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}
    (hE : Sec2.IsSLEEvolutionUpTo q (![] : Fin 0 → ℝ) ![xr] ![] ![ρ] P 𝓕 W VL VR B τ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord (![] : Fin 0 → ℝ) ![ρ]
      (Sec2.Assembly2.contWord W VL VR T ω)) :
    ∀ᵐ ω ∂P, ∀ W' : ℝ → ℝ, Continuous W' → W' 0 = 0 → ∀ a b : ℝ, 0 < a → b ≤ T ω →
      EqOn W' (fun s => W s.toNNReal ω) (Icc 0 b) →
      (∀ s ∈ Icc 0 b, W s.toNNReal ω ≠ VR 0 s.toNNReal ω) →
      HolderArc (QuantumZipper.trace W' '' Icc a b) := by
  obtain ⟨B', gW, gL, gR, ζ, hG, hEq⟩ :=
    Sec5.Aux22Strip.exists_integrated_of_stop hq hE hT hT0 hTτ hgood
  set 𝓖 := usualAugmentation 𝓕 P with h𝓖
  have hL : Theorem14.GW0.LeftGroupEndsAdmissible (![] : Fin 0 → ℝ) ![] := fun j => j.elim0
  have hR : Theorem14.GW0.RightGroupEndsAdmissible ![xr] ![ρ] := by
    intro j _
    have h : Finset.univ.filter (fun i : Fin 1 => i ≤ j) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => (Subsingleton.elim i j).le
    rw [h]
    simpa using hρ
  have hword : IsOrderedForceWord (![] : Fin 0 → ℝ) ![xr] :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i j _ => by rw [Subsingleton.elim i j],
      fun i => by fin_cases i; simpa using hxr⟩
  have hζ := Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hword hL hR hG
  obtain ⟨β, -, hβc, hβ, hββ⟩ := Sec2.Restart.exists_continuous_version hG.1
  have hpath : ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ IsIntegratedSLEPath q (![] : Fin 0 → ℝ) ![xr] ![] ![ρ]
      (fun t => gW t ω) (fun i t => gL i t ω) (fun i t => gR i t ω) (fun t => B' t ω) (ζ ω) :=
    hζ.and hG.2.2.2.2
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hpath)
  have hgoodN : ∀ ω, ω ∉ N → ζ ω = ⊤ ∧ IsIntegratedSLEPath q (![] : Fin 0 → ℝ) ![xr] ![] ![ρ]
      (fun t => gW t ω) (fun i t => gL i t ω) (fun i t => gR i t ω) (fun t => B' t ω) (ζ ω) :=
    fun ω hω => not_not.1 fun h => hω (hNsub h)
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hN𝓖 : ∀ t, MeasurableSet[𝓖 t] N :=
    fun t => Ito.measurableSet_usualAugmentation_of_null hNm hN0 t
  -- the two processes, `0` on the null set
  have hind : ∀ X : ℝ≥0 → Ω → ℝ, AdaptedBefore 𝓖 ζ X → ∀ t : ℝ≥0,
      Measurable[𝓖 t] (Nᶜ.indicator (X t)) := by
    intro X hX t A hA
    have h : Nᶜ.indicator (X t) ⁻¹' A =
        ({ω | (t : ℝ≥0∞) < ζ ω ∧ X t ω ∈ A} ∩ Nᶜ) ∪ (N ∩ {_ω | (0 : ℝ) ∈ A}) := by
      ext ω
      by_cases hω : ω ∈ N
      · simp [hω]
      · have := (hgoodN ω hω).1
        simp [hω, this]
    rw [h]
    exact ((hX t A hA).inter (hN𝓖 t).compl).union ((hN𝓖 t).inter (MeasurableSet.const _))
  set Y : ℝ≥0 → Ω → ℝ := fun t => Nᶜ.indicator (gW t) - Nᶜ.indicator (gR 0 t) with hY
  have hYm : ∀ t, Measurable[usualAugmentation 𝓖 P t] (Y t) := fun t =>
    ((hind gW hG.2.1 t).sub (hind (gR 0) (hG.2.2.2.1 0) t)).mono
      (Ito.le_usualAugmentation 𝓖 P t) le_rfl
  have hYc : ∀ ω, Continuous (Y · ω) := by
    intro ω
    by_cases hω : ω ∈ N
    · have : (Y · ω) = fun _ => (0 : ℝ) := by
        funext t
        simp [hY, hω]
      rw [this]
      exact continuous_const
    · obtain ⟨htop, hp⟩ := hgoodN ω hω
      have : (Y · ω) = fun t => gW t ω - gR 0 t ω := by
        funext t
        simp [hY, hω]
      rw [this]
      have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} = univ := by
        ext t
        simp [htop]
      have h1 := hp.2.2.2.1
      have h2 := hp.2.2.2.2.2.1 0
      rw [huniv, continuousOn_univ] at h1 h2
      exact h1.sub h2
  -- the truncated force drift
  set F : ℕ → ℝ → ℝ := fun m y => ρ / (Real.sqrt q * min y (-(1 / ((m : ℝ) + 1)))) with hF
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hmin : ∀ (m : ℕ) (y : ℝ), min y (-(1 / ((m : ℝ) + 1))) < 0 := fun m y =>
    (min_le_right _ _).trans_lt (neg_neg_of_pos (by positivity))
  have hFc : ∀ m, Continuous (F m) := fun m =>
    continuous_const.div (continuous_const.mul (continuous_id.min continuous_const))
      fun y => mul_ne_zero hsq.ne' (hmin m y).ne
  have hFb : ∀ (m : ℕ) (y : ℝ), |F m y| ≤ |ρ| / (Real.sqrt q * (1 / ((m : ℝ) + 1))) := by
    intro m y
    simp only [hF, abs_div, abs_mul, abs_of_pos hsq]
    refine div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hsq (by positivity)) ?_
    refine mul_le_mul_of_nonneg_left ?_ hsq.le
    rw [abs_of_neg (hmin m y)]
    exact le_neg_of_le_neg (min_le_right _ _)
  have hdrift : ∀ᵐ ω ∂P, ∀ m k : ℕ, ∀ W' : ℝ → ℝ, Continuous W' → W' 0 = 0 → ∀ a b : ℝ, 0 < a →
      b ≤ (k : ℝ≥0) → EqOn W' (fun s => Real.sqrt q * (β s.toNNReal ω
        + ∫ r in (0 : ℝ)..s, F m (Y r.toNNReal ω))) (Icc 0 b) →
      HolderArc (QuantumZipper.trace W' '' Icc a b) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro k
    exact ae_holderArc_of_drift hq hq4 hβ hβc hYm hYc (hFc m) (hFb m) (k : ℝ≥0)
  filter_upwards [hdrift, hEq, hTτ, hββ, hNae] with ω hd he hTω hβω hωN
  intro W' hW' hW'0 a b ha hbT hWW hne
  rcases lt_or_ge b 0 with hb0 | hb0
  · rw [Icc_eq_empty (by linarith), image_empty]
    exact ⟨id, 0, differentiableOn_id, injOn_id _, fun _ _ => ⟨1, 1, one_pos,
      fun z _ w _ => by simp⟩, empty_subset _, empty_disjoint _⟩
  obtain ⟨htop, hp⟩ := hgoodN ω hωN
  have hlt : ∀ s ∈ Icc 0 b, (s.toNNReal : ℝ≥0∞) < τ ω := by
    intro s hs
    refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hTω
    exact Real.toNNReal_le_iff_le_coe.2 (hs.2.trans hbT)
  have hζlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω := fun t => by simp [htop]
  have hgap : ∀ s ∈ Icc 0 b, Y s.toNNReal ω < 0 := by
    intro s hs
    have h1 := (he.2.2 _ (hlt s hs)).1
    have h2 := (he.2.2 _ (hlt s hs)).2.2 0
    have h3 : gW s.toNNReal ω ≤ gR 0 s.toNNReal ω := hp.2.2.2.2.2.2.2.2.1 _ (hζlt _) 0
    have h4 := hne s hs
    rw [h1, h2] at h4
    have : Y s.toNNReal ω = gW s.toNNReal ω - gR 0 s.toNNReal ω := by simp [hY, hωN]
    rw [this]
    exact sub_neg.2 (lt_of_le_of_ne h3 h4)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ s ∈ Icc 0 b, Y s.toNNReal ω ≤ -(1 / ((m : ℝ) + 1)) := by
    have hc : Continuous fun s : ℝ => Y s.toNNReal ω := (hYc ω).comp continuous_real_toNNReal
    obtain ⟨s0, hs0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hb0) hc.continuousOn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.2 (hgap s0 hs0))
    exact ⟨m, fun s hs => (hmax hs).trans (le_neg_of_le_neg hm.le)⟩
  obtain ⟨k, hk⟩ := exists_nat_ge b
  refine hd m k W' hW' hW'0 a b ha (by simpa using hk) fun s hs => ?_
  have hs' := hlt s hs
  have hsc : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs.1
  have hw := hp.2.2.2.2.2.2.2.2.2.2.2.2.1 s.toNNReal (hζlt _)
  rw [hWW hs]
  simp only [(he.2.2 _ hs').1, hw, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Fin.sum_univ_one, Matrix.cons_val_fin_one, hsc]
  have hint : ∫ r in (0 : ℝ)..s, ρ / (gW r.toNNReal ω - gR 0 r.toNNReal ω)
      = Real.sqrt q * ∫ r in (0 : ℝ)..s, F m (Y r.toNNReal ω) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    have hr' : r ∈ Icc 0 b := ⟨hr.1, hr.2.trans hs.2⟩
    have hYr : Y r.toNNReal ω = gW r.toNNReal ω - gR 0 r.toNNReal ω := by simp [hY, hωN]
    simp only [hF, min_eq_left (hm r hr'), ← hYr]
    have := (hgap r hr').ne
    field_simp
  rw [hint, ← hβω, mul_add]

end IGBlueprint.SeamCharts
