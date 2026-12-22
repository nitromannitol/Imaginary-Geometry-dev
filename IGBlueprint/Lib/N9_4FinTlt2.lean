import IGBlueprint.Lib.N9_4FinTilt

/-!
# Node 9.4: limits of tilted laws, second part

`Fam3.tendsto`: the means under the tilts by `T * W n * B n` converge to the means under the tilt by `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_4Fin.Fam3

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
  {W B : ℕ → Ω → ℝ}

theorem cut_pos (h : Fam3 P T W B) : 0 < ∫ ω, min (T ω) 1 ∂P := by
  obtain ⟨m1, m2⟩ := h.cutT one_pos
  refine lt_of_le_of_ne (integral_nonneg_of_ae (m2.mono fun ω hω => hω.1.le)) fun e => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg_ae (m2.mono fun ω hω => hω.1.le) (int_bdd m1 m2)).1 e.symm
  obtain ⟨ω, h2, h3⟩ := (h1.and m2).exists
  have h4 : min (T ω) 1 = 0 := h2
  linarith [h3.1]

/-- The masses are bounded below. -/
theorem mass_ge (h : Fam3 P T W B) : ∃ c > 0, ∀ᶠ n in atTop, c ≤ m P T W B n := by
  obtain ⟨c, hc, hl⟩ := h.low_mean
  obtain ⟨m1, m2⟩ := h.cutT one_pos
  have ht : 0 < ∫ ω, min (T ω) 1 ∂P := by
    exact h.cut_pos
  set t := ∫ ω, min (T ω) 1 ∂P
  refine ⟨t * c / 4, by positivity, ?_⟩
  have hmx := h.mix _ m1 1 (m2.mono fun ω hω => by rw [abs_of_pos hω.1]; exact hω.2) 1 one_pos
  filter_upwards [h.half, hmx.eventually (lt_mem_nhds (show -(t * c / 2) < 0 by
    have : 0 < t * c / 2 := by positivity
    linarith))] with n h2 h3
  have h4 : ∫ ω, min (T ω) 1 * min (W n ω) 1 ∂P ≤ 2 * m P T W B n := by
    unfold m
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((h.int n).const_mul 2) ?_
    · filter_upwards [m2, (h.cutW n one_pos).2] with ω a1 a2 using (mul_pos a1.1 a2.1).le
    · filter_upwards [(h.cutW n one_pos).2, h2, h.pT, h.pW n] with ω a2 a3 a4 a5
      have a6 : min (T ω) 1 * min (W n ω) 1 ≤ T ω * W n ω :=
        mul_le_mul (min_le_left _ _) (min_le_left _ _) a2.1.le a4.le
      have a7 := mul_pos a4 a5
      nlinarith [a3.1]
  have h6 : t * c ≤ t * ∫ ω, min (W n ω) 1 ∂P := mul_le_mul_of_nonneg_left (hl n) ht.le
  linarith

/-- **The numerators are nearly products.** -/
theorem approx (h : Fam3 P T W B) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) : ∃ N : ℕ, 1 ≤ N ∧
    ∫ ω, (T ω - min (T ω) N) ∂P ≤ δ ∧ ∀ g : Ω → ℝ, AEMeasurable g P → (∀ᵐ ω ∂P, 0 ≤ g ω ∧ g ω ≤ 1) →
      ∀ᶠ n in atTop, |∫ ω, g ω * (T ω * W n ω * B n ω) ∂P -
        (∫ ω, g ω * min (T ω) N ∂P) * ∫ ω, min (W n ω) N ∂P| ≤ 6 * δ * m P T W B n := by
  obtain ⟨M, hM, hu⟩ := h.up δ hδ
  obtain ⟨c₀, hc₀, hml⟩ := h.mass_ge
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
  obtain ⟨N, hN1, hN2⟩ := ((eventually_ge_atTop (max N₀ 1)).and
    (h.cut_tendsto.eventually (gt_mem_nhds hδ))).exists
  have hN1' : 1 ≤ N := (le_max_right _ _).trans hN1
  have hNM : M ≤ N := hN₀.trans (by exact_mod_cast (le_max_left _ _).trans hN1)
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1'
  refine ⟨N, hN1', hN2.le, fun g hg hg1 => ?_⟩
  obtain ⟨m1, m2⟩ := h.cutT hNp
  have hgT : ∀ᵐ ω ∂P, |g ω * min (T ω) N| ≤ N := by
    filter_upwards [hg1, m2] with ω a1 a2
    rw [abs_of_nonneg (mul_nonneg a1.1 a2.1.le)]
    calc g ω * min (T ω) N ≤ 1 * N := mul_le_mul a1.2 a2.2 a2.1.le zero_le_one
      _ = N := one_mul _
  have hmx := h.mix _ (hg.mul m1) N hgT N hNp
  have hmx' := (tendsto_zero_iff_abs_tendsto_zero _).1 hmx
  filter_upwards [hu, h.half, h.one δ hδ, hml, hmx'.eventually (gt_mem_nhds (show 0 < δ * c₀ by positivity))]
    with n ⟨E, hE, h1, h2⟩ h3 h4 h5 h6
  obtain ⟨w1, w2⟩ := h.cutW n hNp
  set Z : Ω → ℝ := fun ω => T ω * W n ω * B n ω with hZ
  have hZi : Integrable Z P := h.int n
  have hgZ : Integrable (fun ω => g ω * Z ω) P :=
    hZi.bdd_mul (c := 1) hg.aestronglyMeasurable (hg1.mono fun ω a => by
      rw [Real.norm_of_nonneg a.1]; exact a.2)
  have hbdd : Integrable (fun ω => g ω * min (T ω) N * min (W n ω) N) P := by
    refine Integrable.of_bound ((hg.mul m1).mul w1).aestronglyMeasurable (N * N) ?_
    filter_upwards [hgT, w2] with ω a1 a2
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg a2.1.le]
    exact mul_le_mul a1 a2.2 a2.1.le hNp.le
  have hEi : Integrable (Eᶜ.indicator Z) P := hZi.indicator hE.compl
  have hptw : ∀ᵐ ω ∂P, |g ω * Z ω - g ω * min (T ω) N * min (W n ω) N| ≤
      3 * Eᶜ.indicator Z ω + 2 * δ * Z ω := by
    filter_upwards [h1, h3, h4, h.pT, h.pW n, hg1, m2, w2] with ω a1 a2 a3 a4 a5 a6 a7 a8
    have p1 : 0 < T ω * W n ω := mul_pos a4 a5
    have p2 : T ω * W n ω ≤ 2 * Z ω := by simp only [hZ]; nlinarith [a2.1]
    have p3 : 0 < Z ω := by linarith
    have e : g ω * Z ω - g ω * min (T ω) N * min (W n ω) N = g ω * (Z ω - min (T ω) N * min (W n ω) N) := by
      ring
    rw [e, abs_mul, abs_of_nonneg a6.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) a6.2).trans ?_
    by_cases hω : ω ∈ E
    · rw [indicator_of_notMem (by simpa using hω), mul_zero, zero_add]
      obtain ⟨b1, b2⟩ := a1 hω
      rw [min_eq_left (b1.trans hNM), min_eq_left (b2.trans hNM)]
      have : Z ω - T ω * W n ω = T ω * W n ω * (B n ω - 1) := by simp only [hZ]; ring
      rw [this, abs_mul, abs_of_pos p1]
      calc T ω * W n ω * |B n ω - 1| ≤ 2 * Z ω * δ := mul_le_mul p2 a3.le (abs_nonneg _) (by linarith)
        _ = 2 * δ * Z ω := by ring
    · rw [indicator_of_mem (by simpa using hω)]
      have q1 : min (T ω) N * min (W n ω) N ≤ T ω * W n ω :=
        mul_le_mul (min_le_left _ _) (min_le_left _ _) a8.1.le a4.le
      have q2 : 0 < min (T ω) N * min (W n ω) N := mul_pos a7.1 a8.1
      have q3 : 0 ≤ 2 * δ * Z ω := by positivity
      rw [abs_le]; constructor <;> linarith
  have hd : |∫ ω, g ω * Z ω ∂P - ∫ ω, g ω * min (T ω) N * min (W n ω) N ∂P| ≤ 5 * δ * ∫ ω, Z ω ∂P := by
    rw [← integral_sub hgZ hbdd]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ ω, |g ω * Z ω - g ω * min (T ω) N * min (W n ω) N| ∂P
        ≤ ∫ ω, (3 * Eᶜ.indicator Z ω + 2 * δ * Z ω) ∂P :=
          integral_mono_ae (hgZ.sub hbdd).abs ((hEi.const_mul 3).add (hZi.const_mul _)) hptw
      _ = 3 * ∫ ω in Eᶜ, Z ω ∂P + 2 * δ * ∫ ω, Z ω ∂P := by
          rw [integral_add (hEi.const_mul 3) (hZi.const_mul _), integral_const_mul, integral_const_mul,
            integral_indicator hE.compl]
      _ ≤ 5 * δ * ∫ ω, Z ω ∂P := by linarith
  have h7 : |∫ ω, g ω * min (T ω) N * min (W n ω) N ∂P -
      (∫ ω, g ω * min (T ω) N ∂P) * ∫ ω, min (W n ω) N ∂P| ≤ δ * m P T W B n :=
    h6.le.trans (mul_le_mul_of_nonneg_left h5 hδ.le)
  have h8 := abs_sub_le (∫ ω, g ω * Z ω ∂P) (∫ ω, g ω * min (T ω) N * min (W n ω) N ∂P)
    ((∫ ω, g ω * min (T ω) N ∂P) * ∫ ω, min (W n ω) N ∂P)
  have h9 : m P T W B n = ∫ ω, Z ω ∂P := rfl
  rw [h9] at h7 ⊢
  linarith

/-- **Limits of tilted laws.** -/
theorem tendsto (h : Fam3 P T W B) {g : Ω → ℝ} (hg : AEMeasurable g P) (hg1 : ∀ᵐ ω ∂P, 0 ≤ g ω ∧ g ω ≤ 1) :
    0 < ∫ ω, T ω ∂P ∧ Tendsto (fun n => (∫ ω, g ω * (T ω * W n ω * B n ω) ∂P) / m P T W B n) atTop
      (𝓝 ((∫ ω, g ω * T ω ∂P) / ∫ ω, T ω ∂P)) := by
  have hTi := h.integrable
  obtain ⟨m1, m2⟩ := h.cutT one_pos
  set t := ∫ ω, min (T ω) 1 ∂P with ht
  have ht0 : 0 < t := by
    exact h.cut_pos
  set τ := ∫ ω, T ω ∂P with hτ
  have hτt : t ≤ τ := integral_mono_ae (int_bdd m1 m2) hTi (.of_forall fun ω => min_le_left _ _)
  have hτ0 : 0 < τ := ht0.trans_le hτt
  refine ⟨hτ0, ?_⟩
  set α := ∫ ω, g ω * T ω ∂P with hα
  have hgT : Integrable (fun ω => g ω * T ω) P :=
    hTi.bdd_mul (c := 1) hg.aestronglyMeasurable (hg1.mono fun ω a => by
      rw [Real.norm_of_nonneg a.1]; exact a.2)
  have hα0 : 0 ≤ α := integral_nonneg_of_ae ((hg1.and h.pT).mono fun ω a => mul_nonneg a.1.1 a.2.le)
  have hατ : α ≤ τ := integral_mono_ae hgT hTi ((hg1.and h.pT).mono fun ω a =>
    mul_le_of_le_one_left a.2.le a.1.2)
  obtain ⟨c₀, hc₀, hml⟩ := h.mass_ge
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := min (1 / 2) (ε / (2 * (14 / t + 12))) with hδd
  have hK : 0 < 14 / t + 12 := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨N, hN1, hN2, hap⟩ := h.approx hδ (min_le_left _ _)
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨n1, n2⟩ := h.cutT hNp
  have hcNi := int_bdd n1 n2
  filter_upwards [hap g hg hg1, hap (fun _ => 1) aemeasurable_const (.of_forall fun _ => ⟨zero_le_one, le_rfl⟩), hml]
    with n h1 h2 h3
  simp only [one_mul] at h2
  set mn := m P T W B n with hmn
  have hm0 : 0 < mn := hc₀.trans_le h3
  set v := ∫ ω, min (W n ω) N ∂P with hv
  set a := ∫ ω, g ω * (T ω * W n ω * B n ω) ∂P with ha
  set uA := ∫ ω, g ω * min (T ω) N ∂P with huA
  set u := ∫ ω, min (T ω) N ∂P with hu
  have h2' : |mn - u * v| ≤ 6 * δ * mn := h2
  have hv0 : 0 ≤ v := integral_nonneg_of_ae ((h.cutW n hNp).2.mono fun ω hω => hω.1.le)
  have hut : t ≤ u := integral_mono_ae (int_bdd m1 m2) hcNi (.of_forall fun ω =>
    min_le_min_left _ (by exact_mod_cast hN1))
  have hud : τ - u ≤ δ := by rw [hτ, hu, ← integral_sub hTi hcNi]; exact hN2
  have hud0 : 0 ≤ τ - u := sub_nonneg.2 (integral_mono_ae hcNi hTi (.of_forall fun ω => min_le_left _ _))
  have hgc : Integrable (fun ω => g ω * min (T ω) N) P :=
    hcNi.bdd_mul (c := 1) hg.aestronglyMeasurable (hg1.mono fun ω a => by
      rw [Real.norm_of_nonneg a.1]; exact a.2)
  have hAd : α - uA ≤ δ := by
    rw [hα, huA, ← integral_sub hgT hgc]
    refine le_trans (integral_mono_ae (hgT.sub hgc) (hTi.sub hcNi) (hg1.mono fun ω a => ?_)) hN2
    show g ω * T ω - g ω * min (T ω) N ≤ T ω - min (T ω) N
    rw [← mul_sub]
    exact mul_le_of_le_one_left (sub_nonneg.2 (min_le_left _ _)) a.2
  have hAd0 : 0 ≤ α - uA := by
    rw [hα, huA, ← integral_sub hgT hgc]
    refine integral_nonneg_of_ae (hg1.mono fun ω a => ?_)
    show 0 ≤ g ω * T ω - g ω * min (T ω) N
    rw [← mul_sub]
    exact mul_nonneg a.1 (sub_nonneg.2 (min_le_left _ _))
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hv1 : v ≤ 7 * mn / t := by
    rw [le_div_iff₀ ht0]
    have b1 := (abs_le.1 h2').1
    have b2 : v * t ≤ u * v := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hut hv0
    nlinarith
  set ρ := α / τ with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hα0 hτ0.le
  have hρ1 : ρ ≤ 1 := (div_le_one hτ0).2 hατ
  have hρτ : ρ * τ = α := div_mul_cancel₀ _ hτ0.ne'
  have hdu : |uA - ρ * u| ≤ δ := by
    have e : uA - ρ * u = ρ * (τ - u) - (α - uA) := by rw [mul_sub, hρτ]; ring
    have b1 : ρ * (τ - u) ≤ δ := (mul_le_of_le_one_left hud0 hρ1).trans hud
    have b2 : 0 ≤ ρ * (τ - u) := mul_nonneg hρ0 hud0
    rw [e, abs_le]; constructor <;> linarith
  have hfin : |a - ρ * mn| ≤ δ * (14 / t + 12) * mn := by
    have e : a - ρ * mn = (a - uA * v) + (uA - ρ * u) * v - ρ * (mn - u * v) := by ring
    have b1 : |(uA - ρ * u) * v| ≤ δ * (7 * mn / t) := by
      rw [abs_mul, abs_of_nonneg hv0]
      exact mul_le_mul hdu hv1 hv0 hδ.le
    have b2 : |ρ * (mn - u * v)| ≤ 6 * δ * mn := by
      rw [abs_mul, abs_of_nonneg hρ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hρ1).trans h2'
    have b3 : δ * (14 / t + 12) * mn = 2 * (δ * (7 * mn / t)) + 12 * δ * mn := by ring
    have b4 : 0 ≤ δ * (7 * mn / t) := by positivity
    rw [e, b3]
    refine (abs_sub _ _).trans ?_
    have := abs_add_le (a - uA * v) ((uA - ρ * u) * v)
    linarith
  rw [Real.dist_eq]
  have e2 : a / mn - ρ = (a - ρ * mn) / mn := by field_simp
  rw [e2, abs_div, abs_of_pos hm0, div_lt_iff₀ hm0]
  refine hfin.trans_lt (mul_lt_mul_of_pos_right ?_ hm0)
  have hδ3 : δ ≤ ε / (2 * (14 / t + 12)) := min_le_right _ _
  calc δ * (14 / t + 12) ≤ ε / (2 * (14 / t + 12)) * (14 / t + 12) := mul_le_mul_of_nonneg_right hδ3 hK.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end IGBlueprint.Lib.N9_4Fin.Fam3
