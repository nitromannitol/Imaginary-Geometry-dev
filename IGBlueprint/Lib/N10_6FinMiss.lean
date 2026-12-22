import IGBlueprint.Lib.N10_5Expo
import IGBlueprint.Lib.N10_6FinPath
import IGBlueprint.Lib.N10_6FinNoise
import IGBlueprint.Lib.N10_6FinBm

/-!
# Node 10.6, part A: a balanced scale is missed with small probability

`miss_run`: along every run of a word with weights `l`, `r` whose marks lie in `[-b, b]`, the
event that the lifetime is infinite and that no positive time has width in `(b √R, R b / 2)` and
both gaps at least `ε` times the width has probability at most `C R^{-1/4}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint

/-- The sum of the absolute weights. -/
def absSum (l : List ℝ) : ℝ := (l.map fun x => |x|).sum

theorem absSum_nonneg (l : List ℝ) : 0 ≤ absSum l :=
  List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg y

theorem sum_abs_get (l : Marks) : ∑ i : Fin l.length, |(l.get i).2| = absSum (l.map Prod.snd) := by
  induction l with
  | nil => simp [absSum]
  | cons a l ih =>
    simp only [List.length_cons, Fin.sum_univ_succ]
    have : ∑ i : Fin l.length, |((a :: l).get i.succ).2| = ∑ i : Fin l.length, |(l.get i).2| := rfl
    rw [this, ih]
    simp [absSum]

theorem sum_ρL {w : Word} {l r : List ℝ} (h : w.hasWeights l r) : ∑ i, w.ρL i = l.sum := by
  show ∑ i : Fin w.left.length, (w.left.get i).2 = l.sum
  rw [N10_5.sum_get_snd', h.1]

/-- The constant `ε`. -/
theorem exists_eps {p c D M : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hD : 0 < D) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ε * M ≤ p ∧ Real.sqrt ε * (c + D) ≤ p / 2 := by
  have hcD : 0 < c + D := by linarith
  refine ⟨min (1 / 8) (min (p / M) ((p / 2 / (c + D)) ^ 2)), by positivity, min_le_left _ _, ?_, ?_⟩
  · calc _ ≤ p / M * M :=
        mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hM.le
      _ = p := by field_simp
  · calc _ ≤ Real.sqrt ((p / 2 / (c + D)) ^ 2) * (c + D) :=
        mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_right _ _))) hcD.le
      _ = p / 2 := by
        rw [Real.sqrt_sq (by positivity)]
        field_simp

/-- The number of scales between `4^0` and `x`. -/
theorem exists_scales {x : ℝ} (hx : 1 ≤ x) :
    ∃ N : ℕ, (4 : ℝ) ^ N ≤ x ∧ Real.exp (-N) ≤ 2 / Real.sqrt x := by
  obtain ⟨N, h1, h2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 4)
  refine ⟨N, h1, ?_⟩
  have hx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have h3 : Real.sqrt x ≤ 2 ^ (N + 1) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact h2.le
  have h4 : (2 : ℝ) ^ N ≤ Real.exp N := by
    have h := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by
      have := Real.add_one_le_exp (1 : ℝ); linarith) N
    rwa [← Real.exp_nat_mul, mul_one] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hx0]
  rw [pow_succ] at h3
  linarith

/-- **The probability of the two noise events.** -/
theorem noise_events {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (hB : InteractingSLE.IsFilteredBrownianReal 𝓕 B P)
    {H L m : ℝ} (hH : 0 < H) (hHL : H ≤ L) (hm : 0 < m) :
    P {ω | Continuous (fun t => B t ω) ∧ ∃ T : ℝ, 0 ≤ T ∧
        (∀ t, H ^ 2 ≤ t → t ≤ T → 3 * Real.sqrt t ≤ B t.toNNReal ω) ∧ m * L < B T.toNNReal ω} ≤
      ENNReal.ofReal ((2 + 2 / m) * Real.sqrt (H / L)) := by
  have hL : 0 < L := hH.trans_le hHL
  obtain ⟨N, hN1, hN2⟩ := exists_scales ((one_le_div hH).2 hHL)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show H * L < 2 * (H * L) by nlinarith [mul_pos hH hL])
  have hq0 : (0 : ℝ) < q := (mul_pos hH hL).trans hq1
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  set q' : ℚ≥0 := ⟨q, hq0'.le⟩ with hq'
  have hqc : (((q' : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [hq']
    rfl
  set t₀ : ℝ≥0 := (H ^ 2).toNNReal with ht₀
  have ht₀c : (t₀ : ℝ) = H ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have ht₀0 : 0 < t₀ := Real.toNNReal_pos.2 (by positivity)
  have hsub : {ω | Continuous (fun t => B t ω) ∧ ∃ T : ℝ, 0 ≤ T ∧
        (∀ t, H ^ 2 ≤ t → t ≤ T → 3 * Real.sqrt t ≤ B t.toNNReal ω) ∧ m * L < B T.toNNReal ω} ⊆
      {ω | ∀ n ≤ N, 3 * Real.sqrt (tm t₀ n) ≤ B (tm t₀ n) ω} ∪
        {ω | Continuous (fun t => B t ω) ∧ ∃ t : ℝ≥0, t < q' ∧ m * L < |B t ω|} := by
    rintro ω ⟨hc, T, hT0, h1, h2⟩
    rcases le_or_gt (H * L) T with hT | hT
    · left
      intro n hn
      have htc : ((tm t₀ n : ℝ≥0) : ℝ) = 4 ^ n * H ^ 2 := by
        unfold tm; push_cast; rw [ht₀c]
      have h41 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      have h42 : (4 : ℝ) ^ n ≤ L / H := (pow_le_pow_right₀ (by norm_num) hn).trans hN1
      have := h1 (tm t₀ n : ℝ≥0) (by rw [htc]; nlinarith [sq_nonneg H]) (by
        rw [htc]
        refine le_trans ?_ hT
        calc (4 : ℝ) ^ n * H ^ 2 ≤ L / H * H ^ 2 := mul_le_mul_of_nonneg_right h42 (sq_nonneg _)
          _ = H * L := by field_simp)
      rwa [Real.toNNReal_coe] at this
    · right
      refine ⟨hc, T.toNNReal, ?_, h2.trans_le (le_abs_self _)⟩
      rw [← NNReal.coe_lt_coe, hqc, Real.coe_toNNReal _ hT0]
      exact hT.trans hq1
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hq'0 : 0 < q' := by exact_mod_cast hq0'
  refine (add_le_add (scales_le hB ht₀0 N) (max_le hB hq'0 (by positivity : 0 < m * L))).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_mul]
  refine add_le_add (hN2.trans_eq ?_) ?_
  · rw [Real.sqrt_div hL.le, Real.sqrt_div hH.le]
    field_simp
  · rw [hqc, div_le_iff₀ (by positivity)]
    have h1 : 2 / m * Real.sqrt (H / L) * (m * L) = 2 * (Real.sqrt (H / L) * L) := by field_simp
    rw [h1]
    have h2 : Real.sqrt (H / L) * L = Real.sqrt (H * L) := by
      rw [← Real.sqrt_sq hL.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]
      congr 1
      field_simp
    rw [h2]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_pos hH hL]

/-- `√(2/√R) = √2 R^{-1/4}`. -/
theorem sqrt_ratio {R : ℝ} (hR : 0 < R) :
    Real.sqrt (2 / Real.sqrt R) = Real.sqrt 2 * R ^ (-(1 / 4 : ℝ)) := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_eq_rpow (Real.sqrt R), Real.sqrt_eq_rpow R,
    ← Real.rpow_mul hR.le, Real.rpow_neg hR.le, div_eq_mul_inv]
  norm_num

/-- **A balanced scale is missed with small probability** along every run. -/
theorem miss_run {k : ℝ} (hk : 0 < k) {l r : List ℝ} (hl : -2 < l.sum) (hr : -2 < r.sum) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 0 < C ∧ ∀ w : Word, w.hasWeights l r →
      ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R →
      ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
        e.law {ω | (X ω).life = ⊤ ∧ ∀ t : ℝ, 0 < t →
          ¬ Good (X ω).toDrive.realDriver b ε (b * Real.sqrt R) (R * b / 2) t} ≤
          ENNReal.ofReal (C * R ^ (-(1 / 4 : ℝ))) := by
  set p : ℝ := min (1 + r.sum / 2) (1 + l.sum / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by linarith)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  set A : ℝ := absSum l + absSum r with hA
  have hA0 : 0 ≤ A := add_nonneg (absSum_nonneg l) (absSum_nonneg r)
  set D : ℝ := 2 + |l.sum| + |r.sum| + A with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ := exists_eps (c := 3 * Real.sqrt k)
    (M := 8 * (1 + |l.sum| + |r.sum|)) hp0 (by positivity) hD0 (by positivity)
  set m : ℝ := p / (8 * Real.sqrt k) with hm
  have hm0 : 0 < m := by positivity
  set R₀ : ℝ := (3 + 8 * D / p) ^ 2 with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  refine ⟨ε, 2 * ((2 + 2 / m) * Real.sqrt 2) + R₀ ^ (1 / 4 : ℝ), hε, hε1, by positivity,
    fun w hw b R hb hmark hR e X hX => ?_⟩
  have hR0 : 0 < R := by linarith
  have hprob : IsProbabilityMeasure e.law := by
    obtain ⟨-, ⟨F, B, hE⟩, -⟩ := hX
    exact hE.1
  rcases lt_or_ge R R₀ with hlt | hge
  · -- small `R`
    refine (prob_le_one (μ := e.law)).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ R₀ ^ (1 / 4 : ℝ) * R ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hR0.le hlt.le (by norm_num)
    have h2 : 0 ≤ 2 * ((2 + 2 / m) * Real.sqrt 2) * R ^ (-(1 / 4 : ℝ)) := by positivity
    rw [add_mul]
    linarith
  have hsR : 3 + 8 * D / p ≤ Real.sqrt R := Real.le_sqrt_of_sq_le hge
  have hDp : 0 < 8 * D / p := by positivity
  have hRs : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR0.le
  have hsR0 : 0 < Real.sqrt R := by linarith
  set H : ℝ := b * Real.sqrt R with hH
  set L : ℝ := R * b / 2 with hL
  have hbH : b ≤ H := by rw [hH]; nlinarith
  have hH2 : 2 * b < H := by rw [hH]; nlinarith
  have hH0 : 0 < H := by linarith
  have hHL' : H / L = 2 / Real.sqrt R := by
    rw [hH, hL, div_eq_div_iff (by positivity) hsR0.ne']
    linear_combination b * hRs
  have hL0 : 0 < L := by positivity
  have hDH : D * H ≤ p / 4 * L := by
    have h1 : 8 * D ≤ p * Real.sqrt R := by
      have h2 : 8 * D / p ≤ Real.sqrt R := by linarith
      rw [div_le_iff₀ hp0] at h2
      linarith
    have e1 : p / 4 * L = p * Real.sqrt R / 8 * H := by
      rw [hH, hL]
      linear_combination (-(p * b / 8)) * hRs
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith) hH0.le
  have hHL : H < L := by
    have h1 : H / L < 1 := by
      rw [hHL', div_lt_one hsR0]; linarith
    exact (div_lt_one hL0).1 h1
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hX
  set S : (ℝ≥0 → e.space → ℝ) → Set e.space := fun B => {ω | Continuous (fun t => B t ω) ∧
    ∃ T : ℝ, 0 ≤ T ∧ (∀ t, H ^ 2 ≤ t → t ≤ T → 3 * Real.sqrt t ≤ B t.toNNReal ω) ∧
      m * L < B T.toNNReal ω} with hS
  have hmain : e.law {ω | (X ω).life = ⊤ ∧ ∀ t : ℝ, 0 < t →
      ¬ Good (X ω).toDrive.realDriver b ε H L t} ≤ e.law (S B ∪ S (-B)) := by
    refine measure_mono_ae ?_
    filter_upwards [hE.2.2.2.2, hae, hE.1.1.cont] with ω hpath hfg hcB
    rintro ⟨hlife, hno⟩
    have hlife' : (Drive.life ∘ Stage.toDrive ∘ X) ω = ⊤ := hlife
    rw [hlife'] at hpath
    have hWc : Continuous (X ω).W := hfg.1.1
    have hWr : Continuous (X ω).toDrive.realDriver := hWc.comp continuous_real_toNNReal
    have hW0 : (X ω).toDrive.realDriver 0 = 0 := by
      show (X ω).W (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero]; exact hpath.1
    have hnoise := noise_eq (b := b) hWc hpath hb.le
      (fun i => (abs_le.1 (hmark _ (mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)))).1)
      (fun i => (abs_le.1 (hmark _ (mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)))).2)
    have hAe : ∑ i, |w.ρL i| + ∑ i, |w.ρR i| = A := by
      rw [hA, ← hw.1, ← hw.2, ← sum_abs_get, ← sum_abs_get]; rfl
    rw [hAe, sum_ρL hw, N10_5.sum_ρR hw] at hnoise
    obtain ⟨T, hT0, hT⟩ := path_bad (p := p) (A := A) (c := 3 * Real.sqrt k) (D := D)
      (β := fun t => Real.sqrt k * B t.toNNReal ω) hWr hW0 hb hH2 hHL hl hr hε hε1
      (min_le_left _ _) (min_le_right _ _) hε2 (by positivity) hA0 le_rfl hε3
      (fun t ht => by
        have h1 := hnoise t.toNNReal
        rw [Real.coe_toNNReal t ht] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hbH hA0)) hno
    have hmL : Real.sqrt k * (m * L) < p / 2 * L - D * H := by
      have : Real.sqrt k * (m * L) = p / 8 * L := by rw [hm]; field_simp
      rw [this]
      nlinarith [mul_pos hp0 hL0]
    rcases hT with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨hcB, T, hT0, fun t ht1 ht2 => ?_, ?_⟩
      · have := h1 t ht1 ht2
        refine le_of_mul_le_mul_left ?_ hsk
        linarith
      · exact lt_of_mul_lt_mul_left (hmL.trans_le h2) hsk.le
    · refine Or.inr ⟨hcB.neg, T, hT0, fun t ht1 ht2 => ?_, ?_⟩
      · have := h1 t ht1 ht2
        refine le_of_mul_le_mul_left ?_ hsk
        show _ ≤ Real.sqrt k * -B t.toNNReal ω
        linarith
      · refine lt_of_mul_lt_mul_left ((hmL.trans_le h2).trans_eq ?_) hsk.le
        show -(Real.sqrt k * B T.toNNReal ω) = Real.sqrt k * -B T.toNNReal ω
        ring
  refine hmain.trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (noise_events hE.1 hH0 hHL.le hm0)
    (noise_events (InteractingSLE.IsFilteredBrownianReal.neg hE.1) hH0 hHL.le hm0)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hHL', sqrt_ratio hR0, add_mul]
  have : 0 ≤ R₀ ^ (1 / 4 : ℝ) * R ^ (-(1 / 4 : ℝ)) := by positivity
  linarith

end IGBlueprint.Lib.N10_6Fin
