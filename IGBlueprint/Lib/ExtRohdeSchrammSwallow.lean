import InteractingSLE.Foundations.SLE.All

/-!
# Every point is swallowed for `κ > 4` ([RS05, Lemma 6.5]), proved

* Interior points: by [RS05, Lemma 7.3] (`ae_forall_sleHull_halfBall_of_four_lt`) the hull `K_1`
  contains a half-neighbourhood of `0`; by scaling `P(z ∈ K_{a²}) = P(z/a ∈ K_1) → 1` as `a → ∞`.
* Real points: `ae_exists_not_alive` (Bessel process of dimension below two), and reflection.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtRohdeSchramm

open QuantumZipper QuantumZipper.RS InteractingSLE

/-- The one-point hull probability depends only on the law of the driving Brownian motion. -/
theorem measure_mem_fwdHull_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hB' : IsBrownianReal B' P') (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    P {ω | z ∈ fwdHull (drive κ B ω) t} = P' {ω | z ∈ fwdHull (drive κ B' ω) t} := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P' :=
    hB'.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨G, hGm, hGc, -, hGbr, hGeq⟩ := exists_good_version0 hB
  obtain ⟨G', hG'm, hG'c, -, hG'br, hG'eq⟩ := exists_good_version0 hB'
  have hS : MeasurableSet {f : CPath | z ∈ fwdHull (drive κ canonBM f) t} :=
    measurableSet_mem_fwdHull_drive continuous_canonBM κ ht (fun r _ => measurable_canonBM r) z
  have h1 : P {ω | z ∈ fwdHull (drive κ B ω) t} =
      P (toCPath G hGc ⁻¹' {f : CPath | z ∈ fwdHull (drive κ canonBM f) t}) := by
    refine measure_congr (hGeq.mono fun ω h => ?_)
    have hdr : drive κ canonBM (toCPath G hGc ω) = drive κ B ω :=
      funext fun s => by simp [drive, h]
    change (z ∈ fwdHull (drive κ B ω) t) = (z ∈ fwdHull _ t)
    rw [hdr]
  have h2 : P' {ω | z ∈ fwdHull (drive κ B' ω) t} =
      P' (toCPath G' hG'c ⁻¹' {f : CPath | z ∈ fwdHull (drive κ canonBM f) t}) := by
    refine measure_congr (hG'eq.mono fun ω h => ?_)
    have hdr : drive κ canonBM (toCPath G' hG'c ω) = drive κ B' ω :=
      funext fun s => by simp [drive, h]
    change (z ∈ fwdHull (drive κ B' ω) t) = (z ∈ fwdHull _ t)
    rw [hdr]
  rw [h1, h2, ← Measure.map_apply (measurable_toCPath hGm hGc) hS,
    ← Measure.map_apply (measurable_toCPath hG'm hG'c) hS,
    map_toCPath_eq hGbr.toIsPreBrownianReal hG'br.toIsPreBrownianReal hGm hG'm hGc hG'c]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Brownian scaling of the one-point hull probability. -/
theorem measure_mem_fwdHull_scale (hB : IsBrownianReal B P) (κ : ℝ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    P {ω | (a : ℂ) * z ∈ fwdHull (drive κ B ω) (a ^ 2)} = P {ω | z ∈ fwdHull (drive κ B ω) 1} := by
  have hBa := hB.smul (Real.toNNReal_pos.2 (show 0 < a ^ 2 by positivity)).ne'
  rw [measure_mem_fwdHull_eq hB hBa κ zero_le_one z]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [drive_scale_eq κ B ω ha, LoewnerAlgebra.mem_fwdHull_scale_iff _ ha zero_le_one, mul_one]

/-- An interior point is almost surely swallowed in finite time. -/
theorem ae_exists_mem_fwdHull (hB : IsBrownianReal B P) {κ : ℝ} (hκ : 4 < κ) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, z ∈ fwdHull (drive κ B ω) n := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨G, hGm, hGc, -, hGbr, hGeq⟩ := exists_good_version0 hB
  set A : ℕ → Set Ω := fun n =>
    {ω | ∀ w ∈ H, ‖w‖ < 1 / ((n : ℝ) + 1) → w ∈ fwdHull (drive κ G ω) 1} with hA
  have hAm : Monotone A := by
    intro m n hmn ω hω w hw hwn
    refine hω w hw (hwn.trans_le ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hAu : P (⋃ n, A n) = 1 := by
    rw [← measure_univ (μ := P)]
    refine measure_congr (eventuallyEqSet_univ.2 ?_)
    filter_upwards [ae_forall_sleHull_halfBall_of_four_lt hGbr hκ] with ω hω
    obtain ⟨ε, hε, h⟩ := hω 1 one_pos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact mem_iUnion.2 ⟨n, fun w hw hwn => h w hw (hwn.trans hn)⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hAm
  rw [hAu] at hlim
  set S : Set Ω := {ω | ∃ n : ℕ, z ∈ fwdHull (drive κ G ω) n} with hS
  have hSm : MeasurableSet S := by
    have : S = ⋃ n : ℕ, {ω | z ∈ fwdHull (drive κ G ω) n} := by ext ω; simp [hS]
    rw [this]
    exact MeasurableSet.iUnion fun n => measurableSet_mem_fwdHull_drive hGc κ n.cast_nonneg
      (fun r _ => hGm r) z
  have hle : ∀ n, (P ∘ A) n ≤ P S := by
    intro n
    set a : ℝ := (‖z‖ + 1) * (n + 1) with ha
    have ha0 : 0 < a := by positivity
    have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0.ne'
    have hw : (a : ℂ) * (z / a) = z := mul_div_cancel₀ z hac
    have hwH : z / a ∈ H := by
      show 0 < (z / a).im
      rw [div_ofReal_im]
      exact div_pos hz ha0
    have hwn : ‖z / (a : ℂ)‖ < 1 / ((n : ℝ) + 1) := by
      rw [norm_div, norm_real, Real.norm_of_nonneg ha0.le, div_lt_div_iff₀ ha0 (by positivity), ha]
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith
    calc P (A n) ≤ P {ω | z / a ∈ fwdHull (drive κ G ω) 1} :=
          measure_mono fun ω hω => hω _ hwH hwn
      _ = P {ω | z ∈ fwdHull (drive κ G ω) (a ^ 2)} := by
          rw [← measure_mem_fwdHull_scale hGbr κ ha0, hw]
      _ ≤ P S := measure_mono fun ω hω => by
          obtain ⟨m, hm⟩ := exists_nat_ge (a ^ 2)
          exact ⟨m, (QuantumZipper.fwdHull_mono (W := drive κ G ω)).1 hm hω⟩
  have h1 : P S = 1 := le_antisymm prob_le_one (le_of_tendsto' hlim hle)
  filter_upwards [(mem_ae_iff_prob_eq_one hSm).2 h1, hGeq] with ω hω heq
  have hdr : drive κ G ω = drive κ B ω := funext fun s => by simp [drive, heq]
  have h2 : ∃ n : ℕ, z ∈ fwdHull (drive κ G ω) n := hω
  rwa [hdr] at h2

/-- A point with no solution on `[0, n]` is swallowed by time `n`. -/
theorem swallowTime_le_of_not_alive {W : ℝ → ℝ} {z : ℂ} {n : ℝ} (hn : 0 ≤ n)
    (h : ¬ ∃ v, IsForwardSol W z n v) : swallowTime W z ≤ ENNReal.ofReal n := by
  refine sSup_le ?_
  rintro _ ⟨T, ⟨-, u, hu⟩, rfl⟩
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hT => h ⟨u, ?_⟩)
  exact QuantumZipper.isForwardSol_restrict hu hn hT.le

/-- A real point other than `0` is almost surely swallowed in finite time. -/
theorem ae_exists_real_not_alive (hB : IsBrownianReal B P) {κ : ℝ} (hκ : 4 < κ) {x : ℝ}
    (hx : x ≠ 0) : ∀ᵐ ω ∂P, ∃ n : ℕ, ¬ ∃ v, IsForwardSol (drive κ B ω) (x : ℂ) n v := by
  have key : ∀ {C : ℝ≥0 → Ω → ℝ}, IsBrownianReal C P → ∀ {y : ℝ}, 0 < y →
      ∀ᵐ ω ∂P, ∃ n : ℕ, ¬ ∃ v, IsForwardSol (drive κ C ω) (y : ℂ) n v := by
    intro C hC y hy
    obtain ⟨G, hGm, hGc, hG0, hGbr, hGeq⟩ := exists_good_version0 hC
    filter_upwards [ae_exists_not_alive hGbr hGm hGc hG0 hκ hy, hGeq] with ω hω heq
    have hdr : drive κ G ω = drive κ C ω := funext fun s => by simp [drive, heq]
    rwa [hdr] at hω
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [key hB.neg (neg_pos.2 h)] with ω ⟨n, hn⟩
    refine ⟨n, fun hv => hn ?_⟩
    have hdr : drive κ (-B) ω = fun t => -drive κ B ω t := by funext t; simp [drive]
    rw [hdr]
    exact exists_isForwardSol_neg_iff.2 hv
  · exact key hB h

/-- **RS Lemma 6.5**, almost sure form. -/
theorem ae_swallowTime_lt_top (hB : IsBrownianReal B P) {κ : ℝ} (hκ : 4 < κ) {z : ℂ}
    (hz : 0 ≤ z.im) (hz0 : z ≠ 0) : ∀ᵐ ω ∂P, swallowTime (drive κ B ω) z < ⊤ := by
  rcases hz.lt_or_eq with h | h
  · filter_upwards [ae_exists_mem_fwdHull hB hκ (show z ∈ H from h)] with ω ⟨n, hn⟩
    exact hn.2.trans_lt ENNReal.ofReal_lt_top
  · have hx : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [← h])
    have hx0 : z.re ≠ 0 := fun h0 => hz0 (by rw [← hx, h0, ofReal_zero])
    filter_upwards [ae_exists_real_not_alive hB hκ hx0] with ω ⟨n, hn⟩
    rw [hx] at hn
    exact (swallowTime_le_of_not_alive n.cast_nonneg hn).trans_lt ENNReal.ofReal_lt_top

/-- **RS Lemma 6.5**, arXiv math/0106036v4, p. 29: if `κ > 4` and `z ∈ ℍ̄ \ {0}`, then
`P[τ(z) < ∞] = 1`. -/
theorem swallowTime_lt_top {κ : ℝ} (hκ : 4 < κ) {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    P {ω | swallowTime (drive κ B ω) z < ⊤} = 1 := by
  rw [← measure_univ (μ := P)]
  exact measure_congr (eventuallyEqSet_univ.2 (ae_swallowTime_lt_top hB hκ hz hz0))

end IGBlueprint.Lib.ExtRohdeSchramm
