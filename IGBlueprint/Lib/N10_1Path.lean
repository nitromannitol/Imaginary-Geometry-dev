import IGBlueprint.Lib.N10_1Params
import IGBlueprint.Lib.N10_1Word
import IGBlueprint.Lib.N10_1Gi

/-!
# Node 10.1: pathwise facts on the marked images

On a path of the integrated evolution of a word with right marks `iR`, `i1`, `i2` at `0`, `x`,
`2x` and a left mark `jL` at `0` (images `R`, `P₁`, `P₂`, `L`), before the lifetime:

* `vR_sub`: the increment of a right image is the integral of `2/(V - W)`;
* `H_anti`: `H = P₁ - R` is nonincreasing (`2/(P₁ - W) ≤ 2/(R - W)` off the null collision set);
* `PL_ge`: `P₁ - L ≥ x` (the right images increase, the left ones decrease), so
  `A = (R - L)/H ≥ x/H - 1`;
* `barrier`: a continuous `f = c + ∫ g` with `c ≥ 0` and `g ≥ 0` a.e. where `f ≤ 0` stays
  nonnegative;
* `N_two`: `P₂ - R ≥ 2 (P₁ - R)`, i.e. `N ≥ 2` (IG.tex 3606, `N' ≥ 0` from `N(0) = 2`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_1

/-- **The barrier.** -/
theorem barrier {f g : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hc : 0 ≤ c) (hg : IntervalIntegrable g volume 0 T)
    (heq : ∀ u ∈ Icc (0 : ℝ) T, f u = c + ∫ r in (0 : ℝ)..u, g r)
    (hpos : ∀ᵐ r ∂volume, r ∈ Icc (0 : ℝ) T → f r ≤ 0 → 0 ≤ g r) : 0 ≤ f T := by
  by_contra hneg
  push_neg at hneg
  set S : Set ℝ := Icc 0 T ∩ f ⁻¹' Ici 0 with hS
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hT⟩, ?_⟩
    show 0 ≤ f 0
    rw [heq 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, add_zero]
    exact hc
  have hSb : BddAbove S := ⟨T, fun u hu => hu.1.2⟩
  have hs₀ : sSup S ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSb
  set s₀ := sSup S with hs₀def
  have hs₀T : s₀ < T := by
    rcases hs₀.1.2.lt_or_eq with h | h
    · exact h
    · have h1 : 0 ≤ f s₀ := hs₀.2
      rw [h] at h1
      linarith
  have hneg' : ∀ r ∈ Ioc s₀ T, f r ≤ 0 := by
    intro r hr
    by_contra hr0
    push_neg at hr0
    have hrS : r ∈ S := ⟨⟨le_trans hs₀.1.1 hr.1.le, hr.2⟩, hr0.le⟩
    exact absurd (le_csSup hSb hrS) (not_le.2 hr.1)
  have hgs : IntervalIntegrable g volume 0 s₀ :=
    hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs₀.1.1 hs₀.1.2))
  have hsub := intervalIntegral.integral_interval_sub_left hg hgs
  have hint : 0 ≤ ∫ r in s₀..T, g r := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hs₀T.le ?_
    have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ s₀ := by
      rw [ae_iff]
      simp
    have hae : ∀ᵐ r ∂volume, r ∈ Icc s₀ T → (0 : ℝ → ℝ) r ≤ g r := by
      filter_upwards [hpos, hne] with r hr hrne hrI
      exact hr ⟨le_trans hs₀.1.1 hrI.1, hrI.2⟩
        (hneg' r ⟨lt_of_le_of_ne hrI.1 (Ne.symm hrne), hrI.2⟩)
    exact (ae_restrict_iff' measurableSet_Icc).2 hae
  have e1 := heq T ⟨hT, le_rfl⟩
  have e2 := heq s₀ hs₀.1
  have h1 : 0 ≤ f s₀ := hs₀.2
  linarith

/-- The algebra of the barrier for `N`. -/
theorem barrier_alg {u v z : ℝ} (hu : 0 < u) (huv : u ≤ v) (hvz : v ≤ z)
    (h : z - 2 * v + u ≤ 0) : 0 ≤ 2 / z - 2 * (2 / v) + 2 / u := by
  have hv : 0 < v := by linarith
  have hz : 0 < z := by linarith
  have hδ : 0 ≤ 2 * v - u - z := by linarith
  have key : 0 ≤ u * v - 2 * u * z + v * z := by
    nlinarith [sq_nonneg (v - u), mul_nonneg hδ hu.le,
      mul_nonneg (sub_nonneg.2 hvz) (sub_nonneg.2 huv)]
  have e : 2 / z - 2 * (2 / v) + 2 / u = 2 * (u * v - 2 * u * z + v * z) / (u * v * z) := by
    have := hu.ne'
    have := hv.ne'
    have := hz.ne'
    first
    | (field_simp; ring)
    | field_simp
  rw [e]
  positivity

section Path

variable {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

theorem lt_of_le_lt {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < ζ) : (s : ℝ≥0∞) < ζ :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) ht

/-- The increment of a right image. -/
theorem vR_sub (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) (i : Fin nR)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < ζ) :
    vR i t - vR i s = ∫ r in (s : ℝ)..t, 2 / (vR i r.toNNReal - w r.toNNReal) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hiR, -, -, hveq, -⟩ := hp
  have hs := lt_of_le_lt hst ht
  rw [hveq t ht i, hveq s hs i, ← intervalIntegral.integral_interval_sub_left
    (N6_2Runs.int_two_div (hiR t ht i)) (N6_2Runs.int_two_div (hiR s hs i))]
  ring

/-- **`H = P₁ - R` is nonincreasing.** -/
theorem H_anti (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (hxo : Monotone xR) {iR i1 : Fin nR} (hx : xR iR ≤ xR i1) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < ζ) : vR i1 t - vR iR t ≤ vR i1 s - vR iR s := by
  have e1 := vR_sub hp i1 hst ht
  have e2 := vR_sub hp iR hst ht
  obtain ⟨-, -, -, -, -, -, -, -, hwv, -, -, hiR, -, -, -, -, hcol, -⟩ := id hp
  have hsub : uIcc (s : ℝ) t ⊆ uIcc 0 t :=
    uIcc_subset_uIcc (mem_uIcc_of_le s.coe_nonneg (NNReal.coe_le_coe.2 hst)) right_mem_uIcc
  have hint1 := (N6_2Runs.int_two_div (hiR t ht i1)).mono_set hsub
  have hintR := (N6_2Runs.int_two_div (hiR t ht iR)).mono_set hsub
  have hle : ∫ r in (s : ℝ)..t, 2 / (vR i1 r.toNNReal - w r.toNNReal) ≤
      ∫ r in (s : ℝ)..t, 2 / (vR iR r.toNNReal - w r.toNNReal) := by
    refine intervalIntegral.integral_mono_ae_restrict (NNReal.coe_le_coe.2 hst) hint1 hintR ?_
    have hae : ∀ᵐ r ∂volume, r ∈ Icc (s : ℝ) t →
        2 / (vR i1 r.toNNReal - w r.toNNReal) ≤ 2 / (vR iR r.toNNReal - w r.toNNReal) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcol iR)] with r hr hrI
      have hr0 : 0 ≤ r := le_trans s.coe_nonneg hrI.1
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hrI.2
      have hrζ : (r.toNNReal : ℝ≥0∞) < ζ := lt_of_le_lt hrt ht
      have hne : w r.toNNReal ≠ vR iR r.toNNReal := fun h => hr ⟨hr0, hrζ, h⟩
      have hpos : 0 < vR iR r.toNNReal - w r.toNNReal :=
        sub_pos.2 (lt_of_le_of_ne (hwv _ hrζ iR) hne)
      have hmono : vR iR r.toNNReal ≤ vR i1 r.toNNReal := vR_mono_x hp hxo hrζ hx
      exact div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
    exact (ae_restrict_iff' measurableSet_Icc).2 hae
  linarith

/-- **`P₁ - L ≥ x`.** -/
theorem PL_ge (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (i1 : Fin nR) (jL : Fin nL) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) :
    xR i1 - xL jL ≤ vR i1 t - vL jL t := by
  have h1 := vR_sub hp i1 (zero_le : (0 : ℝ≥0) ≤ t) ht
  have hL := vR_sub hp.reflect jL (zero_le : (0 : ℝ≥0) ≤ t) ht
  obtain ⟨-, hvL0, hvR0, -, -, -, -, hLw, hwR, -⟩ := id hp
  have hpos1 : 0 ≤ ∫ r in ((0 : ℝ≥0) : ℝ)..t, 2 / (vR i1 r.toNNReal - w r.toNNReal) :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 zero_le) fun r hr => by
      have hrζ : (r.toNNReal : ℝ≥0∞) < ζ :=
        lt_of_le_lt (Real.toNNReal_le_iff_le_coe.2 hr.2) ht
      exact div_nonneg zero_le_two (sub_nonneg.2 (hwR _ hrζ i1))
  have hpos2 : 0 ≤ ∫ r in ((0 : ℝ≥0) : ℝ)..t,
      2 / ((-vL) jL r.toNNReal - (fun t => -w t) r.toNNReal) :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 zero_le) fun r hr => by
      have hrζ : (r.toNNReal : ℝ≥0∞) < ζ :=
        lt_of_le_lt (Real.toNNReal_le_iff_le_coe.2 hr.2) ht
      have := hLw _ hrζ jL
      simp only [Pi.neg_apply]
      exact div_nonneg zero_le_two (by linarith)
  have e1 : vR i1 0 = xR i1 := hvR0 i1
  have e2 : vL jL 0 = xL jL := hvL0 jL
  simp only [Pi.neg_apply] at hL hpos2
  linarith

/-- **`N ≥ 2`**: `P₂ - R ≥ 2 (P₁ - R)` for right marks at `0`, `x`, `2x`. -/
theorem N_two (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (hxo : Monotone xR) {iR i1 i2 : Fin nR} {x : ℝ} (hx : 0 ≤ x) (h0 : xR iR = 0)
    (h1 : xR i1 = x) (h2 : xR i2 = 2 * x) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) :
    2 * (vR i1 t - vR iR t) ≤ vR i2 t - vR iR t := by
  obtain ⟨-, -, hvR0, -, -, hvc, -, -, hwv, -, -, hiR, -, -, hveq, -, hcol, -⟩ := id hp
  set T : ℝ := (t : ℝ) with hTdef
  have hT : 0 ≤ T := t.coe_nonneg
  have hu : ∀ u ∈ Icc (0 : ℝ) T, (u.toNNReal : ℝ≥0∞) < ζ := fun u hu =>
    lt_of_le_lt (Real.toNNReal_le_iff_le_coe.2 hu.2) ht
  set g : ℝ → ℝ := fun r => 2 / (vR i2 r.toNNReal - w r.toNNReal) -
    2 * (2 / (vR i1 r.toNNReal - w r.toNNReal)) + 2 / (vR iR r.toNNReal - w r.toNNReal)
    with hgdef
  set f : ℝ → ℝ := fun u => vR i2 u.toNNReal - 2 * vR i1 u.toNNReal + vR iR u.toNNReal
    with hfdef
  have hint : ∀ u : ℝ, 0 ≤ u → (u.toNNReal : ℝ≥0∞) < ζ → ∀ i : Fin nR,
      IntervalIntegrable (fun r : ℝ => 2 / (vR i r.toNNReal - w r.toNNReal)) volume 0 u :=
    fun u hu0 huζ i => by
      have h := N6_2Runs.int_two_div (hiR u.toNNReal huζ i)
      rwa [Real.coe_toNNReal _ hu0] at h
  have hgi : ∀ u : ℝ, 0 ≤ u → (u.toNNReal : ℝ≥0∞) < ζ → IntervalIntegrable g volume 0 u :=
    fun u hu0 huζ =>
      ((hint u hu0 huζ i2).sub ((hint u hu0 huζ i1).const_mul 2)).add (hint u hu0 huζ iR)
  have hc : xR i2 - 2 * xR i1 + xR iR = 0 := by rw [h0, h1, h2]; ring
  have heq : ∀ u ∈ Icc (0 : ℝ) T, f u = (xR i2 - 2 * xR i1 + xR iR) + ∫ r in (0 : ℝ)..u, g r := by
    intro u huI
    have huζ := hu u huI
    have e : ∀ i : Fin nR, vR i u.toNNReal =
        xR i + ∫ r in (0 : ℝ)..u, 2 / (vR i r.toNNReal - w r.toNNReal) := fun i => by
      have h := hveq u.toNNReal huζ i
      rwa [Real.coe_toNNReal _ huI.1] at h
    simp only [hfdef, hgdef]
    rw [intervalIntegral.integral_add ((hint u huI.1 huζ i2).sub
        ((hint u huI.1 huζ i1).const_mul 2)) (hint u huI.1 huζ iR),
      intervalIntegral.integral_sub (hint u huI.1 huζ i2) ((hint u huI.1 huζ i1).const_mul 2),
      intervalIntegral.integral_const_mul, e i2, e i1, e iR]
    ring
  have hcont : ContinuousOn f (Icc 0 T) :=
    ((N6_2Runs.contOn_Icc (hvc i2) ht).sub
      (continuousOn_const.mul (N6_2Runs.contOn_Icc (hvc i1) ht))).add
      (N6_2Runs.contOn_Icc (hvc iR) ht)
  have hpos : ∀ᵐ r ∂volume, r ∈ Icc (0 : ℝ) T → f r ≤ 0 → 0 ≤ g r := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcol iR)] with r hr hrI hfr
    have hrζ := hu r hrI
    have hne : w r.toNNReal ≠ vR iR r.toNNReal := fun h => hr ⟨hrI.1, hrζ, h⟩
    have hpos : 0 < vR iR r.toNNReal - w r.toNNReal :=
      sub_pos.2 (lt_of_le_of_ne (hwv _ hrζ iR) hne)
    have m1 : vR iR r.toNNReal ≤ vR i1 r.toNNReal :=
      vR_mono_x hp hxo hrζ (by rw [h0, h1]; exact hx)
    have m2 : vR i1 r.toNNReal ≤ vR i2 r.toNNReal :=
      vR_mono_x hp hxo hrζ (by rw [h1, h2]; linarith)
    have hfr' : (vR i2 r.toNNReal - w r.toNNReal) - 2 * (vR i1 r.toNNReal - w r.toNNReal) +
        (vR iR r.toNNReal - w r.toNNReal) ≤ 0 := by
      have : f r ≤ 0 := hfr
      simp only [hfdef] at this
      linarith
    exact barrier_alg hpos (by linarith) (by linarith) hfr'
  have hb := barrier hT hcont (le_of_eq hc.symm) (hgi T hT (by
    rw [hTdef, Real.toNNReal_coe]; exact ht)) heq hpos
  have hf : f T = vR i2 t - 2 * vR i1 t + vR iR t := by
    simp only [hfdef, hTdef, Real.toNNReal_coe]
  rw [hf] at hb
  linarith

end Path

end IGBlueprint.Lib.N10_1
