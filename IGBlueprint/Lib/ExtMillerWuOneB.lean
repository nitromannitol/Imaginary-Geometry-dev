import IGBlueprint.Lib.ExtMillerWuHitB

/-!
# Miller–Wu, interior dimension: the second stage of the one-point lower bound
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
open IGBlueprint.Lib.ExtBeffara
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The parameters of the second stage; `V` bounds the heights. -/
structure StB (κ r η d δ Λ K V : ℝ) : Prop where
  hη : 0 < η
  hη1 : η ≤ 1
  hδ : 0 < δ
  hδ1 : δ < 1
  hd : d = 2 * η * δ
  hdη : 2 * d ≤ η * (8 + κ - 4 * κ * r - 2 * κ * η)
  hK : 0 ≤ K
  hV : 1 ≤ V
  hΛ1 : (2 + K) * V ≤ Λ
  hΛ2 : 2 * ((1 + K) ^ (2 * η) * V ^ d + (2 * d + κ * η) / (2 * d) * V ^ d) ≤ Λ ^ (2 * η)

/-- The excess of the size over the good angle. -/
def fA (Λ δ : ℝ) (x : ℂ × ℝ) : ℝ := ‖x.1‖ - Λ * x.1.im ^ (1 - δ)

variable {κ r η d δ Λ K V : ℝ}

theorem continuous_fA (hδ1 : δ < 1) : Continuous (fA Λ δ) :=
  (continuous_norm.comp continuous_fst).sub (continuous_const.mul
    ((Complex.continuous_im.comp continuous_fst).rpow_const fun _ => Or.inr (by linarith)))

/-- The barrier of the second stage. -/
def barB (κ r η d V : ℝ) : ℂ × ℝ → ℝ :=
  barTest κ r η d ((2 * d + κ * η) / (2 * d)) ((2 * d + κ * η) / (2 * d) * V ^ d)

theorem barB_val {x : ℂ × ℝ} (hx : 0 < x.1.im) : barB κ r η d V x =
    rsTest κ r x * ((‖x.1‖ / x.1.im) ^ (2 * η) * x.1.im ^ d - (2 * d + κ * η) / (2 * d) * x.1.im ^ d +
      (2 * d + κ * η) / (2 * d) * V ^ d) := by
  rw [barB, barTest, genTest_shift_ratio _ _ _ _ _ hx, genTest_shift_im _ _ _ _ hx, rsTest_eq_genTest,
    ← normSq_re_im, ← div_pow, sq_rpow (by positivity)]
  ring

theorem StB.d_pos (h : StB κ r η d δ Λ K V) : 0 < d := by
  rw [h.hd]; have := h.hη; have := h.hδ; positivity

/-- The barrier dominates the angle. -/
theorem StB.bar_ge (h : StB κ r η d δ Λ K V) (hκ : 0 ≤ κ) {x : ℂ × ℝ} (hx : 0 < x.1.im)
    (hV : x.1.im ≤ V) : rsTest κ r x * ((‖x.1‖ / x.1.im) ^ (2 * η) * x.1.im ^ d) ≤
      barB κ r η d V x := by
  rw [barB_val hx]
  refine mul_le_mul_of_nonneg_left ?_ (genTest_nonneg _ _ _ hx)
  have hd := h.d_pos
  have hη := h.hη
  have h1 : (2 * d + κ * η) / (2 * d) * x.1.im ^ d ≤ (2 * d + κ * η) / (2 * d) * V ^ d := by gcongr
  linarith

theorem StB.bar_bad (h : StB κ r η d δ Λ K V) (hκ : 0 ≤ κ) {x : ℂ × ℝ} (hx : 0 < x.1.im)
    (hV : x.1.im ≤ V) (hb : 0 ≤ fA Λ δ x) : Λ ^ (2 * η) * rsTest κ r x ≤ barB κ r η d V x := by
  refine le_trans ?_ (h.bar_ge hκ hx hV)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (genTest_nonneg _ _ _ hx)
  have hη := h.hη
  have hΛ : 0 < Λ := lt_of_lt_of_le (by have := h.hK; have := h.hV; positivity) h.hΛ1
  have h1 : Λ * x.1.im ^ (-δ) ≤ ‖x.1‖ / x.1.im := by
    rw [le_div_iff₀ hx, mul_assoc]
    have e : x.1.im ^ (-δ) * x.1.im = x.1.im ^ (1 - δ) := by
      nth_rewrite 2 [← Real.rpow_one x.1.im]
      rw [← Real.rpow_add hx]; congr 1; ring
    rw [e]
    exact sub_nonneg.1 hb
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 2 * η)
  rw [Real.mul_rpow hΛ.le (by positivity), ← Real.rpow_mul hx.le] at h2
  calc Λ ^ (2 * η) = Λ ^ (2 * η) * x.1.im ^ (-δ * (2 * η)) * x.1.im ^ d := by
        rw [mul_assoc, ← Real.rpow_add hx, h.hd, show -δ * (2 * η) + 2 * η * δ = 0 by ring,
          Real.rpow_zero, mul_one]
    _ ≤ _ := by gcongr

/-- The size at the start of the second stage. -/
theorem norm_start {x : ℂ × ℝ} (h0 : 0 ≤ x.1.re) (hx : 0 < x.1.im)
    (h1 : x.1.re ≤ K * x.1.im) : ‖x.1‖ ≤ (1 + K) * x.1.im := by
  have := Complex.norm_le_abs_re_add_abs_im x.1
  rw [abs_of_nonneg h0, abs_of_pos hx] at this
  linarith

theorem StB.bar_start (h : StB κ r η d δ Λ K V) (hκ : 0 ≤ κ) {x : ℂ × ℝ} (h0 : 0 ≤ x.1.re)
    (hx : 0 < x.1.im) (hV : x.1.im ≤ V) (h1 : x.1.re ≤ K * x.1.im) :
    barB κ r η d V x ≤ Λ ^ (2 * η) / 2 * rsTest κ r x := by
  rw [barB_val hx, mul_comm (Λ ^ (2 * η) / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (genTest_nonneg _ _ _ hx)
  have hη := h.hη
  have hd := h.d_pos
  have h2 := norm_start h0 hx h1
  have h3 : (‖x.1‖ / x.1.im) ^ (2 * η) ≤ (1 + K) ^ (2 * η) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rwa [div_le_iff₀ hx]
  have h4 : x.1.im ^ d ≤ V ^ d := Real.rpow_le_rpow hx.le hV hd.le
  have h5 : (‖x.1‖ / x.1.im) ^ (2 * η) * x.1.im ^ d ≤ (1 + K) ^ (2 * η) * V ^ d := by
    have := h.hK; gcongr
  have h6 : 0 ≤ (2 * d + κ * η) / (2 * d) * x.1.im ^ d := by positivity
  have := h.hΛ2
  linarith

/-- At the start of the second stage the angle is strictly good. -/
theorem StB.fA_start (h : StB κ r η d δ Λ K V) {x : ℂ × ℝ} (h0 : 0 ≤ x.1.re)
    (hx : 0 < x.1.im) (hV : x.1.im ≤ V) (h1 : x.1.re ≤ K * x.1.im) : x.1.im + fA Λ δ x ≤ 0 := by
  have h2 := norm_start h0 hx h1
  have h3 : x.1.im ≤ V * x.1.im ^ (1 - δ) := by
    have e : x.1.im = x.1.im ^ δ * x.1.im ^ (1 - δ) := by
      rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
    have h9 : x.1.im ^ δ ≤ V := (Real.rpow_le_rpow hx.le hV h.hδ.le).trans
        ((Real.rpow_le_rpow_of_exponent_le h.hV h.hδ1.le).trans_eq (Real.rpow_one _))
    exact e.le.trans (mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg hx.le _))
  have h4 := mul_le_mul_of_nonneg_right h.hΛ1 (Real.rpow_nonneg hx.le (1 - δ))
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith [h.hK] : 0 ≤ 2 + K)
  unfold fA
  nlinarith

section prob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {z : ℂ} {N : ℝ≥0} {σ : Ω → ℝ≥0}

/-- The end of the second stage. -/
def tau2 (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (Λ δ : ℝ) (σ : Ω → ℝ≥0) (N : ℝ≥0) : Ω → ℝ≥0 :=
  rhoA (rsProc κ B z) σ (fA Λ δ) z.im N

/-- The event that the first stage ends at the ratio `K`. -/
def evA (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (K : ℝ) (σ : Ω → ℝ≥0) : Set Ω :=
  {ω | (rsProc κ B z (σ ω) ω).1.re ≤ K * (rsProc κ B z (σ ω) ω).1.im}

/-- The event that moreover the angle stays good until the final time. -/
def evB (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (K Λ δ : ℝ) (σ : Ω → ℝ≥0) (N : ℝ≥0) : Set Ω :=
  evA κ B z K σ ∩ {ω | tau2 κ B z Λ δ σ N ω = N ∧ fA Λ δ (rsProc κ B z N ω) ≤ 0}

theorem Gb.im_le_yU (h : Gb P B) (hz : 0 < z.im) (hz1 : z.im ≤ 1) (ω : Ω) {t : ℝ≥0} (ht : t ≤ N) :
    (rsProc κ B z t ω).1.im ≤ yU N := by
  refine (SLE8.im_revMap_mem_Icc (h.dc κ ω) hz t.coe_nonneg).2.trans (Real.sqrt_le_sqrt ?_)
  have : (t : ℝ) ≤ N := ht
  nlinarith

/-- **The second stage.** -/
theorem Gb.stage_two (h : Gb P B) (hκ : 0 < κ) (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hr : 0 ≤ r)
    (ha : 0 ≤ rsLam κ r) (hB : StB κ r η d δ Λ K (yU N))
    (hσ : IsStoppingTime h.fl fun ω => (σ ω : WithTop ℝ≥0)) (hσN : ∀ ω, σ ω ≤ N) {R : ℝ}
    (hR : ∀ ω, ‖(rsProc κ B z (σ ω) ω).1‖ ≤ R) (hre : ∀ ω, 0 ≤ (rsProc κ B z (σ ω) ω).1.re) :
    ∫⁻ ω, (evA κ B z K σ).indicator 1 ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (σ ω) ω)) ∂P ≤
      2 * ∫⁻ ω, (evB κ B z K Λ δ σ N).indicator 1 ω *
        ENNReal.ofReal (rsTest κ r (rsProc κ B z N ω)) ∂P := by
  have hPp : IsProbabilityMeasure P := h.bm.isGaussianProcess.isProbabilityMeasure
  have dy := h.dyn_one κ hz
  have hf := continuous_fA (Λ := Λ) hB.hδ1
  set ρ : Ω → ℝ≥0 := tau2 κ B z Λ δ σ N with hρd
  have hρ : IsStoppingTime h.fl fun ω => (ρ ω : WithTop ℝ≥0) := dy.rhoA_st hσ hf
  have hsp := fun ω => dy.rhoA_spec (σ := σ) (f := fA Λ δ) hf hσN hz ω
  have hρN : ∀ ω, ρ ω ≤ N := fun ω => (hsp ω).2.1
  have hσρ : ∀ ω, σ ω ≤ ρ ω := fun ω => (hsp ω).1
  have him : ∀ ω (t : ℝ≥0), z.im ≤ (rsProc κ B z t ω).1.im := fun ω t =>
    im_le_im_revMap _ (h.dc κ ω) z hz t.coe_nonneg
  have him0 : ∀ ω (t : ℝ≥0), 0 < (rsProc κ B z t ω).1.im := fun ω t => hz.trans_le (him ω t)
  have him1 : ∀ ω (t : ℝ≥0), t ≤ N → (rsProc κ B z t ω).1.im ≤ yU N := fun ω t ht =>
    h.im_le_yU hz hz1 ω ht
  have hnn : ∀ ω (t : ℝ≥0), 0 ≤ rsTest κ r (rsProc κ B z t ω) := fun ω t =>
    genTest_nonneg _ _ _ (him0 ω t)
  have hU := one_le_yU N.coe_nonneg
  have hΛ : 0 < Λ := lt_of_lt_of_le (by have := hB.hK; positivity) hB.hΛ1
  have hη := hB.hη
  have hUσ := dy.stop_meas hσ
  have hUρ := dy.stop_meas' hρ
  have hS1 : MeasurableSet[hσ.measurableSpace] (evA κ B z K σ) := measurableSet_le
    (Complex.measurable_re.comp (measurable_fst.comp hUσ))
    ((Complex.measurable_im.comp (measurable_fst.comp hUσ)).const_mul K)
  have hζ : Measurable[hσ.measurableSpace] ((evA κ B z K σ).indicator (1 : Ω → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hS1
  have hζ1 : ∀ ω, (evA κ B z K σ).indicator (1 : Ω → ℝ≥0∞) ω ≤ 1 := fun ω =>
    indicator_le_self' (fun _ _ => zero_le) ω
  -- the first point stays in a bounded region
  have hbd : ∀ ω (t : ℝ≥0), σ ω ≤ t → t ≤ ρ ω → ‖(rsProc κ B z t ω).1‖ ≤ 1 + R + Λ * yU N := by
    intro ω t h1 h2
    have h3 := (hsp ω).2.2.1 t h1 h2
    have hYp : (rsProc κ B z t ω).1.im ^ (1 - δ) ≤ yU N :=
      (Real.rpow_le_rpow (him0 ω t).le (him1 ω t (h2.trans (hρN ω))) (by linarith [hB.hδ1])).trans
        ((Real.rpow_le_rpow_of_exponent_le hU (by linarith [hB.hδ])).trans_eq (Real.rpow_one _))
    have h4 : fA Λ δ (rsProc κ B z (σ ω) ω) ≤ R := by
      have : 0 ≤ Λ * (rsProc κ B z (σ ω) ω).1.im ^ (1 - δ) :=
        mul_nonneg hΛ.le (Real.rpow_nonneg (him0 ω _).le _)
      unfold fA; linarith [hR ω]
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR ω)
    have h5 : fA Λ δ (rsProc κ B z t ω) ≤ 1 + R := h3.trans (max_le (by linarith) (by linarith))
    unfold fA at h5
    nlinarith
  have b1 := h.sample_lower hκ.le r hz hσ hρ hσρ hρN (fun ω t h1 h2 =>
    rsTest_le hκ.le hr ha hz (him ω t) (hbd ω t h1 h2) (h.clock_le hz ω (h2.trans (hρN ω)))) hζ hζ1
  have hbm : Measurable (barB κ r η d (yU N)) := by
    unfold barB barTest genTest rsTest; fun_prop
  have b2 := dy.super_mul (K := {x : ℂ × ℝ | z.im ≤ x.1.im}) (h.one_zero κ hz)
      isOpen_rsDom (isClosed_le continuous_const (Complex.continuous_im.comp continuous_fst))
      (fun x hx => hz.trans_le hx) (contDiffOn_barTest κ r η d _ _) (fun ω t _ => him ω t) hσ hρ
      hσρ hρN
      (fun ω t _ ht => le_trans (mul_nonneg (hnn ω t) (by have := him0 ω t; positivity))
        (hB.bar_ge hκ.le (him0 ω t) (him1 ω t (ht.trans (hρN ω)))))
      (fun ω t _ ht => dynkinGen_barTest_le hκ hη hB.hη1 hB.d_pos hB.hdη rfl (him0 ω t) (him ω t))
      hbm hζ
  have hMρ : Measurable fun ω => ENNReal.ofReal (rsTest κ r (rsProc κ B z (ρ ω) ω)) :=
    ((measurable_rsTest κ r).comp hUρ).ennreal_ofReal
  have hMσ : Measurable fun ω => ENNReal.ofReal (rsTest κ r (rsProc κ B z (σ ω) ω)) :=
    ((measurable_rsTest κ r).comp (dy.stop_meas' hσ)).ennreal_ofReal
  have hζm : Measurable ((evA κ B z K σ).indicator (1 : Ω → ℝ≥0∞)) :=
    hζ.mono hσ.measurableSpace_le le_rfl
  have hLp : 0 < Λ ^ (2 * η) := by positivity
  set ζ : Ω → ℝ≥0∞ := (evA κ B z K σ).indicator (1 : Ω → ℝ≥0∞) with hζd
  -- the barrier at the start
  have b3 : ∫⁻ ω, ζ ω * ENNReal.ofReal (barB κ r η d (yU N) (rsProc κ B z (σ ω) ω)) ∂P ≤
      ENNReal.ofReal (Λ ^ (2 * η) / 2) *
        ∫⁻ ω, ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (σ ω) ω)) ∂P := by
    have hm3 : Measurable fun ω => ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (σ ω) ω)) :=
      hζm.mul hMσ
    rw [← lintegral_const_mul _ hm3]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ evA κ B z K σ
    · simp only [hζd, indicator_of_mem hω, Pi.one_apply, one_mul]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hB.bar_start hκ.le (hre ω) (him0 ω _) (him1 ω _ (hσN ω)) hω)
    · simp only [hζd, indicator_of_notMem hω, zero_mul]; exact zero_le
  -- splitting at the end
  have hpt : ∀ ω, ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (ρ ω) ω)) ≤
      (evB κ B z K Λ δ σ N).indicator 1 ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z N ω)) +
        ENNReal.ofReal (1 / Λ ^ (2 * η)) *
          (ζ ω * ENNReal.ofReal (barB κ r η d (yU N) (rsProc κ B z (ρ ω) ω))) := fun ω => by
    by_cases hω : ω ∈ evA κ B z K σ
    swap
    · simp only [hζd, indicator_of_notMem hω, zero_mul]; exact zero_le
    by_cases h2 : ω ∈ evB κ B z K Λ δ σ N
    · have h3 : ρ ω = N := h2.2.1
      rw [indicator_of_mem h2, h3]
      simp only [hζd, indicator_of_mem hω]
      exact le_self_add
    · refine le_add_left ?_
      simp only [hζd, indicator_of_mem hω, Pi.one_apply, one_mul]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 0 ≤ fA Λ δ (rsProc κ B z (ρ ω) ω) := by
        rcases (hsp ω).2.2.2 with h4 | h4
        · exact h4
        · have h5 : ρ ω = N := h4
          by_contra h6
          rw [h5] at h6
          exact h2 ⟨hω, h5, (not_le.1 h6).le⟩
      have h4 := hB.bar_bad hκ.le (him0 ω (ρ ω)) (him1 ω _ (hρN ω)) h3
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hLp]
      linarith
  have hbρ : Measurable fun ω => ζ ω *
      ENNReal.ofReal (barB κ r η d (yU N) (rsProc κ B z (ρ ω) ω)) :=
    hζm.mul (hbm.comp hUρ).ennreal_ofReal
  have b4 := b1.trans (lintegral_mono hpt)
  rw [lintegral_add_right _ (hbρ.const_mul _), lintegral_const_mul _ hbρ] at b4
  set I := ∫⁻ ω, ζ ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (σ ω) ω)) ∂P with hI
  have hIfin : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ω, ENNReal.ofReal (Real.exp (rsLam κ r *
      (2 / z.im ^ 2 * N)) * z.im ^ (-gg κ r) * R ^ (2 * r)) ∂P) (by simp) (lintegral_mono fun ω => ?_)
    calc _ ≤ 1 * ENNReal.ofReal _ := mul_le_mul' (hζ1 ω) (ENNReal.ofReal_le_ofReal
          (rsTest_le hκ.le hr ha hz (him ω _) (hR ω) (h.clock_le hz ω (hσN ω))))
      _ = _ := one_mul _
  have b5 : ENNReal.ofReal (1 / Λ ^ (2 * η)) *
      ∫⁻ ω, ζ ω * ENNReal.ofReal (barB κ r η d (yU N) (rsProc κ B z (ρ ω) ω)) ∂P ≤ I / 2 := by
    refine (mul_le_mul' le_rfl (b2.trans b3)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show 1 / Λ ^ (2 * η) * (Λ ^ (2 * η) / 2) = 2⁻¹ by field_simp,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.div_eq_inv_mul]
    norm_num
  have b6 := b4.trans (add_le_add le_rfl b5)
  have b7 : I / 2 + I / 2 ≤ _ + I / 2 := (ENNReal.add_halves I).le.trans b6
  have b8 := (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hIfin (by norm_num))).1 b7
  calc I = 2 * (I / 2) := (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
    _ ≤ _ := mul_le_mul' le_rfl b8

end prob

end IGBlueprint.Lib.ExtMillerWu
