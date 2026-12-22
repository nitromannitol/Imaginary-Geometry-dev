import IGBlueprint.Lib.ExtMillerWuOne

/-!
# Miller–Wu, interior dimension: the first stage, carried out
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
open IGBlueprint.Lib.ExtBeffara
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ : ℝ}
  {z : ℂ} {N : ℝ≥0} {r K p μ Θ : ℝ}

/-- The size of the point, weighted with the clock. -/
def szL (p μ : ℝ) (x : ℂ × ℝ) : ℝ := ‖x.1‖ ^ (2 * p) * Real.exp (μ * x.2)

theorem continuous_szL (hp : 0 < p) : Continuous (szL p μ) :=
  ((continuous_norm.comp continuous_fst).rpow_const fun _ => Or.inr (by linarith)).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd))

/-- The set where the first stage stops. -/
def C1 (K p μ Θ : ℝ) : Set (ℂ × ℝ) := {x | x.1.re ≤ K * x.1.im} ∪ {x | Θ ≤ szL p μ x}

theorem isClosed_C1 (hp : 0 < p) : IsClosed (C1 K p μ Θ) :=
  (isClosed_le (Complex.continuous_re.comp continuous_fst)
    (continuous_const.mul (Complex.continuous_im.comp continuous_fst))).union
    (isClosed_le continuous_const (continuous_szL hp))

/-- The end of the first stage. -/
def tau1 (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (z : ℂ) (K p μ Θ : ℝ) (N : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (rsProc κ B z) (C1 K p μ Θ) 0 N ω

theorem Gb.tau1_st (h : Gb P B) (hz : 0 < z.im) (hp : 0 < p) :
    IsStoppingTime h.fl fun ω => (tau1 κ B z K p μ Θ N ω : WithTop ℝ≥0) :=
  (h.dyn_one κ hz).hit_st (isClosed_C1 hp) N

/-- The state during the first stage. -/
theorem Gb.tau1_path (h : Gb P B) (hz : 0 < z.im) (hA : StA κ r K p μ) (hx : K * z.im ≤ z.re)
    (hΘz : 2 * ‖z‖ ^ (2 * p) ≤ Θ) (ω : Ω) {s : ℝ≥0} (hs : s ≤ tau1 κ B z K p μ Θ N ω) :
    K * (rsProc κ B z s ω).1.im ≤ (rsProc κ B z s ω).1.re ∧ 0 ≤ (rsProc κ B z s ω).2 ∧
      szL p μ (rsProc κ B z s ω) ≤ Θ := by
  have hc := (h.dyn_one κ hz).cont ω
  obtain ⟨-, h2, -⟩ := hit_spec (isClosed_C1 (K := K) (μ := μ) (Θ := Θ) hA.hp) hc N
  have hn : 0 < ‖z‖ := hz.trans_le (Complex.im_le_norm _)
  have hz0 := h.one_zero κ (show z ∈ H from hz) ω
  have ev : ∀ {f : ℂ × ℝ → ℝ}, Continuous f → f (z, 0) ≤ 0 →
      (∀ x ∉ C1 K p μ Θ, f x ≤ 0) → ∀ t ≤ tau1 κ B z K p μ Θ N ω, f (rsProc κ B z t ω) ≤ 0 := by
    intro f hf h0 hx t ht
    rcases ht.lt_or_eq with h3 | h3
    · exact hx _ (h2 t h3)
    rcases eq_or_lt_of_le (zero_le (a := t)) with h4 | h4
    · rw [← h4, hz0]; exact h0
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, h4⟩
    refine le_of_tendsto (x := 𝓝[<] t) ((hf.comp hc).continuousWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hx _ (h2 q (hq.trans_eq h3))
  have h3 : ∀ x ∉ C1 K p μ Θ, K * x.1.im < x.1.re ∧ szL p μ x < Θ := fun x hx => by
    simp only [C1, mem_union, not_or] at hx
    exact ⟨not_le.1 hx.1, not_le.1 hx.2⟩
  have a1 : ∀ t ≤ tau1 κ B z K p μ Θ N ω, K * (rsProc κ B z t ω).1.im ≤ (rsProc κ B z t ω).1.re :=
    fun t ht => sub_nonpos.1 (ev (f := fun x => K * x.1.im - x.1.re)
      ((continuous_const.mul (Complex.continuous_im.comp continuous_fst)).sub
        (Complex.continuous_re.comp continuous_fst)) (sub_nonpos.2 hx)
      (fun x hx => sub_nonpos.2 (h3 x hx).1.le) t ht)
  refine ⟨a1 s hs, ?_, ?_⟩
  · have hd := fun q (hq : q ∈ Icc (0 : ℝ) s) =>
      (hasDeriv_ld (h.dc κ ω) (show z ∈ H from hz) s.coe_nonneg hq).fun_neg
    have h0 := antitone_of_deriv hd (fun q hq => by
      have h4 := a1 ⟨q, hq.1.le⟩ (le_trans (by exact_mod_cast hq.2.le) hs)
      have h4' : K * (revMap (drive κ B ω) q z).im ≤ (revMap (drive κ B ω) q z).re := h4
      have hy := im_pos' (h.dc κ ω) (show z ∈ H from hz) hq.1.le
      have h5 : (K * (revMap (drive κ B ω) q z).im) ^ 2 ≤ (revMap (drive κ B ω) q z).re ^ 2 := by
        have := mul_nonneg hA.hK0 hy.le
        gcongr
      rw [re_two_div_sq, neg_nonpos]
      refine div_nonneg ?_ (by positivity)
      nlinarith [hA.hK, sq_nonneg (revMap (drive κ B ω) q z).im])
      ⟨le_rfl, s.coe_nonneg⟩ ⟨s.coe_nonneg, le_rfl⟩ s.coe_nonneg
    have e0 : ld (drive κ B ω) z 0 = 0 := by simp [ld]
    simp only [e0, neg_zero] at h0
    exact neg_nonpos.1 h0
  · refine sub_nonpos.1 (ev (f := fun x => szL p μ x - Θ) ((continuous_szL hA.hp).sub continuous_const)
      ?_ (fun x hx => sub_nonpos.2 (h3 x hx).2.le) s hs)
    have : 0 ≤ ‖z‖ ^ (2 * p) := by positivity
    simp only [szL, mul_zero, Real.exp_zero, mul_one]
    linarith

/-- The point stays bounded during the first stage. -/
theorem norm_le_of_szL (hp : 0 < p) (hμ : 0 < μ) {x : ℂ × ℝ} (h2 : 0 ≤ x.2)
    (h3 : szL p μ x ≤ Θ) : ‖x.1‖ ≤ Θ ^ (1 / (2 * p)) := by
  have h4 : ‖x.1‖ ^ (2 * p) ≤ Θ := by
    refine le_trans ?_ h3
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have h5 := Real.rpow_le_rpow (by positivity) h4 (by positivity : 0 ≤ 1 / (2 * p))
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (by positivity), Real.rpow_one] at h5

/-- A crude bound of the one-point function in a bounded region. -/
theorem rsTest_le {κ : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (ha : 0 ≤ rsLam κ r) {y R M : ℝ} (hy : 0 < y)
    {x : ℂ × ℝ} (h1 : y ≤ x.1.im) (h2 : ‖x.1‖ ≤ R) (h3 : x.2 ≤ M) :
    rsTest κ r x ≤ Real.exp (rsLam κ r * M) * y ^ (-gg κ r) * R ^ (2 * r) := by
  obtain ⟨Z, L⟩ := x
  rw [rsTest_val]
  have hg := gg_nonneg hκ r
  have : 0 < Z.im := hy.trans_le h1
  have h4 : Z.im ^ (-gg κ r) ≤ y ^ (-gg κ r) :=
    Real.rpow_le_rpow_of_nonpos hy h1 (neg_nonpos.2 hg)
  have h5 : ‖Z‖ ^ (2 * r) ≤ R ^ (2 * r) := Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith)
  have h6 : Real.exp (rsLam κ r * L) ≤ Real.exp (rsLam κ r * M) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 ha)
  gcongr

/-- The crude bound of the clock. -/
theorem Gb.clock_le (h : Gb P B) (hz : 0 < z.im) (ω : Ω) {t : ℝ≥0} (ht : t ≤ N) :
    (rsProc κ B z t ω).2 ≤ 2 / z.im ^ 2 * N := by
  show (∫ s in (0 : ℝ)..t, 2 / (revMap (drive κ B ω) s z) ^ 2).re ≤ _
  refine (Complex.re_le_norm _).trans ?_
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / z.im ^ 2) fun s hs => ?_).trans ?_
  · rw [uIoc_of_le t.coe_nonneg] at hs
    have h1 : z.im ≤ ‖revMap (drive κ B ω) s z‖ :=
      (im_le_im_revMap _ (h.dc κ ω) z hz hs.1.le).trans (Complex.im_le_norm _)
    rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  · rw [sub_zero, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)

/-- **The first stage.** With at least half of the weight the ratio reaches `K` before time `N`. -/
theorem Gb.stage_one (h : Gb P B) (hκ : 0 ≤ κ) (hz : 0 < z.im) (hr : 0 ≤ r) (ha : 0 ≤ rsLam κ r)
    (hA : StA κ r K p μ) (hx : K * z.im ≤ z.re) (hΘz : 2 * ‖z‖ ^ (2 * p) ≤ Θ)
    (hN : 1 < μ / p * Θ ^ (-(1 / p)) * N) :
    ENNReal.ofReal (rsTest κ r (z, 0) / 2) ≤
      ∫⁻ ω, {ω | (rsProc κ B z (tau1 κ B z K p μ Θ N ω) ω).1.re ≤
          K * (rsProc κ B z (tau1 κ B z K p μ Θ N ω) ω).1.im}.indicator 1 ω *
        ENNReal.ofReal (rsTest κ r (rsProc κ B z (tau1 κ B z K p μ Θ N ω) ω)) ∂P := by
  have hPp : IsProbabilityMeasure P := h.bm.isGaussianProcess.isProbabilityMeasure
  have hn : 0 < ‖z‖ := hz.trans_le (Complex.im_le_norm _)
  have hΘ : 0 < Θ := lt_of_lt_of_le (by positivity) hΘz
  set τ : Ω → ℝ≥0 := tau1 κ B z K p μ Θ N with hτd
  have hτ : IsStoppingTime h.fl fun ω => (τ ω : WithTop ℝ≥0) := h.tau1_st hz hA.hp
  have h0st : IsStoppingTime h.fl fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const _ _
  have hsp := fun ω => hit_spec (isClosed_C1 (K := K) (μ := μ) (Θ := Θ) hA.hp)
    ((h.dyn_one κ hz).cont ω) N
  have hτN : ∀ ω, τ ω ≤ N := fun ω => (hsp ω).1
  have hpath := fun ω (s : ℝ≥0) hs => h.tau1_path (N := N) (s := s) hz hA hx hΘz ω hs
  have him : ∀ ω (t : ℝ≥0), z.im ≤ (rsProc κ B z t ω).1.im := fun ω t =>
    im_le_im_revMap _ (h.dc κ ω) z hz t.coe_nonneg
  have hnn : ∀ ω (t : ℝ≥0), 0 ≤ rsTest κ r (rsProc κ B z t ω) := fun ω t =>
    genTest_nonneg _ _ _ (hz.trans_le (him ω t))
  have hUm := (h.dyn_one κ hz).stop_meas' hτ
  have hMm : Measurable fun ω => ENNReal.ofReal (rsTest κ r (rsProc κ B z (τ ω) ω)) :=
    ((measurable_rsTest κ r).comp hUm).ennreal_ofReal
  have hM0 : 0 ≤ rsTest κ r (z, 0) := genTest_nonneg _ _ _ hz
  -- mass is preserved
  have b1 := h.sample_lower hκ r hz h0st hτ (fun _ => zero_le) hτN
    (C := Real.exp (rsLam κ r * (2 / z.im ^ 2 * N)) * z.im ^ (-gg κ r) *
      (Θ ^ (1 / (2 * p))) ^ (2 * r)) (fun ω t _ ht => rsTest_le hκ hr ha hz (him ω t)
        (norm_le_of_szL hA.hp hA.hμ (hpath ω t ht).2.1 (hpath ω t ht).2.2)
        (h.clock_le hz ω (ht.trans (hτN ω)))) (ζ := fun _ => 1) measurable_const (fun _ => le_rfl)
  simp only [one_mul, h.one_zero κ (show z ∈ H from hz), lintegral_const, measure_univ, mul_one] at b1
  -- the supermartingale
  have b2 : ∫⁻ ω, ENNReal.ofReal (stT κ r p μ (rsProc κ B z (τ ω) ω)) ∂P ≤
      ENNReal.ofReal (rsTest κ r (z, 0) * ‖z‖ ^ (2 * p)) := by
    have hm : Measurable (stT κ r p μ) := by unfold stT genTest; fun_prop
    have := (h.dyn_one κ hz).super_mul (K := {x : ℂ × ℝ | z.im ≤ x.1.im}) (h.one_zero κ hz)
      isOpen_rsDom (isClosed_le continuous_const (Complex.continuous_im.comp continuous_fst))
      (fun x hx => hz.trans_le hx) (contDiffOn_genTest _ _ _) (fun ω t _ => him ω t) h0st hτ
      (fun _ => zero_le) hτN
      (fun ω t _ _ => genTest_nonneg _ _ _ (hz.trans_le (him ω t)))
      (fun ω t _ ht => hA.gen hκ (hz.trans_le (him ω t)) (him ω t) (hpath ω t ht.le).1) hm
      (Z := fun _ => 1) measurable_const
    simp only [one_mul, h.one_zero κ (show z ∈ H from hz), lintegral_const, measure_univ, mul_one] at this
    refine this.trans (le_of_eq ?_)
    rw [show genTest (rsLam κ r + μ) (rsZeta κ r - 2 * r) (r + p) = stT κ r p μ from rfl,
      stT_val κ r p μ hz]
    simp
  set S : Set Ω := {ω | (rsProc κ B z (τ ω) ω).1.re ≤ K * (rsProc κ B z (τ ω) ω).1.im} with hS
  have hpt : ∀ ω, ENNReal.ofReal (rsTest κ r (rsProc κ B z (τ ω) ω)) ≤
      S.indicator 1 ω * ENNReal.ofReal (rsTest κ r (rsProc κ B z (τ ω) ω)) +
        ENNReal.ofReal (1 / Θ) * ENNReal.ofReal (stT κ r p μ (rsProc κ B z (τ ω) ω)) := fun ω => by
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω, Pi.one_apply, one_mul]; exact le_self_add
    refine le_add_left ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [stT_val κ r p μ (hz.trans_le (him ω _))]
    have h1 : Θ ≤ szL p μ (rsProc κ B z (τ ω) ω) := by
      rcases (hsp ω).2.2 with h2 | h2
      · exact h2.resolve_left hω
      · exfalso
        have h3 : τ ω = N := h2
        refine absurd (clock_bound (h.dc κ ω) (show z ∈ H from hz) hA.hK0 hA.hK hA.hp hA.hμ hΘ
          N.coe_nonneg (fun s hs => (hpath ω ⟨s, hs.1⟩ ?_).1) fun s hs => (hpath ω ⟨s, hs.1⟩ ?_).2.2)
          (not_le.2 hN)
        · exact le_of_le_of_eq (by exact_mod_cast hs.2) h3.symm
        · exact le_of_le_of_eq (by exact_mod_cast hs.2) h3.symm
    have h2 := mul_le_mul_of_nonneg_left h1 (hnn ω (τ ω))
    calc _ = 1 / Θ * (rsTest κ r (rsProc κ B z (τ ω) ω) * Θ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hSm : MeasurableSet S := measurableSet_le
    (Complex.measurable_re.comp (measurable_fst.comp hUm))
    ((Complex.measurable_im.comp (measurable_fst.comp hUm)).const_mul K)
  have hSi : Measurable fun ω => S.indicator (1 : Ω → ℝ≥0∞) ω *
      ENNReal.ofReal (rsTest κ r (rsProc κ B z (τ ω) ω)) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hSm).mul hMm
  have b3 := b1.trans (lintegral_mono hpt)
  have hstm : Measurable fun ω => ENNReal.ofReal (stT κ r p μ (rsProc κ B z (τ ω) ω)) := by
    have hm : Measurable (stT κ r p μ) := by unfold stT genTest; fun_prop
    exact (hm.comp hUm).ennreal_ofReal
  rw [lintegral_add_left hSi, lintegral_const_mul _ hstm] at b3
  have b4 : ENNReal.ofReal (1 / Θ) * ∫⁻ ω, ENNReal.ofReal (stT κ r p μ (rsProc κ B z (τ ω) ω)) ∂P ≤
      ENNReal.ofReal (rsTest κ r (z, 0) / 2) := by
    refine (mul_le_mul' le_rfl b2).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hΘ (by norm_num)]
    nlinarith
  have b5 := b3.trans (add_le_add le_rfl b4)
  have e : ENNReal.ofReal (rsTest κ r (z, 0)) = ENNReal.ofReal (rsTest κ r (z, 0) / 2) +
      ENNReal.ofReal (rsTest κ r (z, 0) / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [e] at b5
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 b5

end IGBlueprint.Lib.ExtMillerWu
