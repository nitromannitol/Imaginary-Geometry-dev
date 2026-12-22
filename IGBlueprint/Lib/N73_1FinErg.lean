import IGBlueprint.Lib.N73_1FinAs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! A weak law of large numbers for stationary mixing averages, and the transfer
of a symmetry through densities bounded in mean square. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N73_1Fin

/-- Bounded variables with stationary, asymptotically vanishing covariances obey
the law of large numbers in mean square. -/
theorem lln_avg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hm : ∀ k, AEStronglyMeasurable (ξ k) P) (hb : ∀ k ω, |ξ k ω| ≤ 1) {E : ℝ} {γ : ℕ → ℝ}
    (hE : ∀ k, ∫ ω, ξ k ω ∂P = E) (hγ : ∀ j i, ∫ ω, ξ j ω * ξ (j + i) ω ∂P = γ i)
    (hlim : Tendsto γ atTop (𝓝 (E * E))) :
    Tendsto (fun m : ℕ => ∫ ω, ((∑ k ∈ Finset.range m, ξ k ω) / m - E) ^ 2 ∂P) atTop (𝓝 0) := by
  have hint (k : ℕ) : Integrable (ξ k) P := Integrable.of_bound (hm k) 1 (ae_of_all _ (hb k))
  let ζ (k : ℕ) (ω : Ω) : ℝ := ξ k ω - E
  have hζm (k : ℕ) : AEStronglyMeasurable (ζ k) P := (hm k).sub aestronglyMeasurable_const
  have hζb (k : ℕ) (ω : Ω) : |ζ k ω| ≤ 1 + |E| := (abs_sub _ _).trans (add_le_add (hb k ω) le_rfl)
  have hmul {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) {a b : ℝ}
      (hfa : ∀ ω, |f ω| ≤ a) (hgb : ∀ ω, |g ω| ≤ b) : Integrable (fun ω => f ω * g ω) P :=
    Integrable.of_bound (hf.mul hg) (a * b) (ae_of_all _ fun ω => by
      rw [norm_mul]
      exact mul_le_mul (hfa ω) (hgb ω) (abs_nonneg _) ((abs_nonneg _).trans (hfa ω)))
  let d (i : ℕ) : ℝ := |γ i - E * E|
  have hcov (j i : ℕ) : |∫ ω, ζ j ω * ζ (j + i) ω ∂P| = d i := by
    have h1 : ∀ ω, ζ j ω * ζ (j + i) ω = ξ j ω * ξ (j + i) ω - E * ξ j ω - E * ξ (j + i) ω + E * E :=
      fun ω => by simp only [ζ]; ring
    simp only [h1]
    have i1 := hmul (hm j) (hm (j + i)) (hb j) (hb (j + i))
    have i2 := (hint j).const_mul E
    have i3 := (hint (j + i)).const_mul E
    have i4 : Integrable (fun ω => ξ j ω * ξ (j + i) ω - E * ξ j ω) P := i1.sub i2
    have i5 : Integrable (fun ω => ξ j ω * ξ (j + i) ω - E * ξ j ω - E * ξ (j + i) ω) P := i4.sub i3
    rw [integral_add i5 (integrable_const _), integral_sub i4 i3, integral_sub i1 i2,
      hγ, integral_const_mul, integral_const_mul, hE, hE, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, d]
    congr 1
    ring
  let Z (m : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range m, ζ k ω
  have hZm (m : ℕ) : AEStronglyMeasurable (Z m) P := by
    have := Finset.aestronglyMeasurable_sum (Finset.range m) fun k _ => hζm k
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Z, Finset.sum_apply]
  have hZb (m : ℕ) (ω : Ω) : |Z m ω| ≤ m * (1 + |E|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hζb k ω).trans ?_)
    simp [mul_add]
  let G (m : ℕ) : ℝ := ∫ ω, Z m ω ^ 2 ∂P
  have hG : ∀ m : ℕ, G m ≤ 2 * m * ∑ i ∈ Finset.range m, d i := by
    intro m
    induction m with
    | zero => simp [G, Z]
    | succ m ih =>
      have h1 : ∀ ω, Z (m + 1) ω ^ 2 = Z m ω * Z m ω + 2 * ∑ k ∈ Finset.range m, ζ k ω * ζ m ω + ζ m ω * ζ m ω := by
        intro ω
        simp only [Z, Finset.sum_range_succ, ← Finset.sum_mul]
        ring
      have i1 := hmul (hZm m) (hZm m) (hZb m) (hZb m)
      have i2 (k : ℕ) := hmul (hζm k) (hζm m) (hζb k) (hζb m)
      have i3 : Integrable (fun ω => 2 * ∑ k ∈ Finset.range m, ζ k ω * ζ m ω) P :=
        (integrable_finsetSum _ fun k _ => i2 k).const_mul 2
      have h2 : G (m + 1) = G m + 2 * ∑ k ∈ Finset.range m, ∫ ω, ζ k ω * ζ m ω ∂P + ∫ ω, ζ m ω * ζ m ω ∂P := by
        simp only [G, h1]
        have i4 : Integrable (fun ω => Z m ω * Z m ω + 2 * ∑ k ∈ Finset.range m, ζ k ω * ζ m ω) P := i1.add i3
        rw [integral_add i4 (i2 m), integral_add i1 i3, integral_const_mul,
          integral_finsetSum _ fun k _ => i2 k]
        simp only [sq]
      have h3 : ∑ k ∈ Finset.range m, ∫ ω, ζ k ω * ζ m ω ∂P ≤ ∑ k ∈ Finset.range m, d (m - k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h := hcov k (m - k)
        rw [Nat.add_sub_cancel' (Finset.mem_range.1 hk).le] at h
        exact (le_abs_self _).trans h.le
      have h4 : ∫ ω, ζ m ω * ζ m ω ∂P ≤ d 0 := (le_abs_self _).trans (hcov m 0).le
      have h5 : ∑ k ∈ Finset.range m, d (m - k) + d 0 = ∑ i ∈ Finset.range (m + 1), d i := by
        have h := Finset.sum_range_reflect d (m + 1)
        rw [← h, Finset.sum_range_succ]
        simp
      have h6 : ∑ i ∈ Finset.range m, d i ≤ ∑ i ∈ Finset.range (m + 1), d i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m)) fun i _ _ => abs_nonneg _
      have h7 : (0 : ℝ) ≤ d 0 := abs_nonneg _
      have h8 : (2 * m : ℝ) * ∑ i ∈ Finset.range m, d i ≤ 2 * m * ∑ i ∈ Finset.range (m + 1), d i :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      push_cast
      nlinarith
  have hd : Tendsto d atTop (𝓝 0) := by
    have := (hlim.sub_const (E * E)).abs
    rwa [sub_self, abs_zero] at this
  have hces := (hd.cesaro).const_mul 2
  rw [mul_zero] at hces
  refine squeeze_zero' (Eventually.of_forall fun m => integral_nonneg fun ω => sq_nonneg _) ?_ hces
  filter_upwards [eventually_gt_atTop 0] with m hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have h1 : ∀ ω, ((∑ k ∈ Finset.range m, ξ k ω) / m - E) ^ 2 = ((m : ℝ) ^ 2)⁻¹ * Z m ω ^ 2 := by
    intro ω
    have : Z m ω = ∑ k ∈ Finset.range m, ξ k ω - m * E := by
      simp [Z, ζ, Finset.sum_sub_distrib]
    rw [this]
    field_simp
  simp only [h1]
  rw [integral_const_mul]
  calc ((m : ℝ) ^ 2)⁻¹ * G m ≤ ((m : ℝ) ^ 2)⁻¹ * (2 * m * ∑ i ∈ Finset.range m, d i) :=
        mul_le_mul_of_nonneg_left (hG m) (by positivity)
    _ = 2 * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, d i) := by field_simp

/-- The mean of a function under a law with density in mean square. -/
theorem sq_lintegral_le {X : Type} [MeasurableSpace X] {H Q : Measure X} {f φ : X → ℝ≥0∞}
    (hf : Measurable f) (hφ : Measurable φ) (hQ : Q = H.withDensity f) :
    (∫⁻ x, φ x ∂Q) ^ 2 ≤ (∫⁻ x, φ x ^ 2 ∂H) * ∫⁻ x, f x ^ 2 ∂H := by
  have h1 : ∫⁻ x, φ x ∂Q = ∫⁻ x, (φ * f) x ∂H := by
    rw [hQ, lintegral_withDensity_eq_lintegral_mul _ hf hφ]
    simp only [Pi.mul_apply, mul_comm]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq H Real.HolderConjugate.two_two hφ.aemeasurable hf.aemeasurable
  rw [h1]
  refine (pow_le_pow_left' h2 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- Reversal symmetry passes to the dominating law when averages converge. -/
theorem means_eq {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {H Q : ℕ → Measure X}
    {Γ : Measure X} (hdom : AsDom H Γ) (hQ : ∀ n, IsProbabilityMeasure (Q n)) {J : X → X} (hJ : Continuous J)
    (hQJ : ∀ n, (Q n).map J = Q n) {N : ℕ} {M : ℝ≥0∞} (hM : M < ⊤)
    (hL2 : ∀ n ≥ N, ∃ f : X → ℝ≥0∞, Measurable f ∧ Q n = (H n).withDensity f ∧ ∫⁻ x, (f x) ^ 2 ∂H n ≤ M)
    {F : X → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) {S S' : ℕ → X → X}
    (hS : ∀ k, Continuous (S k)) (hS' : ∀ k, Continuous (S' k)) (hSJ : ∀ k x, J (S k x) = S' k (J x)) {E E' : ℝ}
    (hE : E ∈ Icc (0 : ℝ) 1) (hE' : E' ∈ Icc (0 : ℝ) 1) [IsProbabilityMeasure Γ]
    (h1 : Tendsto (fun m : ℕ => ∫ x, ((∑ k ∈ Finset.range m, F (J (S k x))) / m - E') ^ 2 ∂Γ) atTop (𝓝 0))
    (h2 : Tendsto (fun m : ℕ => ∫ x, ((∑ k ∈ Finset.range m, F (S' k x)) / m - E) ^ 2 ∂Γ) atTop (𝓝 0)) :
    E = E' := by
  -- averages of functions with values in the unit interval
  have key {G : ℕ → X → ℝ} (hG : ∀ k, Continuous (G k)) (hG0 : ∀ k x, 0 ≤ G k x) (hG1 : ∀ k x, G k x ≤ 1)
      {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
      (hl : Tendsto (fun m : ℕ => ∫ x, ((∑ k ∈ Finset.range m, G k x) / m - e) ^ 2 ∂Γ) atTop (𝓝 0)) {t : ℝ≥0∞}
      (ht : 0 < t) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n in atTop,
        (∫⁻ x, ENNReal.ofReal |(∑ k ∈ Finset.range m, G k x) / m - e| ∂Q n) ^ 2 ≤ t := by
    have hε : 0 < t / (M + 1) / 2 :=
      ENNReal.half_pos (ENNReal.div_pos ht.ne' (ENNReal.add_ne_top.2 ⟨hM.ne, ENNReal.one_ne_top⟩)).ne'
    obtain ⟨c, hc, hd⟩ := hdom _ hε
    have hl' := ENNReal.tendsto_ofReal hl
    rw [ENNReal.ofReal_zero] at hl'
    have hl2 := ENNReal.Tendsto.const_mul (a := c) hl' (Or.inr hc)
    rw [mul_zero] at hl2
    filter_upwards [hl2.eventually (Iic_mem_nhds hε)] with m hm
    let a (x : X) : ℝ := (∑ k ∈ Finset.range m, G k x) / m - e
    have ha : Continuous a := ((continuous_finsetSum _ fun k _ => hG k).div_const _).sub continuous_const
    have ha1 (x : X) : |a x| ≤ 1 := by
      have hs0 : 0 ≤ ∑ k ∈ Finset.range m, G k x := Finset.sum_nonneg fun k _ => hG0 k x
      have hs1 : ∑ k ∈ Finset.range m, G k x ≤ m := by
        refine (Finset.sum_le_sum fun k _ => hG1 k x).trans ?_
        simp
      have h3 : 0 ≤ (∑ k ∈ Finset.range m, G k x) / (m : ℝ) := div_nonneg hs0 (Nat.cast_nonneg m)
      have h4 : (∑ k ∈ Finset.range m, G k x) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hs1 (Nat.cast_nonneg m)
      exact abs_le.2 ⟨by linarith [he.2], by linarith [he.1]⟩
    have hsq (x : X) : ENNReal.ofReal |a x| ^ 2 = ENNReal.ofReal (a x ^ 2) := by
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hcont : Continuous fun x => ENNReal.ofReal (a x ^ 2) := ENNReal.continuous_ofReal.comp (ha.pow 2)
    have hle (x : X) : ENNReal.ofReal (a x ^ 2) ≤ 1 := by
      rw [ENNReal.ofReal_le_one, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (ha1 x)
    have hint : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂Γ = ENNReal.ofReal (∫ x, a x ^ 2 ∂Γ) := by
      refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => sq_nonneg _)).symm
      refine Integrable.of_bound (ha.pow 2).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (ha1 x)
    filter_upwards [hd _ hcont hle, eventually_ge_atTop N] with n hn hnN
    obtain ⟨f, hf, hQf, hfM⟩ := hL2 n hnN
    have h5 := sq_lintegral_le (φ := fun x => ENNReal.ofReal |a x|) hf
      (ENNReal.continuous_ofReal.comp ha.abs).measurable hQf
    refine h5.trans ?_
    simp only [hsq]
    have h6 : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂H n ≤ t / (M + 1) := by
      refine hn.trans ?_
      rw [hint]
      exact (add_le_add (show _ ≤ _ from hm) le_rfl).trans (ENNReal.add_halves _).le
    calc _ ≤ t / (M + 1) * M := mul_le_mul' h6 hfM
      _ ≤ t := by rw [mul_comm]; exact mul_small le_rfl
  have hL : ENNReal.ofReal |E - E'| ^ 2 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun t ht => ?_) zero_le
    rw [zero_add]
    have ht4 : 0 < t / 4 := ENNReal.div_pos ht.ne' (by simp)
    have k1 := key (G := fun k x => F (J (S k x))) (fun k => hF.comp (hJ.comp (hS k))) (fun _ _ => hF0 _)
      (fun _ _ => hF1 _) hE' h1 ht4
    have k2 := key (G := fun k x => F (S' k x)) (fun k => hF.comp (hS' k)) (fun _ _ => hF0 _)
      (fun _ _ => hF1 _) hE h2 ht4
    obtain ⟨m, hm1, hm2⟩ := (k1.and k2).exists
    obtain ⟨n, hn1, hn2⟩ := (hm1.and hm2).exists
    haveI := hQ n
    let A := ∫⁻ x, ENNReal.ofReal |(∑ k ∈ Finset.range m, F (J (S k x))) / m - E'| ∂Q n
    let B := ∫⁻ x, ENNReal.ofReal |(∑ k ∈ Finset.range m, F (S' k x)) / m - E| ∂Q n
    have hBm : Measurable fun x => ENNReal.ofReal |(∑ k ∈ Finset.range m, F (S' k x)) / m - E| :=
      (ENNReal.continuous_ofReal.comp (((continuous_finsetSum _ fun k _ => hF.comp (hS' k)).div_const _).sub
        continuous_const).abs).measurable
    have hAm : Measurable fun x => ENNReal.ofReal |(∑ k ∈ Finset.range m, F (J (S k x))) / m - E'| :=
      (ENNReal.continuous_ofReal.comp (((continuous_finsetSum _ fun k _ => hF.comp (hJ.comp (hS k))).div_const
        _).sub continuous_const).abs).measurable
    have hBJ : B = ∫⁻ x, ENNReal.ofReal |(∑ k ∈ Finset.range m, F (S' k (J x))) / m - E| ∂Q n := by
      change ∫⁻ x, _ ∂Q n = _
      conv_lhs => rw [← hQJ n]
      exact lintegral_map hBm hJ.measurable
    have hAB : ENNReal.ofReal |E - E'| ≤ A + B := by
      calc ENNReal.ofReal |E - E'| = ∫⁻ _, ENNReal.ofReal |E - E'| ∂Q n := by simp
        _ ≤ ∫⁻ x, (ENNReal.ofReal |(∑ k ∈ Finset.range m, F (J (S k x))) / m - E'| +
              ENNReal.ofReal |(∑ k ∈ Finset.range m, F (S' k (J x))) / m - E|) ∂Q n := by
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [hSJ]
            have := abs_sub ((∑ k ∈ Finset.range m, F (S' k (J x))) / m - E')
              ((∑ k ∈ Finset.range m, F (S' k (J x))) / m - E)
            rwa [sub_sub_sub_cancel_left] at this
        _ = A + B := by rw [lintegral_add_left hAm, hBJ]
    have hA : A ^ 2 ≤ t / 4 := hn1
    have hB : B ^ 2 ≤ t / 4 := hn2
    have h4 : (4 : ℝ≥0∞) * (t / 4) ≤ t := ENNReal.mul_div_le
    refine (pow_le_pow_left' hAB 2).trans ?_
    rcases le_total A B with hle | hle
    · calc (A + B) ^ 2 ≤ (B + B) ^ 2 := by gcongr
        _ = 4 * B ^ 2 := by ring
        _ ≤ t := (mul_le_mul' le_rfl hB).trans h4
    · calc (A + B) ^ 2 ≤ (A + A) ^ 2 := by gcongr
        _ = 4 * A ^ 2 := by ring
        _ ≤ t := (mul_le_mul' le_rfl hA).trans h4
  have h3 := ENNReal.ofReal_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hL)
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))

end IGBlueprint.Lib.N73_1Fin
