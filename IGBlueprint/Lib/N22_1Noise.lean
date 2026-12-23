import IGBlueprint.Lib.N22_1NoiseGlue

/-!
# Node 22.1, uniqueness: the centre value determines the law of a stopped ray

* `noise_unique`: at most one measure satisfies `NoiseLaw p V S₀ T₀`.
* `noise_total`: products of exponentials of the increments of the centre value are total.

Both follow from `eq_of_exp`: for `noise_unique` the integrals of `b (N_S) * ∏ capExp` are
`∫ b` by the field `noise` (`integral_prod_capExp`); for `noise_total` it is applied to the measures
with densities the positive and negative parts of `D`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Noise

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

section Law

variable {S₀ T₀ : ℝ} {P : Measure RayPath}

theorem law_sigma (h : NoiseLaw p V S₀ T₀ P) : SigmaFinite P := by
  have h1 : P.map (Nv p S₀) = volume := h.level S₀ le_rfl
  refine SigmaFinite.of_map P (measurable_Nv p S₀).aemeasurable ?_
  rw [h1]; infer_instance

theorem law_finite (h : NoiseLaw p V S₀ T₀ P) {S : ℝ} (hS : S ≤ S₀) (R : ℝ) :
    P {s | |Nv p S s| ≤ R} < ⊤ := by
  have h1 : P.map (Nv p S) = volume := h.level S hS
  have h2 : MeasurableSet {x : ℝ | |x| ≤ R} := measurableSet_le (by fun_prop) measurable_const
  have h3 := Measure.map_apply (μ := P) (measurable_Nv p S) h2
  rw [h1] at h3
  have h4 : {x : ℝ | |x| ≤ R} = Icc (-R) R := Set.ext fun x => abs_le (a := x) (b := R)
  show P (Nv p S ⁻¹' {x : ℝ | |x| ≤ R}) < ⊤
  rw [← h3, h4, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- The test function of the record at a stopped time. -/
def wtest (p : Seed) (b : ℝ → ℂ) (t ξ : ℕ → ℝ) (n : ℕ) (y : ℝ × PlaneRay) : ℂ :=
  b (noiseN p (min (t 0) y.1) y.2) * ∏ i ∈ Finset.range n,
    Complex.exp (Complex.I * (ξ i * (noiseN p (min (t (i + 1)) y.1) y.2 -
      noiseN p (min (t i) y.1) y.2) : ℝ) +
        (ξ i ^ 2 / 2 * (min (t (i + 1)) y.1 - min (t i) y.1) : ℝ))

theorem measurable_wtest (p : Seed) {b : ℝ → ℂ} (hb : Continuous b) (t ξ : ℕ → ℝ) (n : ℕ) :
    Measurable (wtest p b t ξ n) := by
  have hN : ∀ a : ℝ, Measurable fun y : ℝ × PlaneRay => noiseN p (min a y.1) y.2 := fun a =>
    (measurable_noise2 p).comp ((measurable_const.min measurable_fst).prodMk measurable_snd)
  refine (hb.measurable.comp (hN _)).mul (Finset.measurable_fun_prod _ fun i _ => ?_)
  have h1 := hN (t (i + 1))
  have h2 := hN (t i)
  fun_prop

theorem wtest_bdd (p : Seed) {b : ℝ → ℂ} (hb : Continuous b) (hb' : HasCompactSupport b)
    {t : ℕ → ℝ} (ht : Monotone t) (ξ : ℕ → ℝ) (n : ℕ) : ∃ C, ∀ y, ‖wtest p b t ξ n y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb'.exists_bound_of_continuous hb
  refine ⟨C * ∏ i ∈ Finset.range n, Real.exp (ξ i ^ 2 / 2 * (t (i + 1) - t i)), fun y => ?_⟩
  unfold wtest
  rw [norm_mul, norm_prod]
  refine mul_le_mul (hC _) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    norm_exp_le (ht (Nat.le_succ i))) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    ((norm_nonneg _).trans (hC 0))

theorem noiseN_absolute (p : Seed) (s : RayPath) {a c : ℝ} (h : a ≤ c) :
    noiseN p a ((rayDecode s).absolute c) = Nv p a s := by
  rw [noiseN_good (good_absolute (rayDecode_good s) c)]
  unfold Nv
  rw [centerValue_eq, centerValue_eq]
  show p.C + dco p * (rayDecode s).U (min c a) + uco p * (rayDecode s).X (min c a) + _ - _ = _
  rw [min_eq_right h]

theorem wtest_capRec (p : Seed) (V : Window) (b : ℝ → ℂ) {t : ℕ → ℝ} (ht : Monotone t)
    (ξ : ℕ → ℝ) (n : ℕ) (s : RayPath) :
    wtest p b t ξ n (capRec V (t n) (rayDecode s)) = b (Nv p (min (t 0) (Tx V s)) s) *
      ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) := by
  have h1 : ∀ i ≤ n, min (t i) (min (t n) (Tx V s)) = min (t i) (Tx V s) := fun i hi => by
    rw [← min_assoc, min_eq_left (ht hi)]
  have h2 : ∀ i ≤ n, noiseN p (min (t i) (min (t n) (Tx V s)))
      ((rayDecode s).absolute (min (t n) (Tx V s))) = Nv p (min (t i) (Tx V s)) s := fun i hi => by
    rw [noiseN_absolute p s (min_le_right _ _), h1 i hi]
  show b (noiseN p (min (t 0) (min (t n) (Tx V s)))
      ((rayDecode s).absolute (min (t n) (Tx V s)))) * ∏ i ∈ Finset.range n,
    Complex.exp (Complex.I * (ξ i * (noiseN p (min (t (i + 1)) (min (t n) (Tx V s)))
        ((rayDecode s).absolute (min (t n) (Tx V s))) - noiseN p (min (t i) (min (t n) (Tx V s)))
        ((rayDecode s).absolute (min (t n) (Tx V s)))) : ℝ) +
        (ξ i ^ 2 / 2 * (min (t (i + 1)) (min (t n) (Tx V s)) -
          min (t i) (min (t n) (Tx V s))) : ℝ)) = _
  rw [h2 0 (Nat.zero_le _)]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [h2 i hi'.le, h2 (i + 1) hi', h1 i hi'.le, h1 (i + 1) hi', capExp_eq]

/-- The test function times the exponentials is integrable. -/
theorem integrable_exp {Q : Measure RayPath} {t : ℕ → ℝ} (ht : Monotone t)
    (hf : ∀ R : ℝ, Q {s | |Nv p (t 0) s| ≤ R} < ⊤) {b : ℝ → ℂ} (hb : Continuous b)
    (hb' : HasCompactSupport b) (n : ℕ) (ξ : ℕ → ℝ) :
    Integrable (fun s => b (Nv p (t 0) s) *
      ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s)) Q :=
  (integrable_b hf hb hb').mul_bdd (Finset.measurable_fun_prod _ fun _ _ =>
    measurable_capExp p V _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun s => norm_prod_capExp_le p V n ht ξ s)

/-- **The stopped exponentials have mean one.** -/
theorem integral_prod_capExp (h : NoiseLaw p V S₀ T₀ P) {t : ℕ → ℝ} (ht : Monotone t)
    (h0 : t 0 ≤ S₀) {b : ℝ → ℂ} (hb : Continuous b) (hb' : HasCompactSupport b) (n : ℕ)
    (ξ : ℕ → ℝ) :
    ∫ s, b (Nv p (t 0) s) *
      ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂P = ∫ x, b x := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    have h1 : P.map (Nv p (t 0)) = volume := h.level _ h0
    rw [← h1, integral_map (measurable_Nv p (t 0)).aemeasurable hb.aestronglyMeasurable]
  | succ n ih =>
    have hae : ∀ᵐ s ∂P, min (t 0) (Tx V s) = t 0 := h.exit.mono fun s hs =>
      min_eq_left (h0.trans hs.1)
    have e1 : (fun s => wtest p b t ξ n (capRec V (t n) (rayDecode s))) =ᵐ[P]
        fun s => b (Nv p (t 0) s) *
          ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) := by
      filter_upwards [hae] with s hs
      rw [wtest_capRec p V b ht, hs]
    have hi := integrable_exp (V := V) ht (law_finite h h0) hb hb' n ξ
    have hn := h.noise (t n) (t (n + 1)) (ht (Nat.le_succ n)) (ξ n) (wtest p b t ξ n)
      (measurable_wtest p hb t ξ n) (wtest_bdd p hb hb' ht ξ n) (hi.congr e1.symm)
    rw [integral_congr_ae e1, ih] at hn
    rw [← hn]
    refine integral_congr_ae ?_
    filter_upwards [e1] with s hs
    rw [hs, Finset.prod_range_succ, mul_assoc]

end Law

/-- **The law of a stopped ray is determined by the noise.** -/
theorem noise_unique {p : Seed} (hp : p.good) {V : Window} (hV0 : (0 : ℂ) ∈ points V)
    (hVc : IsCompact (closure (points V)))
    (hray : ∀ e e' : PlaneRay, Adm p V e → Adm p V e' → PassiveUp e (e.exitTime V) →
      PassiveUp e' (e'.exitTime V) →
      (∀ t ≤ min (e.exitTime V) (e'.exitTime V), centerValue e p t = centerValue e' p t) → e = e')
    {S₀ T₀ : ℝ} {P P' : Measure RayPath}
    (h : NoiseLaw p V S₀ T₀ P) (h' : NoiseLaw p V S₀ T₀ P') : P = P' := by
  have := law_sigma h
  have := law_sigma h'
  refine eq_of_exp hray (le_refl S₀) h.adm h'.adm h.passive h'.passive
    (h.exit.mono fun s hs => hs.1) (h'.exit.mono fun s hs => hs.1)
    (fun S hS R => law_finite h hS R) (fun S hS R => law_finite h' hS R) ?_
  intro b hb hb' n t ξ ht h0
  rw [integral_prod_capExp h ht h0 hb hb', integral_prod_capExp h' ht h0 hb hb']

/-- **Products of exponentials of the increments of the centre value are total.** -/
theorem noise_total {p : Seed} (hp : p.good) {V : Window} (hV0 : (0 : ℂ) ∈ points V)
    (hVc : IsCompact (closure (points V)))
    (hray : ∀ e e' : PlaneRay, Adm p V e → Adm p V e' → PassiveUp e (e.exitTime V) →
      PassiveUp e' (e'.exitTime V) →
      (∀ t ≤ min (e.exitTime V) (e'.exitTime V), centerValue e p t = centerValue e' p t) → e = e')
    {S₀ T₀ : ℝ} {P : Measure RayPath}
    (h : NoiseLaw p V S₀ T₀ P) {D : RayPath → ℝ} (hD : AEMeasurable D P) {S₁ : ℝ} (hS : S₁ ≤ S₀)
    (hi : ∀ S ≤ S₁, ∀ R : ℝ,
      IntegrableOn D {s | |centerValue (rayDecode s) p S| ≤ R} P)
    (h0 : ∀ S ≤ S₁, ∀ b : ℝ → ℂ, Continuous b → HasCompactSupport b →
      ∀ (n : ℕ) (t ξ : ℕ → ℝ), Monotone t → t 0 = S →
        ∫ s, (D s : ℂ) * b (centerValue (rayDecode s) p S) *
          ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂P = 0) :
    ∀ᵐ s ∂P, D s = 0 := by
  have := law_sigma h
  have hm1 : AEMeasurable (fun s => ENNReal.ofReal (D s)) P := hD.ennreal_ofReal
  have hm2 : AEMeasurable (fun s => ENNReal.ofReal (-D s)) P := hD.neg.ennreal_ofReal
  have hfin : ∀ (E : RayPath → ℝ), (∀ s, ‖E s‖ = ‖D s‖) → ∀ S ≤ S₁, ∀ R : ℝ,
      P.withDensity (fun s => ENNReal.ofReal (E s)) {s | |Nv p S s| ≤ R} < ⊤ := by
    intro E hE S hSS R
    have hs : MeasurableSet {s | |Nv p S s| ≤ R} :=
      measurableSet_le (measurable_Nv p S).abs measurable_const
    rw [withDensity_apply _ hs]
    refine lt_of_le_of_lt (lintegral_mono fun s => ?_) (hi S hSS R).2
    rw [← ofReal_norm, ← hE]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hac : ∀ E : RayPath → ℝ, P.withDensity (fun s => ENNReal.ofReal (E s)) ≪ P := fun E =>
    withDensity_absolutelyContinuous _ _
  have hQ : P.withDensity (fun s => ENNReal.ofReal (D s)) =
      P.withDensity (fun s => ENNReal.ofReal (-D s)) := by
    refine eq_of_exp hray hS ((hac D).ae_le h.adm) ((hac fun s => -D s).ae_le h.adm)
      ((hac D).ae_le h.passive) ((hac fun s => -D s).ae_le h.passive)
      ((hac D).ae_le (h.exit.mono fun s hs => hs.1))
      ((hac fun s => -D s).ae_le (h.exit.mono fun s hs => hs.1))
      (hfin D fun _ => rfl) (hfin (fun s => -D s) fun s => norm_neg _) ?_
    intro b hb hb' n t ξ ht ht0
    have i1 := integrable_exp (V := V) ht (hfin D (fun _ => rfl) _ ht0) hb hb' n ξ
    have i2 := integrable_exp (V := V) ht (hfin (fun s => -D s) (fun s => norm_neg _) _ ht0)
      hb hb' n ξ
    have t1 : ∀ E : RayPath → ℝ, ∀ᵐ s ∂P, ENNReal.ofReal (E s) < ⊤ := fun E =>
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul₀' hm1 (t1 D)] at i1
    rw [integrable_withDensity_iff_integrable_smul₀' hm2 (t1 _)] at i2
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm1 (t1 D),
      integral_withDensity_eq_integral_toReal_smul₀ hm2 (t1 _), ← sub_eq_zero,
      ← integral_sub i1 i2, ← h0 (t 0) ht0 b hb hb' n t ξ ht rfl]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    show (ENNReal.ofReal (D s)).toReal • _ - (ENNReal.ofReal (-D s)).toReal • _ = _
    rw [← sub_smul, Complex.real_smul]
    have : (ENNReal.ofReal (D s)).toReal - (ENNReal.ofReal (-D s)).toReal = D s := by
      rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      exact max_zero_sub_eq_self (D s)
    rw [this]
    exact (mul_assoc _ _ _).symm
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hm1 hm2).1 hQ] with s hs
  rcases lt_trichotomy (D s) 0 with hl | hl | hl
  · rw [ENNReal.ofReal_of_nonpos hl.le] at hs
    exact absurd (ENNReal.ofReal_eq_zero.1 hs.symm) (by linarith)
  · exact hl
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -D s ≤ 0)] at hs
    exact absurd (ENNReal.ofReal_eq_zero.1 hs) (by linarith)

end IGBlueprint.Lib.N22_1Noise
