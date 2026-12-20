import IGBlueprint.Lib.N2_4Land

/-!
# Node 2.4, conjunct 4: from the distribution function to the density

IG.tex 919-943: with `v = q/2 - ρ - 2` and the scale derivative
`S'(l) = e^{(4-2v)l/q} (1+e^l)^{-4/q}`, the point `y > x` is still exposed at the first contact
with probability `(S(l) - S(-∞))/(S(∞) - S(-∞))`, `l = log((y-x)/x)`. In the variable `u = e^l`
this is `c ∫₀^{(y-x)/x} kern u du` with `kern u = u^{a-1} (1+u)^{-4/q}`, `a = 2(ρ - crit q)/q`.

* `eq_weight_of_cdf`: a probability law on `ℝ` with distribution function `∫ₓʸ f` for `y > x`
  is `weight (volume.restrict (Ioi x)) f`.
* `exposed_iff_lt`: on a run, `y > x` is exposed at the contact exactly when the landing point is
  below `y`.
* `conj4_of_cdf`: conjunct 4 of node 2.4 from the printed exit probability on every run.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_4Law

open IGBlueprint IGBlueprint.Lib.N2_4 IGBlueprint.Lib.N2_4Swallow IGBlueprint.Lib.N2_4Land

/-! ### Laws with a given distribution function -/

theorem eq_weight_of_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ} {f : ℝ → ℝ}
    (hfpos : ∀ z, x < z → 0 ≤ f z) (hint : ∀ y, x < y → IntervalIntegrable f volume x y)
    (hcdf : ∀ y, x < y → μ (Iio y) = ENNReal.ofReal (∫ z in x..y, f z)) :
    μ = weight (volume.restrict (Ioi x)) f := by
  have hIic : μ (Iic x) = 0 := by
    have hIo : IntegrableOn f (Icc x (x + 1)) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 (hint (x + 1) (by linarith))
    have hc : ContinuousOn (fun b => ∫ z in x..b, f z) (Icc x (x + 1)) := by
      have h := intervalIntegral.continuousOn_primitive_interval
        (show IntegrableOn f (uIcc x (x + 1)) volume by rw [uIcc_of_le (by linarith)]; exact hIo)
      rwa [uIcc_of_le (by linarith)] at h
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1
      (hc x ⟨le_rfl, by linarith⟩) (ε : ℝ) hε'
    set y : ℝ := x + min δ 1 / 2 with hy
    have hm : 0 < min δ 1 := lt_min hδ one_pos
    have hxy : x < y := by rw [hy]; linarith
    have hyI : y ∈ Icc x (x + 1) := ⟨hxy.le, by rw [hy]; linarith [min_le_right δ 1]⟩
    have hd : dist y x < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith), hy]
      linarith [min_le_left δ 1]
    have h1 := hball hyI hd
    rw [intervalIntegral.integral_same, Real.dist_eq, sub_zero] at h1
    calc μ (Iic x) ≤ μ (Iio y) := measure_mono (Iic_subset_Iio.2 hxy)
      _ = ENNReal.ofReal (∫ z in x..y, f z) := hcdf y hxy
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h1.le)
      _ = 0 + (ε : ℝ≥0∞) := by rw [zero_add, ENNReal.ofReal_coe_nnreal]
  have hIio : ∀ a, μ (Iio a) = weight (volume.restrict (Ioi x)) f (Iio a) := by
    intro a
    rw [weight, withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    rcases le_or_gt a x with hax | hax
    · have he : Iio a ∩ Ioi x = ∅ := subset_empty_iff.1 fun z hz =>
        absurd (lt_of_lt_of_le hz.1 hax) (not_lt.2 (le_of_lt hz.2))
      rw [he, Measure.restrict_empty, lintegral_zero_measure]
      exact le_antisymm ((measure_mono (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 hax))).trans
        hIic.le) bot_le
    · have he : Iio a ∩ Ioi x = Ioo x a := by
        ext z
        simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
        exact and_comm
      rw [he, setLIntegral_congr Ioo_ae_eq_Ioc, hcdf a hax, intervalIntegral.integral_of_le hax.le]
      exact ofReal_integral_eq_lintegral_ofReal (hint a hax).1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => hfpos z hz.1)
  refine Measure.ext_of_Ico μ _ fun a b hab => ?_
  have hfin : ∀ c, μ (Iio c) ≠ ∞ := fun c => measure_ne_top μ _
  have hset : Ico a b = Iio b \ Iio a := by
    ext z
    simp only [mem_Ico, mem_diff, mem_Iio, not_lt]
    exact and_comm
  rw [hset, measure_diff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
    (hfin a), measure_diff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
    (by rw [← hIio a]; exact hfin a), hIio a, hIio b]

/-! ### The printed kernel -/

/-- The exponent `a = 2(ρ - crit q)/q` of the landing density. -/
def aexp (q ρ : ℝ) : ℝ := 2 * (ρ - crit q) / q

/-- The kernel `u^{a-1} (1+u)^{-4/q}` of the landing density in the variable `u = (y-x)/x`. -/
def kern (q ρ u : ℝ) : ℝ := u ^ (aexp q ρ - 1) * (1 + u) ^ (-(4 / q))

/-- The landing density on `(x, ∞)` with constant `c`. -/
def dens (q ρ x c z : ℝ) : ℝ := c * x⁻¹ * kern q ρ (x⁻¹ * (z - x))

theorem kern_pos {q ρ u : ℝ} (hu : 0 < u) : 0 < kern q ρ u :=
  mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos (by linarith) _)

theorem measurable_dens (q ρ x c : ℝ) : Measurable (dens q ρ x c) := by
  unfold dens kern
  have h : Measurable fun z : ℝ => x⁻¹ * (z - x) := measurable_const.mul (measurable_id.sub_const x)
  exact measurable_const.mul ((h.pow_const _).mul ((measurable_const.add h).pow_const _))

theorem dens_pos {q ρ x c z : ℝ} (hx : 0 < x) (hc : 0 < c) (hz : x < z) : 0 < dens q ρ x c z :=
  mul_pos (mul_pos hc (inv_pos.2 hx)) (kern_pos (mul_pos (inv_pos.2 hx) (by linarith)))

theorem intervalIntegrable_kern {q ρ : ℝ} (ha : 0 < aexp q ρ) (K : ℝ) (hK : 0 ≤ K) :
    IntervalIntegrable (kern q ρ) volume 0 K := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (aexp q ρ - 1)) volume 0 K :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine h1.mul_continuousOn ?_
  rw [uIcc_of_le hK]
  exact (continuousOn_const.add continuousOn_id).rpow_const fun u hu =>
    Or.inl (show (0 : ℝ) < 1 + u by linarith [hu.1]).ne'

theorem intervalIntegrable_dens {q ρ x c : ℝ} (hx : 0 < x) (ha : 0 < aexp q ρ) {y : ℝ}
    (hxy : x < y) : IntervalIntegrable (dens q ρ x c) volume x y := by
  have hK : 0 ≤ x⁻¹ * (y - x) := mul_nonneg (inv_nonneg.2 hx.le) (by linarith)
  have h1 := ((intervalIntegrable_kern ha _ hK).comp_mul_left (c := x⁻¹)).comp_sub_right x
  have e1 : 0 / x⁻¹ + x = x := by rw [zero_div, zero_add]
  have e2 : x⁻¹ * (y - x) / x⁻¹ + x = y := by field_simp; ring
  rw [e1, e2] at h1
  exact h1.const_mul (c * x⁻¹)

theorem integral_dens {q ρ x c : ℝ} (hx : 0 < x) (y : ℝ) :
    ∫ z in x..y, dens q ρ x c z = c * ∫ u in (0 : ℝ)..x⁻¹ * (y - x), kern q ρ u := by
  unfold dens
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun w => kern q ρ (x⁻¹ * w)) x, sub_self,
    intervalIntegral.integral_comp_mul_left (kern q ρ) (inv_ne_zero hx.ne'), mul_zero, inv_inv,
    smul_eq_mul]
  field_simp

/-! ### The landing point and exposure on a run -/

/-- On a run, `y > x` is exposed at the first contact exactly when the landing point is below
`y`. -/
theorem ae_lt_iff_exposed {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (hρ : ρ < avoid q)
    {e : Experiment} {X : e.space → Stage} (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, ∀ y : ℝ, x < y →
      (((X ω).η (sInf {t | (X ω).toDrive.contact .right 0 t})).re < y ↔
        ∃ t, (X ω).toDrive.contact .right 0 t ∧ (X ω).toDrive.exposed y t) := by
  filter_upwards [ae_tip_of_runs hq hx hρ hR] with ω ht
  obtain ⟨-, τ, -, hcon, -, hlt, hge⟩ := ht
  intro y hxy
  rw [landing_eq hcon]
  constructor
  · intro h
    refine ⟨τ, hcon, ?_⟩
    by_contra hne
    exact absurd h (not_lt.2 (hge y hxy hne))
  · rintro ⟨t, ht, he⟩
    rw [contact_unique ht hcon] at he
    exact hlt y hxy he

/-! ### Conjunct 4 -/

/-- **Conjunct 4 of node 2.4 from the printed exit probability**: if on every run the point
`y > x` is exposed at the first contact with probability `c ∫₀^{(y-x)/x} kern`, the landing law has
a positive density on `(x, ∞)` under the stage law. -/
theorem conj4_of_cdf {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (h1 : crit q < ρ)
    (h2 : ρ < avoid q)
    (hcore : ∀ (e : Experiment) (X : e.space → Stage), Runs q (w1 x ρ) e.law X →
      ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, x < y →
        e.law {ω | ∃ t, (X ω).toDrive.contact .right 0 t ∧ (X ω).toDrive.exposed y t} =
          ENNReal.ofReal (c * ∫ u in (0 : ℝ)..x⁻¹ * (y - x), kern q ρ u)) :
    IsProbabilityMeasure ((stageLaw q (.one .right x ρ)).map
        fun a => (a.η (sInf {t | a.toDrive.contact .right 0 t})).re) ∧
      ∃ f : ℝ → ℝ, Measurable f ∧ (∀ y ∈ Ioi x, 0 < f y) ∧
        (stageLaw q (.one .right x ρ)).map
          (fun a => (a.η (sInf {t | a.toDrive.contact .right 0 t})).re) =
          weight (volume.restrict (Ioi x)) f := by
  have ha : 0 < aexp q ρ := div_pos (by linarith) hq
  refine conj4_of_core hq hx h2 fun e X hR => ?_
  obtain ⟨c, hc, hcdf⟩ := hcore e X hR
  refine ⟨dens q ρ x c, measurable_dens q ρ x c, fun y hy => dens_pos hx hc hy, ?_⟩
  have hXm : Measurable X := hR.1
  have hP : IsProbabilityMeasure e.law := by
    obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
    exact hEv.1
  have hG : ∀ᵐ ω ∂e.law, X ω ∈ goodSet x hx := ae_mem_of_runs hq hx h2 hR
  have hae' : (landM x hx ∘ X) =ᵐ[e.law]
      fun ω => ((X ω).η (sInf {t | (X ω).toDrive.contact .right 0 t})).re := by
    filter_upwards [hG] with ω hω
    exact (land_eq_landM hx hω).symm
  have hAE := ((measurable_landM x hx).comp hXm).aemeasurable.congr hae'
  have hPr : IsProbabilityMeasure (e.law.map
      fun ω => ((X ω).η (sInf {t | (X ω).toDrive.contact .right 0 t})).re) := by
    refine ⟨?_⟩
    rw [Measure.map_apply_of_aemeasurable hAE MeasurableSet.univ, Set.preimage_univ]
    exact hP.measure_univ
  refine eq_weight_of_cdf (fun z hz => (dens_pos hx hc hz).le)
    (fun y hy => intervalIntegrable_dens hx ha hy) fun y hy => ?_
  rw [Measure.map_apply_of_aemeasurable hAE measurableSet_Iio, integral_dens hx, ← hcdf y hy]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ae_lt_iff_exposed hq hx h2 hR] with ω hω
  exact hω y hy

end IGBlueprint.Lib.N2_4Law
