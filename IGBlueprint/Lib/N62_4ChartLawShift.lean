import IGBlueprint.Lib.N62_4ChartLawGauss
import IGBlueprint.Lib.N62_4ChartLawCyl

/-!
# Q007 §1: strictly triangular Gaussian translations are absolutely continuous

Advisor answer 007 §1, "Local absolute continuity": for independent standard normals `X_n` and
a strictly triangular shift `Y_n = X_n + b_n(X_{<n})`, stopping the shifts before their
cumulative square sum exceeds `M` gives a law absolutely continuous with respect to the product
law, "by the uniform cylinder bound and monotone class", and on `{∑ b_n² ≤ M}` the original
transformation equals the stopped one.

The finite bound is proved in input coordinates (W2's N62_4Plan.md, 16:02 EST): with
`P_b = ∏ exp(-b_m x_m - b_m²/2)` and `P_{-b} = ∏ exp(b_m x_m - b_m²/2)`,
`P_b P_{-b} = exp(-∑ b_m²) ≥ e^{-M}`, so `1 ≤ (e^{M/2}/2)(t P_b + P_{-b}/t)` for every `t > 0`.
Integrating against the indicator of a shifted cylinder gives
`γ(T⁻¹ A) ≤ (e^{M/2}/2)(t γ(A) + 1/t)`.

* `gauss`: the product of countably many standard normals; `pre n`: the first `n` coordinates;
  `map_pre_gauss`: its image is `finiteGaussian n`.
* `shiftMap b`: the translation `x ↦ (x_n + b_n(x_{<n}))_n`; `pre_shiftMap`.
* `sumSq b n`: the partial square sum of the shifts; `sumSq_pre`.
* `shift_ac_stopped`: uniformly bounded square sums give `gauss.map (shiftMap b) ≪ gauss`.
* `shift_null`: for any measurable strictly triangular shift, the preimage of a null set meets
  the event of bounded square sums in a null set.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4ChartLaw

/-- The product of countably many standard normals. -/
def gauss : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure gauss := by
  unfold gauss
  infer_instance

/-- The first `n` coordinates of a sequence. -/
def pre (n : ℕ) (x : ℕ → ℝ) : GaussianPast n := fun i => x i

theorem measurable_pre (n : ℕ) : Measurable (pre n) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem init_pre (n : ℕ) (x : ℕ → ℝ) : Fin.init (pre (n + 1) x) = pre n x := by
  funext i
  rfl

theorem pre_last (n : ℕ) (x : ℕ → ℝ) : pre (n + 1) x (Fin.last n) = x n := rfl

/-- **The first `n` coordinates of the product are the finite product.** -/
theorem map_pre_gauss (n : ℕ) : gauss.map (pre n) = finiteGaussian n := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pre n) (MeasurableSet.univ_pi hs)]
  set t : ℕ → Set ℝ := fun m => if h : m < n then s ⟨m, h⟩ else univ with htdef
  have ht : ∀ m ∈ Finset.range n, MeasurableSet (t m) := by
    intro m _
    simp only [htdef]
    split_ifs
    · exact hs _
    · exact MeasurableSet.univ
  have he : pre n ⁻¹' (univ.pi s) = Set.pi (↑(Finset.range n)) t := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Finset.coe_range, mem_Iio]
    constructor
    · intro h m hm
      simp only [htdef, dite_eq_left hm]
      exact h ⟨m, hm⟩
    · intro h i
      have := h i i.2
      simp only [htdef, dite_eq_left i.2] at this
      exact this
  rw [he, gauss, Measure.infinitePi_pi (μ := fun _ : ℕ => gaussianReal 0 1)
      (s := Finset.range n) (t := t) ht,
    ← Fin.prod_univ_eq_prod_range (fun m => gaussianReal 0 1 (t m)) n]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [htdef, dite_eq_left i.2]

/-- The strictly triangular translation `x ↦ (x_n + b_n(x_{<n}))_n`. -/
def shiftMap (b : PredictableShift) (x : ℕ → ℝ) : ℕ → ℝ := fun n => x n + b n (pre n x)

theorem measurable_shiftMap (b : PredictableShift) (hb : ∀ n, Measurable (b n)) :
    Measurable (shiftMap b) :=
  measurable_pi_iff.2 fun n => (measurable_pi_apply n).add ((hb n).comp (measurable_pre n))

theorem pre_shiftMap (b : PredictableShift) (n : ℕ) (x : ℕ → ℝ) :
    pre n (shiftMap b x) = shiftedPrefix b n (pre n x) := by
  induction n with
  | zero =>
    funext i
    exact i.elim0
  | succ n ih =>
    simp only [shiftedPrefix, init_pre, pre_last]
    rw [← ih]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snoc', pre, shiftMap]
    · simp [snoc', pre, shiftMap]

/-! ### Closed forms of the inverse likelihoods -/

/-- The partial square sum of the shifts. -/
def sumSq (b : PredictableShift) : (n : ℕ) → GaussianPast n → ℝ
  | 0, _ => 0
  | n + 1, z => sumSq b n (Fin.init z) + b n (Fin.init z) ^ 2

/-- The partial linear sum `∑ b_m x_m`. -/
def lin (b : PredictableShift) : (n : ℕ) → GaussianPast n → ℝ
  | 0, _ => 0
  | n + 1, z => lin b n (Fin.init z) + b n (Fin.init z) * z (Fin.last n)

/-- The opposite shift. -/
def negShift (b : PredictableShift) : PredictableShift := fun n z => -b n z

theorem measurable_sumSq (b : PredictableShift) (hb : ∀ n, Measurable (b n)) (n : ℕ) :
    Measurable (sumSq b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp (measurable_init n)).add (((hb n).comp (measurable_init n)).pow_const 2)

theorem sumSq_pre (b : PredictableShift) (n : ℕ) (x : ℕ → ℝ) :
    sumSq b n (pre n x) = ∑ m ∈ Finset.range n, b m (pre m x) ^ 2 := by
  induction n with
  | zero => simp [sumSq]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [sumSq, init_pre]

theorem prefixTilt_eq (b : PredictableShift) (n : ℕ) (z : GaussianPast n) :
    prefixTilt b n z = ENNReal.ofReal (Real.exp (-lin b n z - sumSq b n z / 2)) := by
  induction n with
  | zero => simp [prefixTilt, lin, sumSq]
  | succ n ih =>
    simp only [prefixTilt, lin, sumSq, ih, gaussianTilt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring

theorem lin_neg (b : PredictableShift) (n : ℕ) (z : GaussianPast n) :
    lin (negShift b) n z = -lin b n z := by
  induction n with
  | zero => simp [lin]
  | succ n ih =>
    simp only [lin, ih, negShift]
    ring

theorem sumSq_neg (b : PredictableShift) (n : ℕ) (z : GaussianPast n) :
    sumSq (negShift b) n z = sumSq b n z := by
  induction n with
  | zero => simp [sumSq]
  | succ n ih => simp only [sumSq, ih, negShift, neg_sq]

/-- **The arithmetic-geometric mean bound** on the two inverse likelihoods. -/
theorem one_le_tilts (b : PredictableShift) {M t : ℝ} (ht : 0 < t) (n : ℕ) (z : GaussianPast n)
    (hz : sumSq b n z ≤ M) :
    1 ≤ ENNReal.ofReal (Real.exp (M / 2) / 2) *
      (ENNReal.ofReal t * prefixTilt b n z + prefixTilt (negShift b) n z * ENNReal.ofReal (1 / t)) := by
  rw [prefixTilt_eq, prefixTilt_eq, lin_neg, sumSq_neg]
  set l := lin b n z
  set S := sumSq b n z
  set p := Real.exp (-l - S / 2) with hpdef
  set q := Real.exp (-(-l) - S / 2) with hqdef
  have hp : 0 < p := Real.exp_pos _
  have hq : 0 < q := Real.exp_pos _
  set E := Real.exp (M / 2) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have key : 1 ≤ E / 2 * (t * p + q * (1 / t)) := by
    have hpq : p * q = Real.exp (-S) := by
      rw [hpdef, hqdef, ← Real.exp_add]
      congr 1
      ring
    have hS : Real.exp (-M) ≤ Real.exp (-S) := Real.exp_le_exp.2 (by linarith)
    have hEE : E * E * Real.exp (-M) = 1 := by
      rw [hEdef, ← Real.exp_add, ← Real.exp_add, show M / 2 + M / 2 + -M = 0 by ring,
        Real.exp_zero]
    set a := t * p with hadef
    set c := q * (1 / t) with hcdef
    have ha : 0 < a := by positivity
    have hc : 0 < c := by positivity
    have hac : a * c = p * q := by
      rw [hadef, hcdef]
      field_simp
    have h2 : 1 ≤ E * E * (a * c) := by
      rw [hac, hpq]
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ E * E)
      linarith
    have hsq : 4 * (a * c) ≤ (a + c) ^ 2 := by nlinarith [sq_nonneg (a - c)]
    have h4 : 4 ≤ (E * (a + c)) ^ 2 := by
      calc (4 : ℝ) ≤ 4 * (E * E * (a * c)) := by linarith
        _ = (E * E) * (4 * (a * c)) := by ring
        _ ≤ (E * E) * (a + c) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (E * (a + c)) ^ 2 := by ring
    have hX : 0 ≤ E * (a + c) := by positivity
    have hX2 : 2 ≤ E * (a + c) := by nlinarith
    have : E / 2 * (a + c) = E * (a + c) / 2 := by ring
    rw [this]
    linarith
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (E / 2 * (t * p + q * (1 / t))) := ENNReal.ofReal_le_ofReal key
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul ht.le, ENNReal.ofReal_mul hq.le]

/-! ### The finite and the cylinder bound -/

/-- **The finite bound**: a shifted finite cylinder has probability at most
`(e^{M/2}/2)(t γ(A) + 1/t)`. -/
theorem finite_bound (b : PredictableShift) (hb : ∀ n, Measurable (b n)) {M t : ℝ} (ht : 0 < t)
    (n : ℕ) (hM : ∀ z, sumSq b n z ≤ M) {A : Set (GaussianPast n)} (hA : MeasurableSet A) :
    finiteGaussian n (shiftedPrefix b n ⁻¹' A) ≤ ENNReal.ofReal (Real.exp (M / 2) / 2) *
      (ENNReal.ofReal t * finiteGaussian n A + ENNReal.ofReal (1 / t)) := by
  set K := ENNReal.ofReal (Real.exp (M / 2) / 2) with hK
  set S := shiftedPrefix b n with hSdef
  have hS : Measurable S := measurable_shiftedPrefix b hb n
  have hP : Measurable (prefixTilt b n) := measurable_prefixTilt b hb n
  have hQ : Measurable (prefixTilt (negShift b) n) :=
    measurable_prefixTilt (negShift b) (fun m => (hb m).neg) n
  have hind : Measurable (A.indicator (1 : GaussianPast n → ℝ≥0∞)) :=
    measurable_const.indicator hA
  have hX : Measurable (fun z => prefixTilt b n z * A.indicator 1 (S z)) :=
    hP.mul (hind.comp hS)
  have hX' : Measurable (fun z => ENNReal.ofReal t * (prefixTilt b n z * A.indicator 1 (S z))) :=
    hX.const_mul _
  have hpre : finiteGaussian n (S ⁻¹' A) = ∫⁻ z, A.indicator 1 (S z) ∂finiteGaussian n := by
    rw [← lintegral_indicator_one (hS hA)]
    refine lintegral_congr fun z => ?_
    by_cases hz : S z ∈ A
    · rw [Set.indicator_of_mem (show z ∈ S ⁻¹' A from hz), Set.indicator_of_mem hz]
      rfl
    · rw [Set.indicator_of_notMem (show z ∉ S ⁻¹' A from hz), Set.indicator_of_notMem hz]
  have hone : ∫⁻ z, prefixTilt (negShift b) n z ∂finiteGaussian n = 1 := by
    have h := lintegral_prefixTilt_map (negShift b) (fun m => (hb m).neg) n
      (f := fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [mul_one] at h
    rw [h, lintegral_const, measure_univ, one_mul]
  have hmain : ∫⁻ z, prefixTilt b n z * A.indicator 1 (S z) ∂finiteGaussian n =
      finiteGaussian n A := by
    rw [lintegral_prefixTilt_map b hb n hind, lintegral_indicator_one hA]
  calc finiteGaussian n (S ⁻¹' A) = ∫⁻ z, A.indicator 1 (S z) ∂finiteGaussian n := hpre
    _ ≤ ∫⁻ z, K * (ENNReal.ofReal t * (prefixTilt b n z * A.indicator 1 (S z)) +
          prefixTilt (negShift b) n z * ENNReal.ofReal (1 / t)) ∂finiteGaussian n := by
        refine lintegral_mono fun z => ?_
        by_cases hz : S z ∈ A
        · simp only [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
          exact one_le_tilts b ht n z (hM z)
        · simp only [Set.indicator_of_notMem hz]
          exact bot_le
    _ = K * (ENNReal.ofReal t * finiteGaussian n A + ENNReal.ofReal (1 / t)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hX',
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const _ hQ, hmain, hone,
          one_mul]

theorem toReal_bound {a c : ℝ≥0∞} {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (hc : c ≠ ⊤)
    (h : a ≤ ENNReal.ofReal K * (ENNReal.ofReal t * c + ENNReal.ofReal (1 / t))) :
    a.toReal ≤ K * (t * c.toReal + 1 / t) := by
  have h1 : ENNReal.ofReal t * c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc
  have hR : ENNReal.ofReal K * (ENNReal.ofReal t * c + ENNReal.ofReal (1 / t)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top⟩)
  calc a.toReal ≤ (ENNReal.ofReal K * (ENNReal.ofReal t * c + ENNReal.ofReal (1 / t))).toReal :=
        ENNReal.toReal_mono hR h
    _ = K * (t * c.toReal + 1 / t) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal ht.le,
          ENNReal.toReal_ofReal (by positivity)]

/-- **The cylinder bound** for a shift with uniformly bounded square sums. -/
theorem cylinder_bound (b : PredictableShift) (hb : ∀ n, Measurable (b n)) {M : ℝ}
    (hM : ∀ n z, sumSq b n z ≤ M) :
    ∀ A ∈ measurableCylinders (fun _ : ℕ => ℝ), ∀ t : ℝ, 0 < t →
      (gauss.map (shiftMap b)).real A ≤ Real.exp (M / 2) / 2 * (t * gauss.real A + 1 / t) := by
  intro A hA t ht
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hA
  set n := s.sup id + 1 with hn
  have hsn : ∀ i ∈ s, i < n := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  set r : GaussianPast n → (s → ℝ) := fun z i => z ⟨i, hsn i i.2⟩ with hrdef
  have hr : Measurable r := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hcyl : cylinder s S = pre n ⁻¹' (r ⁻¹' S) := by
    ext x
    rfl
  have hA' : MeasurableSet (r ⁻¹' S) := hr hS
  have hT := measurable_shiftMap b hb
  have hcomp : pre n ∘ shiftMap b = shiftedPrefix b n ∘ pre n := by
    funext x
    exact pre_shiftMap b n x
  have h1 : (gauss.map (shiftMap b)) (cylinder s S) =
      finiteGaussian n (shiftedPrefix b n ⁻¹' (r ⁻¹' S)) := by
    rw [hcyl, Measure.map_apply hT ((measurable_pre n) hA'), ← preimage_comp, hcomp,
      preimage_comp, ← Measure.map_apply (measurable_pre n)
        ((measurable_shiftedPrefix b hb n) hA'), map_pre_gauss]
  have h2 : gauss (cylinder s S) = finiteGaussian n (r ⁻¹' S) := by
    rw [hcyl, ← Measure.map_apply (measurable_pre n) hA', map_pre_gauss]
  have hb' := finite_bound b hb ht n (hM n) hA'
  rw [← h1, ← h2] at hb'
  exact toReal_bound (by positivity) ht (measure_ne_top _ _) hb'

/-- **Stopped triangular translations are absolutely continuous.** -/
theorem shift_ac_stopped (b : PredictableShift) (hb : ∀ n, Measurable (b n)) {M : ℝ}
    (hM : ∀ n z, sumSq b n z ≤ M) : gauss.map (shiftMap b) ≪ gauss :=
  ac_of_cylinder_bound (by positivity) (cylinder_bound b hb hM)

/-! ### Localization -/

/-- The shifts stopped before their cumulative square sum exceeds `M`. -/
def stopShift (b : PredictableShift) (M : ℝ) : PredictableShift :=
  fun n z => if sumSq b n z + b n z ^ 2 ≤ M then b n z else 0

theorem measurable_stopShift (b : PredictableShift) (hb : ∀ n, Measurable (b n)) (M : ℝ) (n : ℕ) :
    Measurable (stopShift b M n) :=
  Measurable.ite (measurableSet_le ((measurable_sumSq b hb n).add ((hb n).pow_const 2))
    measurable_const) (hb n) measurable_const

theorem sumSq_stopShift (b : PredictableShift) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (z : GaussianPast n) :
    sumSq (stopShift b M) n z ≤ M ∧ (sumSq b n z ≤ M → sumSq (stopShift b M) n z = sumSq b n z) := by
  induction n with
  | zero => simp [sumSq, hM]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (Fin.init z)
    simp only [sumSq]
    by_cases hc : sumSq b n (Fin.init z) + b n (Fin.init z) ^ 2 ≤ M
    · have hst : stopShift b M n (Fin.init z) = b n (Fin.init z) := by
        simp only [stopShift]
        exact ite_eq_left hc
      have hle : sumSq b n (Fin.init z) ≤ M := by nlinarith [sq_nonneg (b n (Fin.init z))]
      rw [hst, ih2 hle]
      exact ⟨hc, fun _ => rfl⟩
    · have hst : stopShift b M n (Fin.init z) = 0 := by
        simp only [stopShift]
        exact ite_eq_right hc
      rw [hst]
      refine ⟨by simpa using ih1, fun h => absurd h hc⟩

theorem shiftMap_stop_eq (b : PredictableShift) (M : ℝ) (x : ℕ → ℝ)
    (hx : ∀ n, sumSq b n (pre n x) ≤ M) : shiftMap (stopShift b M) x = shiftMap b x := by
  funext n
  simp only [shiftMap, stopShift]
  have h := hx (n + 1)
  simp only [sumSq, init_pre] at h
  rw [ite_eq_left h]

/-- **Triangular translations preserve null sets on the event of bounded square sums.** -/
theorem shift_null (b : PredictableShift) (hb : ∀ n, Measurable (b n)) {S : Set (ℕ → ℝ)}
    (hS : gauss S = 0) :
    gauss ({x | ∃ M : ℕ, ∀ n, sumSq b n (pre n x) ≤ M} ∩ shiftMap b ⁻¹' S) = 0 := by
  have hsub : {x | ∃ M : ℕ, ∀ n, sumSq b n (pre n x) ≤ M} ∩ shiftMap b ⁻¹' S ⊆
      ⋃ M : ℕ, shiftMap (stopShift b M) ⁻¹' S := by
    rintro x ⟨⟨M, hM⟩, hx⟩
    refine mem_iUnion.2 ⟨M, ?_⟩
    show shiftMap (stopShift b M) x ∈ S
    rw [shiftMap_stop_eq b M x hM]
    exact hx
  refine measure_mono_null hsub (measure_iUnion_null fun M => ?_)
  have hac := shift_ac_stopped (stopShift b M) (measurable_stopShift b hb M)
    (fun n z => (sumSq_stopShift b (Nat.cast_nonneg M) n z).1)
  exact nonpos_iff_eq_zero.1 ((Measure.le_map_apply
    (measurable_shiftMap _ (measurable_stopShift b hb M)).aemeasurable S).trans (hac hS).le)

end IGBlueprint.Lib.N62_4ChartLaw
