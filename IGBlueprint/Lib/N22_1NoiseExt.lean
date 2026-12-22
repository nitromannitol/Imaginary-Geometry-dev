import IGBlueprint.Lib.N22_1FinPathDef

/-!
# Node 22.1, uniqueness: measures on paths over the rationals

A measure on `ℚ → ℝ`, finite where one early coordinate is bounded, is determined by the
integrals of `b (y (t 0)) * ∏ exp (i ξ_j (y (t (j+1)) - y (t j)))` (`path_ext`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Noise

/-- A cutoff which is one on `[-R, R]`. -/
def cutB (R : ℝ) (x : ℝ) : ℝ := max 0 (min 1 (R + 1 - |x|))

theorem continuous_cutB (R : ℝ) : Continuous (cutB R) := by unfold cutB; fun_prop

theorem cutB_nonneg (R x : ℝ) : 0 ≤ cutB R x := le_max_left _ _

theorem cutB_le_one (R x : ℝ) : cutB R x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutB_eq_one {R x : ℝ} (h : |x| ≤ R) : cutB R x = 1 := by
  unfold cutB; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cutB_eq_zero {R x : ℝ} (h : R + 1 < |x|) : cutB R x = 0 := by
  unfold cutB; exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The first coordinate and the increments. -/
def incr (t : ℕ → ℚ) (n : ℕ) (y : ℚ → ℝ) : ℝ × (Fin n → ℝ) :=
  (y (t 0), fun i => y (t (i + 1)) - y (t i))

theorem measurable_incr (t : ℕ → ℚ) (n : ℕ) : Measurable (incr t n) := by
  unfold incr; fun_prop

theorem dual_apply {n : ℕ} (L : StrongDual ℝ (ℝ × (Fin n → ℝ))) (x : ℝ) (δ : Fin n → ℝ) :
    L (x, δ) = L (1, 0) * x + ∑ i, L (0, Pi.single i 1) * δ i := by
  have h1 : ((x, δ) : ℝ × (Fin n → ℝ)) = x • ((1, 0) : ℝ × (Fin n → ℝ)) +
      ∑ i, δ i • ((0, Pi.single i 1) : ℝ × (Fin n → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, Prod.snd_sum, zero_add]
      exact (pi_eq_sum_univ' δ).trans (by simp)
  rw [h1, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {M M' : Measure (ℚ → ℝ)} {S₁ : ℝ}

/-- The weighted law of the increments. -/
def wlaw (M : Measure (ℚ → ℝ)) (t : ℕ → ℚ) (n : ℕ) (R : ℝ) : Measure (ℝ × (Fin n → ℝ)) :=
  (M.map (incr t n)).withDensity fun z => ENNReal.ofReal (cutB R z.1)

theorem finite_wlaw (hf : ∀ q : ℚ, (q : ℝ) ≤ S₁ → ∀ R : ℝ, M {y | |y q| ≤ R} < ⊤)
    {t : ℕ → ℚ} (ht : (t 0 : ℝ) ≤ S₁) (n : ℕ) (R : ℝ) : IsFiniteMeasure (wlaw M t n R) := by
  refine ⟨?_⟩
  unfold wlaw
  have hc := (continuous_cutB R).measurable
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_map (by fun_prop) (measurable_incr t n)]
  refine lt_of_le_of_lt ?_ (hf (t 0) ht (R + 1))
  have hs : MeasurableSet {y : ℚ → ℝ | |y (t 0)| ≤ R + 1} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← lintegral_indicator_one hs]
  refine lintegral_mono fun y => ?_
  show ENNReal.ofReal (cutB R (y (t 0))) ≤ _
  by_cases h : |y (t 0)| ≤ R + 1
  · rw [indicator_of_mem (show y ∈ {y : ℚ → ℝ | |y (t 0)| ≤ R + 1} from h)]
    exact ENNReal.ofReal_le_one.2 (cutB_le_one _ _)
  · rw [cutB_eq_zero (not_le.1 h)]; simp

theorem charFun_wlaw (t : ℕ → ℚ) (n : ℕ) (R : ℝ) (L : StrongDual ℝ (ℝ × (Fin n → ℝ)))
    (ξ : ℕ → ℝ) (hξ : ∀ i : Fin n, ξ i = L (0, Pi.single i 1)) :
    charFunDual (wlaw M t n R) L =
      ∫ y, ((cutB R (y (t 0)) : ℂ) * Complex.exp (Complex.I * (L (1, 0) * y (t 0) : ℝ))) *
        ∏ i ∈ Finset.range n, Complex.exp (Complex.I * (ξ i * (y (t (i + 1)) - y (t i)) : ℝ)) ∂M := by
  have hc := (continuous_cutB R).measurable
  rw [charFunDual_apply, wlaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integral_map
      (measurable_incr t n).aemeasurable (by
        refine Measurable.aestronglyMeasurable ?_
        have := L.continuous.measurable
        fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [incr]
  rw [ENNReal.toReal_ofReal (cutB_nonneg _ _), dual_apply, Complex.real_smul, mul_assoc,
    ← Complex.exp_sum, ← Complex.exp_add, ← Fin.sum_univ_eq_sum_range
      (fun i => Complex.I * ((ξ i * (y (t (i + 1)) - y (t i)) : ℝ) : ℂ))]
  simp only [hξ]
  congr 2
  push_cast
  rw [add_mul, Finset.sum_mul, mul_comm Complex.I]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The law of the increments is determined by the exponentials.** -/
theorem map_incr_eq (hf : ∀ q : ℚ, (q : ℝ) ≤ S₁ → ∀ R : ℝ, M {y | |y q| ≤ R} < ⊤)
    (hf' : ∀ q : ℚ, (q : ℝ) ≤ S₁ → ∀ R : ℝ, M' {y | |y q| ≤ R} < ⊤)
    (h : ∀ b : ℝ → ℂ, Continuous b → HasCompactSupport b → ∀ (n : ℕ) (t : ℕ → ℚ) (ξ : ℕ → ℝ),
      Monotone t → (t 0 : ℝ) ≤ S₁ →
        ∫ y, b (y (t 0)) * ∏ i ∈ Finset.range n,
          Complex.exp (Complex.I * (ξ i * (y (t (i + 1)) - y (t i)) : ℝ)) ∂M =
        ∫ y, b (y (t 0)) * ∏ i ∈ Finset.range n,
          Complex.exp (Complex.I * (ξ i * (y (t (i + 1)) - y (t i)) : ℝ)) ∂M')
    {t : ℕ → ℚ} (hm : Monotone t) (ht : (t 0 : ℝ) ≤ S₁) (n : ℕ) :
    M.map (incr t n) = M'.map (incr t n) := by
  have key : ∀ R : ℕ, wlaw M t n R = wlaw M' t n R := fun R => by
    have := finite_wlaw hf ht n R
    have := finite_wlaw hf' ht n R
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let ξ : ℕ → ℝ := fun i => if hi : i < n then L (0, Pi.single ⟨i, hi⟩ 1) else 0
    have hξ : ∀ i : Fin n, ξ i = L (0, Pi.single i 1) := fun i => by simp [ξ]
    rw [charFun_wlaw t n R L ξ hξ, charFun_wlaw t n R L ξ hξ]
    refine h (fun x => (cutB R x : ℂ) * Complex.exp (Complex.I * (L (1, 0) * x : ℝ))) ?_ ?_
      n t ξ hm ht
    · have := continuous_cutB R
      fun_prop
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (R + 1)) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
      simp only [cutB_eq_zero hx, Complex.ofReal_zero, zero_mul]
  have hs : ∀ R : ℕ, MeasurableSet {z : ℝ × (Fin n → ℝ) | |z.1| ≤ R} := fun R =>
    measurableSet_le (by fun_prop) measurable_const
  have hr : ∀ (M : Measure (ℚ → ℝ)) (R : ℕ), (M.map (incr t n)).restrict {z | |z.1| ≤ R} =
      (wlaw M t n R).restrict {z | |z.1| ≤ R} := fun M R => by
    unfold wlaw
    rw [restrict_withDensity (hs R)]
    conv_lhs => rw [← withDensity_one (μ := (M.map (incr t n)).restrict {z | |z.1| ≤ R})]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem (hs R)] with z hz
    rw [cutB_eq_one hz]; simp
  refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun R : ℕ => {z : ℝ × (Fin n → ℝ) | |z.1| ≤ R})
    ?_).2 fun R => ?_
  · exact eq_univ_of_forall fun z => mem_iUnion.2 (exists_nat_ge |z.1|)
  · rw [hr, hr, key]

/-- An increasing enumeration of a finite set of rationals. -/
theorem exists_enum (I : Finset ℚ) (hI : I.Nonempty) : ∃ (n : ℕ) (t : ℕ → ℚ), Monotone t ∧
    (∀ q ∈ I, t 0 ≤ q) ∧ ∀ q ∈ I, ∃ j ≤ n, t j = q := by
  have hc : 0 < I.card := Finset.card_pos.2 hI
  refine ⟨I.card - 1, fun i => I.orderEmbOfFin rfl ⟨min i (I.card - 1),
    (min_le_right _ _).trans_lt (by omega)⟩, ?_, ?_, ?_⟩
  · intro i j hij
    refine (I.orderEmbOfFin rfl).monotone ?_
    exact Fin.mk_le_mk.2 (min_le_min_right _ hij)
  all_goals
    intro q hq
    obtain ⟨k, hk⟩ : q ∈ range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hq
  · rw [← hk]
    exact (I.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 (by simp))
  · have hk2 := k.2
    refine ⟨k, by omega, ?_⟩
    rw [← hk]
    exact congrArg (I.orderEmbOfFin rfl) (Fin.ext (min_eq_left (Nat.le_sub_one_of_lt k.2)))

/-- **A measure on paths is determined by the exponentials of the increments.** -/
theorem path_ext (hf : ∀ q : ℚ, (q : ℝ) ≤ S₁ → ∀ R : ℝ, M {y | |y q| ≤ R} < ⊤)
    (hf' : ∀ q : ℚ, (q : ℝ) ≤ S₁ → ∀ R : ℝ, M' {y | |y q| ≤ R} < ⊤)
    (h : ∀ b : ℝ → ℂ, Continuous b → HasCompactSupport b → ∀ (n : ℕ) (t : ℕ → ℚ) (ξ : ℕ → ℝ),
      Monotone t → (t 0 : ℝ) ≤ S₁ →
        ∫ y, b (y (t 0)) * ∏ i ∈ Finset.range n,
          Complex.exp (Complex.I * (ξ i * (y (t (i + 1)) - y (t i)) : ℝ)) ∂M =
        ∫ y, b (y (t 0)) * ∏ i ∈ Finset.range n,
          Complex.exp (Complex.I * (ξ i * (y (t (i + 1)) - y (t i)) : ℝ)) ∂M') : M = M' := by
  obtain ⟨q₀, hq₀⟩ := exists_rat_lt S₁
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders fun _ : ℚ => ℝ)
    (fun R : ℕ => {y | |y q₀| ≤ R}) (generateFrom_measurableCylinders (α := fun _ : ℚ => ℝ)).symm
    isPiSystem_measurableCylinders ?_ (fun R => ?_) (fun R => (hf q₀ hq₀.le R).ne) fun s hs => ?_
  · exact eq_univ_of_forall fun y => mem_iUnion.2 (exists_nat_ge |y q₀|)
  · refine (mem_measurableCylinders _).2 ⟨{q₀}, {x | |x ⟨q₀, by simp⟩| ≤ R},
      measurableSet_le (by fun_prop) measurable_const, rfl⟩
  · obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hs
    obtain ⟨n, t, hm, h0, hj⟩ := exists_enum (insert q₀ I) (Finset.insert_nonempty _ _)
    have ht : (t 0 : ℝ) ≤ S₁ :=
      (Rat.cast_le.2 (h0 q₀ (Finset.mem_insert_self _ _))).trans hq₀.le
    choose! j hjn hjt using fun q (hq : q ∈ I) => hj q (Finset.mem_insert_of_mem hq)
    let g : ℝ × (Fin n → ℝ) → (I → ℝ) := fun z q =>
      z.1 + ∑ i : Fin n, if (i : ℕ) < j q then z.2 i else 0
    have hg : Measurable g := by
      refine Measurable.of_eval fun q => measurable_fst.add
        (Finset.measurable_fun_sum _ fun i _ => ?_)
      by_cases hi : (i : ℕ) < j q
      · simp only [hi, ite_true]; fun_prop
      · simp only [hi, ite_false]; fun_prop
    have e : cylinder I S = incr t n ⁻¹' (g ⁻¹' S) := by
      have : ∀ y : ℚ → ℝ, I.restrict y = g (incr t n y) := fun y => by
        funext q
        have h1 := hjn q q.2
        have h2 := hjt q q.2
        simp only [g, incr, Finset.restrict]
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j q then y (t (i + 1)) - y (t i) else 0) n,
          ← Finset.sum_filter]
        have h3 : (Finset.range n).filter (fun i => i < j q) = Finset.range (j q) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [h3, Finset.sum_range_sub (fun i => y (t i)), h2]
        ring
      ext y
      show I.restrict y ∈ S ↔ g (incr t n y) ∈ S
      rw [this]
    have h1 := map_incr_eq hf hf' h hm ht n
    rw [e, ← Measure.map_apply (measurable_incr t n) (hg hS), h1,
      Measure.map_apply (measurable_incr t n) (hg hS)]

end IGBlueprint.Lib.N22_1Noise
