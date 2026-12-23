import IGBlueprint.Lib.N30_4FinFldA
import IGBlueprint.Lib.N30_3FinGl
import IGBlueprint.Lib.N25_4FinSel

/-!
# Node 30.4: the field is read from the mean and the field off the observed set

`Off`: the record and the patch of the field on a random window `A` which is read from the record. `rec_lim`, `rec_fld`: a
limit of readings is a reading, and a field is read if all its pairings are. `pos_read`: if the field has, given the record, the
Green law of the window `A` with a mean which is read from the record, then the field is read from the record and its patch
on `A`. A test is replaced by a Laplacian of a function of `A`, chosen from a countable list by the window (`N25_4Fin.Rs`); the
residual field does not see the difference.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N30_4FinFld
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  LQGMetric.MarkovExt LQGMetric.MarkovGerm LQGMetric.MarkovAsm N25_4Fin N2_3

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Type} [MeasurableSpace X]

/-! ### Readings -/

/-- **A limit of readings is a reading.** -/
theorem rec_lim {ξ : Ω → X} (hξ : AEMeasurable ξ P) {y : Ω → ℝ} (f : ℕ → X → ℝ) (hf : ∀ k, Measurable (f k))
    (h : ∀ᵐ x ∂P, Tendsto (fun k => f k (ξ x)) atTop (𝓝 (y x))) : Recovers P ξ y := by
  have hS : MeasurableSet {a | ∃ l, Tendsto (fun k => f k a) atTop (𝓝 l)} := measurableSet_exists_tendsto hf
  obtain ⟨g, hg, hgl⟩ := measurable_limit_of_tendsto_metrizable_ae (μ := P.map ξ) (fun n => (hf n).aemeasurable)
    ((ae_map_iff hξ hS).2 (h.mono fun x hx => ⟨_, hx⟩))
  refine ⟨hξ, g, hg, ?_⟩
  filter_upwards [ae_of_ae_map hξ hgl, h] with x h1 h2 using tendsto_nhds_unique h1 h2

/-- **A field is read if its pairings with countably many tests are.** -/
theorem rec_fld {U : Window} {ξ : Ω → X} {T : Ω → Fld U} (h : ∀ φ : Test U, Recovers P ξ fun x => T x φ) :
    Recovers P ξ T := by
  choose hξ g hg hgl using h
  let code (T : Fld U) (j : ℕ × ℕ) := T (distGen U j)
  have hc : Measurable code := measurable_pi_iff.2 fun j => measurable_distOn_apply _
  let e := hc.measurableEmbedding (injective_distOn_pairings U)
  refine ⟨hξ 0, fun a => e.invFun fun j => g (distGen U j) a, e.measurable_invFun.comp
    (measurable_pi_iff.2 fun j => hg _), ?_⟩
  filter_upwards [ae_all_iff.2 fun j : ℕ × ℕ => hgl (distGen U j)] with x hx
  show e.invFun (fun j => g (distGen U j) (ξ x)) = T x
  rw [show (fun j => g (distGen U j) (ξ x)) = code (T x) from funext hx, e.leftInverse_invFun]

/-! ### The patch on a random window -/

/-- The field on a window inside `U`. -/
def cutP (U : Window) (q : Window × Fld U) : Patch := ⟨q.1 ⊓ U, restrictField (q.1 ⊓ U) q.2⟩

theorem cutP_eq {U V : Window} (h : V ≤ U) (T : Fld U) : cutP U (V, T) = ⟨V, restrictField V T⟩ := by
  have e : V ⊓ U = V := inf_eq_left.2 h
  show (⟨V ⊓ U, restrictField (V ⊓ U) T⟩ : Patch) = _
  rw [e]

theorem read_cut {U V : Window} (hV : V ≤ U) (T : Fld U) (φ : PlaneTest) (h : tsupport (φ : ℂ → ℝ) ⊆ points V) :
    (⟨V, restrictField V T⟩ : Patch).read φ = T (asTest U φ) := by
  show (if tsupport (φ : ℂ → ℝ) ⊆ points V then restrictField V T (asTest V φ) else 0) = _
  rw [ite_eq_left h, IGBlueprint.Lib.N2_3R.restrictField_apply hV]
  congr 2
  exact coe_asTest φ h

theorem measurable_inf (U : Window) : Measurable fun V : Window => V ⊓ U := by
  refine measurable_generateFrom ?_
  rintro _ ⟨O, hO, rfl⟩
  have e : (fun V : Window => V ⊓ U) ⁻¹' {V : Window | (O \ points V).Nonempty} =
      {V : Window | (O \ points V).Nonempty} ∪ {V : Window | (O \ points U).Nonempty} := by
    ext V
    constructor
    · rintro ⟨z, hz, hzV⟩
      by_cases h : z ∈ points V
      · exact Or.inr ⟨z, hz, fun h' => hzV ⟨h, h'⟩⟩
      · exact Or.inl ⟨z, hz, h⟩
    · rintro (⟨z, hz, hzV⟩ | ⟨z, hz, hzV⟩)
      · exact ⟨z, hz, fun h => hzV h.1⟩
      · exact ⟨z, hz, fun h => hzV h.2⟩
  rw [e]
  have h1 : MeasurableSet {V : Window | (O \ points V).Nonempty} := MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩
  exact h1.union (MeasurableSet.const _)

theorem measurable_cutP (U : Window) : Measurable (cutP U) := by
  refine measurable_patch_iff.2 ⟨(measurable_inf U).comp measurable_fst, fun φ => ?_⟩
  have e : (fun q => (cutP U q).read φ) = fun q : Window × Fld U =>
      if tsupport (φ : ℂ → ℝ) ⊆ points (q.1 ⊓ U) then q.2 (asTest U φ) else 0 := by
    funext q
    by_cases h : tsupport (φ : ℂ → ℝ) ⊆ points (q.1 ⊓ U)
    · rw [ite_eq_left h]; exact read_cut inf_le_right q.2 φ h
    · rw [ite_eq_right h]; exact ite_eq_right h
  rw [e]
  exact Measurable.ite (measurable_fst (measurableSet_sub_inf φ.hasCompactSupport.isCompact U))
    ((measurable_distOn_apply _).comp measurable_snd) measurable_const

/-- The record and the field on the window. -/
def Off {U : Window} (R : Ω → X) (A : Ω → Window) (T : Ω → Fld U) (x : Ω) : X × Patch :=
  (R x, (⟨A x, restrictField (A x) (T x)⟩ : Patch))

theorem aem_off {U : Window} {R : Ω → X} (hR : AEMeasurable R P) {a : X → Window} (ha : Measurable a) {A : Ω → Window}
    (hA : ∀ᵐ x ∂P, A x = a (R x)) (hle : ∀ᵐ x ∂P, A x ≤ U) {T : Ω → Fld U} (hT : AEMeasurable T P) :
    AEMeasurable (Off R A T) P := by
  refine (hR.prodMk ((measurable_cutP U).comp_aemeasurable ((ha.comp_aemeasurable hR).prodMk hT))).congr ?_
  filter_upwards [hA, hle] with x h1 h2
  show (R x, cutP U (a (R x), T x)) = _
  rw [← h1, cutP_eq h2]; rfl

/-! ### The residual on one test -/

/-- **Second moment of the residual** on an event of the conditioning. -/
theorem sq_on {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {U : Window} {T M : Ω → Fld U}
    {A : Ω → Window} (hT : AEMeasurable T P) (hM : GreenGiven P G T M fun x => points (A x))
    (hA : ∀ᵐ x ∂P, A x ≤ U ∧ ZBAdmissible (A x)) (φ : Test U) {S : Set Ω} (hS : MeasurableSet[G] S) {C : ℝ} (hC : 0 < C)
    (hV : ∀ᵐ x ∂P, x ∈ S → greenCov (points (A x)) φ φ ≤ C) :
    ∫⁻ x in S, ENNReal.ofReal ((T x φ - M x φ) ^ 2) ∂P ≤ ENNReal.ofReal (8 * C) * P S := by
  obtain ⟨M₀, hM₀, hMe⟩ := N26_1Fin.exists_mean_version hM
  have hSm := hG _ hS
  have hc0 : 0 < √C := Real.sqrt_pos.2 hC
  -- one sign
  have one : ∀ c : ℝ, c ^ 2 * C = 1 → ∫⁻ x in S, ENNReal.ofReal (Real.exp (c * (T x φ - M x φ))) ∂P ≤
      ENNReal.ofReal 2 * P S := fun c hc => by
    have hw : Measurable[G] fun x => S.indicator (fun x => ENNReal.ofReal (Real.exp (-(M₀ x (c • φ : Test U))))) x := by
      refine Measurable.indicator ?_ hS
      exact ((Real.measurable_exp.comp ((measurable_distOn_apply (c • φ : Test U)).comp hM₀).neg)).ennreal_ofReal
    have key := N30_3FinGl.green_lap G P T M A hG hT hM hA (c • φ : Test U) _ hw
    rw [← lintegral_indicator hSm]
    refine (le_of_eq (lintegral_congr_ae ?_)).trans (key.le.trans ((lintegral_mono_ae ?_).trans_eq
      (lintegral_indicator_const hSm (ENNReal.ofReal 2))))
    · filter_upwards [hMe] with x hx
      by_cases h : x ∈ S
      · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hx,
          map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        congr 2; ring
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    · filter_upwards [hMe, hA, hV] with x hx h1 h2
      by_cases h : x ∈ S
      · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hx,
          neg_add_cancel_left, N30_3FinGl.cov_smul h1.2]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : c ^ 2 * greenCov (points (A x)) φ φ / 2 ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left (h2 h) (sq_nonneg c)
          linarith
        refine (Real.exp_le_exp.2 h3).trans ?_
        have h4 := Real.exp_one_lt_d9
        have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  have hs : (√C)⁻¹ ^ 2 * C = 1 := by rw [inv_pow, Real.sq_sqrt hC.le, inv_mul_cancel₀ hC.ne']
  have h1 := one (√C)⁻¹ hs
  have h2 := one (-(√C)⁻¹) (by rw [neg_sq]; exact hs)
  -- the square against the two exponentials
  have h3 : ∀ y : ℝ, y ^ 2 ≤ 2 * C * (Real.exp ((√C)⁻¹ * y) + Real.exp (-(√C)⁻¹ * y)) := fun y => by
    have h4 : ((√C)⁻¹ * y) ^ 2 / 2 ≤ Real.exp |(√C)⁻¹ * y| := by
      have := Real.quadratic_le_exp_of_nonneg (abs_nonneg ((√C)⁻¹ * y))
      rw [sq_abs] at this
      linarith [abs_nonneg ((√C)⁻¹ * y)]
    have h5 : Real.exp |(√C)⁻¹ * y| ≤ Real.exp ((√C)⁻¹ * y) + Real.exp (-(√C)⁻¹ * y) := by
      rw [neg_mul]
      rcases abs_cases ((√C)⁻¹ * y) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [Real.exp_pos ((√C)⁻¹ * y),
        Real.exp_pos (-((√C)⁻¹ * y))]
    have h6 : y ^ 2 = 2 * C * (((√C)⁻¹ * y) ^ 2 / 2) := by
      rw [mul_pow]
      linear_combination (-(y ^ 2)) * hs
    rw [h6]
    exact mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
  have hTm : AEMeasurable (fun x => T x φ - M x φ) P :=
    ((measurable_distOn_apply φ).comp_aemeasurable hT).sub ((measurable_distOn_apply φ).comp_aemeasurable hM.1)
  have hE : ∀ c : ℝ, AEMeasurable (fun x => ENNReal.ofReal (Real.exp (c * (T x φ - M x φ)))) (P.restrict S) := fun c =>
    ((by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (c * y))).comp_aemeasurable hTm).restrict
  calc ∫⁻ x in S, ENNReal.ofReal ((T x φ - M x φ) ^ 2) ∂P
      ≤ ∫⁻ x in S, ENNReal.ofReal (2 * C) * (ENNReal.ofReal (Real.exp ((√C)⁻¹ * (T x φ - M x φ))) +
          ENNReal.ofReal (Real.exp (-(√C)⁻¹ * (T x φ - M x φ)))) ∂P := lintegral_mono fun x => by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (h3 _)
    _ ≤ ENNReal.ofReal (2 * C) * (ENNReal.ofReal 2 * P S + ENNReal.ofReal 2 * P S) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (hE _)]
        gcongr
    _ = ENNReal.ofReal (8 * C) * P S := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

end IGBlueprint.Lib.N30_4FinFld
