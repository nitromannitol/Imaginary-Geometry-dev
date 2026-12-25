import IGBlueprint.Lib.PrintedP5B9Defs
import IGBlueprint.Lib.PrintedP5Record
import IGBlueprint.Lib.PrintedP5HeightRead
import IGBlueprint.Lib.PrintedP5WholeSeen
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.PrintedP5A4Joint
import IGBlueprint.Lib.PrintedP5Means
import IGBlueprint.Lib.PrintedP5Stops
import IGBlueprint.Lib.N30_2FinComp
import IGBlueprint.Lib.N30_2FinCond
import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.N25_1FinSrv
import IGBlueprint.Lib.N25_5FinMoment
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N26_1GeometricRead
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# IG IV, Theorem 1.7: one mean splits the field off the two stopped lines

Line 2 whole and line 1 up to the stopping time `T` form a record of the field. The set they cover is local, so
the field has a mean `M` given the record together with the germ of the field at the set, and the field minus `M`
is a Green field there. On the event `q ≤ T` the heights on the record are known from this germ, so the record with
the heights is coarser than the germ. The law at the stopping time gives, for each test, a normal law given the record with the heights.
Comparing the two laws of the character of a test shows that the character of `M` is known from the record with
the heights. In the whole plane only resonant tests are used, and these fix `M` up to the period. Hence `M` also
splits the field given the record with the heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
  IGBlueprint.Lib.N46_2Fin IGBlueprint.PrintedP5.Stops

namespace PrintedP5B9SplitMean

/-! ### Conditional expectations and known events -/

section Abstract

variable {Ω : Type} {G G₁ G₂ L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}

/-- An event known under a law is known under every law which is absolutely continuous with respect to it. -/
private theorem known_of_ac {A : Set Ω} (hQ : Q ≪ P) (h : Known P G A) : Known Q G A := by
  obtain ⟨B, hB, hAB⟩ := h
  exact ⟨B, hB, hQ.ae_le hAB⟩

/-- If a record is known from `G` up to null sets, then so is every event read from it. -/
private theorem readSigma_le_com {X : Type} [MeasurableSpace X] {F : Ω → X} (hQ : Q ≪ P)
    (hF : Measurable[N25_1Fin.Com G Q] F) : readSigma P F ≤ N25_1Fin.Com G Q := by
  refine MeasurableSpace.generateFrom_le fun S hS => ?_
  obtain ⟨B, ⟨C, hC, rfl⟩, hSB⟩ := hS.2
  exact N25_1Fin.measurableSet_com.2
    (N25_1Fin.known_congr (hQ.ae_le hSB) (N25_1Fin.measurableSet_com.1 (hF hC)))

/-- A measurable function which is almost surely a measurable function of a record is read from the record. -/
private theorem measurable_readSigma_of {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F : Ω → X}
    {Z : Ω → Y} {k : X → Y} (hZ : Measurable Z) (hk : Measurable k) (h : ∀ᵐ x ∂P, Z x = k (F x)) :
    Measurable[readSigma P F] Z :=
  fun B hB => (N22_1Fin.mem_readSigma (P := P) (F := F)).2 ⟨hZ hB, k ⁻¹' B, hk hB, h.mono fun x hx => by
    show Z x ∈ B ↔ k (F x) ∈ B
    rw [hx]⟩

/-- An event which is almost surely given by the first part of a record is read from the record. -/
private theorem mem_readSigma_fst {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : Ω → X}
    {J : Ω → Y} {E : Set Ω} {C : Set X} (hE : MeasurableSet E) (hC : MeasurableSet C)
    (h : ∀ᵐ x ∂P, x ∈ E ↔ R x ∈ C) : MeasurableSet[readSigma P fun x => (R x, J x)] E :=
  (N22_1Fin.mem_readSigma (P := P) (F := fun x => (R x, J x))).2
    ⟨hE, C ×ˢ univ, hC.prod MeasurableSet.univ, h.mono fun x hx => by
      show x ∈ E ↔ (R x, J x) ∈ C ×ˢ univ
      simp only [hx, Set.mem_prod, Set.mem_univ, and_true]⟩

private theorem recorded_of_ae {X : Type} [MeasurableSpace X] {Y Z : Ω → X} (hG : G ≤ mΩ)
    (hZ : Measurable[G] Z) (h : Y =ᵐ[P] Z) : Recorded P G Y :=
  ⟨⟨Z, hZ.mono hG le_rfl, h⟩, fun B hB => ⟨Z ⁻¹' B, hZ hB, h.mono fun x hx => by
    show Y x ∈ B ↔ Z x ∈ B
    rw [hx]⟩⟩

private theorem recorded_ac {X : Type} [MeasurableSpace X] {Y : Ω → X} (hQ : Q ≪ P) (h : Recorded P G Y) :
    Recorded Q G Y :=
  ⟨h.1.mono_ac hQ, fun B hB => known_of_ac hQ (h.2 B hB)⟩

private theorem recorded_of_com {X : Type} [MeasurableSpace X] {Y : Ω → X} (hY : AEMeasurable Y P)
    (h : Measurable[N25_1Fin.Com G P] Y) : Recorded P G Y :=
  ⟨hY, fun _ hB => N25_1Fin.measurableSet_com.1 (h hB)⟩

/-- A complex function which is known from `G` up to null sets is almost everywhere `G`-measurable. -/
private theorem aesm_of_com_complex (hL : G ≤ mΩ) {f : Ω → ℂ} (hf : Measurable[N25_1Fin.Com G P] f) :
    AEStronglyMeasurable[G] f P := by
  have h1 := N25_1Fin.aesm_of_com (P := P) hL (Complex.measurable_re.comp hf)
  have h2 := N25_1Fin.aesm_of_com (P := P) hL (Complex.measurable_im.comp hf)
  have h3 := (Complex.continuous_ofReal.comp_aestronglyMeasurable h1).add
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable h2).mul_const Complex.I)
  exact h3.congr (ae_of_all _ fun x => Complex.re_add_im (f x))

/-- The tower property, for a σ-field contained in another one up to null sets. -/
private theorem condExp_coarser [IsFiniteMeasure Q] (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ)
    (h12 : G₁ ≤ N25_1Fin.Com G₂ Q) {X : Ω → ℂ} (hX : Integrable X Q) :
    condExp G₁ Q (condExp G₂ Q X) =ᵐ[Q] condExp G₁ Q X := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hG₁ hX (fun s _ _ => integrable_condExp.integrableOn)
    (fun s hs _ => ?_) stronglyMeasurable_condExp.aestronglyMeasurable
  obtain ⟨s', hs', hss'⟩ := N25_1Fin.measurableSet_com.1 (h12 s hs)
  have e : s =ᵐ[Q] s' := eventuallyEqSet_iff.2 hss'
  rw [setIntegral_condExp hG₁ integrable_condExp hs, setIntegral_congr_set e, setIntegral_congr_set e,
    setIntegral_condExp hG₂ hX hs']

private theorem cis_cont : Continuous cis := by
  unfold cis
  fun_prop

private theorem cis_norm (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

private theorem cis_integrable [IsFiniteMeasure Q] {Y : Ω → ℝ} (hY : AEMeasurable Y Q) :
    Integrable (fun x => cis (Y x)) Q :=
  Integrable.of_bound (C := 1) (cis_cont.measurable.comp_aemeasurable hY).aestronglyMeasurable
    (ae_of_all _ fun _ => (cis_norm _).le)

private theorem cis_at_zero : cis 0 = 1 := by
  unfold cis
  simp

private theorem cis_add_int (a : ℝ) (m : ℤ) : cis (a + m * (2 * π)) = cis a := by
  unfold cis
  rw [show ((a + m * (2 * π) : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I + (m : ℂ) * (2 * π * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem cis_shift_res (a : ℝ) (k : ℤ) {r m : ℝ} {n : ℤ} (hn : r * m = 2 * π * n) :
    cis (a + k * r * m) = cis a := by
  have e : (k : ℝ) * r * m = ((k * n : ℤ) : ℝ) * (2 * π) := by
    rw [mul_assoc, hn]
    push_cast
    ring
  rw [e, cis_add_int]

private theorem charGaussian_eq (m v : ℝ) : charGaussian m v = ((Real.exp (-v / 2) : ℝ) : ℂ) * cis m := by
  unfold charGaussian cis
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A variable of modulus one whose conditional expectation has modulus one is almost surely equal to it. -/
private theorem eq_condExp_of_unit [IsFiniteMeasure Q] (hG : G ≤ mΩ) {Y : Ω → ℂ}
    (hYm : AEStronglyMeasurable Y Q) (hY : ∀ x, ‖Y x‖ = 1) (hZ : ∀ᵐ x ∂Q, ‖condExp G Q Y x‖ = 1) :
    Y =ᵐ[Q] condExp G Q Y := by
  set Z := condExp G Q Y with hZdef
  have hYi : Integrable Y Q := Integrable.of_bound (C := 1) hYm (ae_of_all _ fun x => (hY x).le)
  have hZs : AEStronglyMeasurable[G] (fun x => conj (Z x)) Q :=
    Complex.continuous_conj.comp_aestronglyMeasurable stronglyMeasurable_condExp.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂Q, ‖conj (Z x) * Y x‖ = 1 := by
    filter_upwards [hZ] with x hx
    rw [norm_mul, Complex.norm_conj, hx, hY x, one_mul]
  have hW : Integrable (fun x => conj (Z x) * Y x) Q :=
    Integrable.of_bound (C := 1) ((hZs.mono hG).mul hYm) (hbound.mono fun x hx => hx.le)
  have h1 : condExp G Q (fun x => conj (Z x) * Y x) =ᵐ[Q] fun _ => (1 : ℂ) := by
    have hp := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hZs hW hYi
    simp only [ContinuousLinearMap.mul_apply'] at hp
    filter_upwards [hp, hZ] with x hx hx'
    rw [hx, Complex.conj_mul', hx']
    simp
  have h2 : ∫ x, conj (Z x) * Y x ∂Q = ∫ _x, (1 : ℂ) ∂Q :=
    (integral_condExp hG).symm.trans (integral_congr_ae h1)
  have h3 : ∫ x, (conj (Z x) * Y x).re ∂Q = ∫ _x, (1 : ℂ).re ∂Q := by
    have e1 := Complex.reCLM.integral_comp_comm hW
    have e2 := Complex.reCLM.integral_comp_comm (integrable_const (1 : ℂ) (μ := Q))
    simp only [Complex.reCLM_apply] at e1 e2
    rw [e1, h2, ← e2]
  simp only [Complex.one_re] at h3
  have hre : Integrable (fun x => (conj (Z x) * Y x).re) Q :=
    Integrable.of_bound (C := 1) (Complex.continuous_re.comp_aestronglyMeasurable hW.1)
      (hbound.mono fun x hx => by
        rw [Real.norm_eq_abs, ← hx]
        exact Complex.abs_re_le_norm _)
  have h6 : (fun x => 1 - (conj (Z x) * Y x).re) =ᵐ[Q] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ((integrable_const 1).sub hre)).1 ?_
    · filter_upwards [hbound] with x hx
      have := Complex.re_le_norm (conj (Z x) * Y x)
      show (0 : ℝ) ≤ 1 - (conj (Z x) * Y x).re
      linarith
    · show ∫ x, ((1 : ℝ) - (conj (Z x) * Y x).re) ∂Q = 0
      rw [integral_sub (integrable_const 1) hre, h3, sub_self]
  filter_upwards [h6, hZ] with x hx hx'
  simp only [Pi.zero_apply, sub_eq_zero] at hx
  have e1 : Complex.normSq (Y x - Z x) = 0 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hY x, hx', mul_comm (Y x), ← hx]
    norm_num
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 e1)

/-- If a character, multiplied by a known positive factor, has conditional expectation given a finer σ-field
equal to the conditional expectation of `X` given it, and given a coarser σ-field the conditional expectation of `X`
is a known positive factor times a character, then the first character is known from the coarser σ-field. -/
private theorem cis_known [IsFiniteMeasure Q] (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ) (h12 : G₁ ≤ N25_1Fin.Com G₂ Q)
    {X Y : Ω → ℂ} {V c : Ω → ℝ} (hX : Integrable X Q) (hYm : AEStronglyMeasurable Y Q)
    (hY : ∀ x, ‖Y x‖ = 1) (hV : AEStronglyMeasurable[G₁] V Q)
    (h2 : condExp G₂ Q X =ᵐ[Q] fun x => ((Real.exp (-V x / 2) : ℝ) : ℂ) * Y x)
    (h1 : condExp G₁ Q X =ᵐ[Q] fun x => ((Real.exp (-V x / 2) : ℝ) : ℂ) * cis (c x)) :
    Measurable[N25_1Fin.Com G₁ Q] Y := by
  have he : AEStronglyMeasurable[G₁] (fun x => ((Real.exp (-V x / 2) : ℝ) : ℂ)) Q :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_neg.div_const 2))).comp_aestronglyMeasurable
      hV
  have hYi : Integrable Y Q := Integrable.of_bound (C := 1) hYm (ae_of_all _ fun x => (hY x).le)
  have hEY : Integrable (fun x => ((Real.exp (-V x / 2) : ℝ) : ℂ) * Y x) Q := integrable_condExp.congr h2
  have hp := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) he hEY hYi
  simp only [ContinuousLinearMap.mul_apply'] at hp
  have h3 := (condExp_congr_ae (m := G₁) h2).symm.trans ((condExp_coarser hG₁ hG₂ h12 hX).trans h1)
  have h4 : ∀ᵐ x ∂Q, ‖condExp G₁ Q Y x‖ = 1 := by
    filter_upwards [hp, h3] with x a b
    have hne : ((Real.exp (-V x / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have e := a.symm.trans b
    rw [mul_right_inj' hne] at e
    rw [e]
    exact cis_norm _
  exact N25_1Fin.measurable_com_congr (eq_condExp_of_unit hG₁ hYm hY h4)
    (stronglyMeasurable_condExp.measurable.mono N25_1Fin.le_com le_rfl)

/-- The conditional character of a test, when the mean of a split is known. -/
private theorem split_pull {b : Background} [IsFiniteMeasure Q] {h M : Ω → Fld b.U} {A : Ω → Window}
    (hh : AEMeasurable h Q) (hs : SplitMean b Q G h A M) (φ : Test b.U)
    (hY : AEStronglyMeasurable[G] (fun x => cis (M x φ)) Q) :
    condExp G Q (fun x => cis (h x φ)) =ᵐ[Q]
      fun x => ((Real.exp (-greenCov (points (A x)) φ φ / 2) : ℝ) : ℂ) * cis (M x φ) := by
  obtain ⟨-, hM, -, -, -, -, h7⟩ := hs
  have hR : Integrable (fun x => cis ((h x - M x) φ)) Q :=
    cis_integrable (((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh).sub
      ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hM))
  have e : ∀ x, cis (h x φ) = cis (M x φ) * cis ((h x - M x) φ) := fun x => by
    have e0 : (h x - M x) φ = h x φ - M x φ := rfl
    unfold cis
    rw [e0, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e' : (fun x => cis (h x φ)) =ᵐ[Q] fun x => cis (M x φ) * cis ((h x - M x) φ) := ae_of_all _ e
  have hI : Integrable (fun x => cis (M x φ) * cis ((h x - M x) φ)) Q :=
    (cis_integrable ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh)).congr e'
  have hp := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hY hI hR
  simp only [ContinuousLinearMap.mul_apply'] at hp
  filter_upwards [condExp_congr_ae (m := G) e', hp, h7 φ] with x a1 a2 a3
  rw [a1, a2, a3]
  show cis (M x φ) * charGaussian 0 (greenCov (points (A x)) φ φ) = _
  rw [charGaussian_eq, cis_at_zero, mul_one, mul_comm]

/-- A split given a finer σ-field is a split given a coarser one, if the window, the pinned mean and the
variances are known from the coarser one. -/
private theorem split_core {b : Background} [IsFiniteMeasure Q] (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ)
    (h12 : G₁ ≤ N25_1Fin.Com G₂ Q) {h M : Ω → Fld b.U} {A : Ω → Window} (hh : AEMeasurable h Q)
    (hs : SplitMean b Q G₂ h A M) (hA : Recorded Q G₁ A) (hpin : Recorded Q G₁ (b.gauge.pin ∘ M))
    (hvar : ∀ φ : Test b.U, AEStronglyMeasurable[G₁] (fun x => greenCov (points (A x)) φ φ) Q) :
    SplitMean b Q G₁ h A M := by
  obtain ⟨-, hM, -, h4, h5, -, h7⟩ := hs
  refine ⟨hA, hM, hpin, h4, h5, fun B hB => ⟨(fun _ : Ω => (0 : Fld b.U)) ⁻¹' B,
    (measurable_const : Measurable[G₁] fun _ : Ω => (0 : Fld b.U)) hB, ae_of_all _ fun _ => Iff.rfl⟩,
    fun φ => ?_⟩
  have hi : Integrable (fun x => cis ((h x - M x) φ)) Q :=
    cis_integrable (((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh).sub
      ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hM))
  have hcont : Continuous fun v : ℝ => charGaussian 0 v := by
    unfold charGaussian
    exact Complex.continuous_exp.comp (continuous_const.sub (Complex.continuous_ofReal.div_const 2))
  exact (condExp_coarser hG₁ hG₂ h12 hi).symm.trans ((condExp_congr_ae (h7 φ)).trans
    (condExp_of_aestronglyMeasurable' hG₁ (hcont.comp_aestronglyMeasurable (hvar φ))
      (integrable_condExp.congr (h7 φ))))

/-- On the event `E` of `G`, conditioning on `E` does not change the conditional expectation. -/
private theorem condExp_cond_eq [IsFiniteMeasure P] (hG : G ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[G] E)
    (hE0 : P E ≠ 0) {X g : Ω → ℂ} (hX : Integrable X P) (h : ∀ᵐ x ∂P, x ∈ E → condExp G P X x = g x) :
    condExp G (ProbabilityTheory.cond P E) X =ᵐ[ProbabilityTheory.cond P E] g := by
  have hc : (P E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc' : (P E)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hE0
  show condExp G ((P E)⁻¹ • P.restrict E) X =ᵐ[(P E)⁻¹ • P.restrict E] g
  have e1 := N30_2Fin.condExp_smul_measure' (P := P.restrict E) hG hc hc' hX.restrict
  have e2 := condExp_restrict_ae_eq_restrict hG hE hX
  have e3 : ∀ᵐ x ∂P.restrict E, condExp G P X x = g x := (ae_restrict_iff' (hG _ hE)).2 h
  refine (Measure.ae_ennreal_smul_measure_iff hc).2 ?_
  filter_upwards [e1, e2, e3] with x a1 a2 a3
  rw [a1, a2, a3]

/-- A real variable is known if the characters of all its small multiples are. -/
private theorem com_of_cis {y : Ω → ℝ}
    (h : ∀ n : ℕ, Measurable[N25_1Fin.Com L P] fun x => cis (((n : ℝ) + 1)⁻¹ * y x)) :
    Measurable[N25_1Fin.Com L P] y := by
  refine N25_1Fin.com_lim (Y := fun n x => ((n : ℝ) + 1) * (cis (((n : ℝ) + 1)⁻¹ * y x)).im)
    (fun n => (Complex.measurable_im.comp (h n)).const_mul _) (ae_of_all _ fun x => ?_)
  simp only [cis, Complex.exp_ofReal_mul_I_im]
  exact N25_5Fin.tendsto_sin_quot (y x)

/-- With the period `r`, the pinned field is known if the characters of all resonant tests are. -/
private theorem pin_known_turns {U : Window} (hU : (points U).Nonempty) {r : ℝ}
    (h0 : 0 < r) {M : Ω → Fld U}
    (h : ∀ φ : Test U, resonant r φ → Measurable[N25_1Fin.Com L P] fun x => cis (M x φ)) :
    Measurable[N25_1Fin.Com L P] fun x => (Gauge.turns r).pin (M x) := by
  have hζ : resonant r ((2 * π / r) • unitTest U) := ⟨1, by
    rw [N25_1Fin.mass_smul', N25_2Pin.mass_unitTest hU]
    field_simp
    push_cast
    ring⟩
  have h1 : Measurable[N25_1Fin.Com L P] fun x => Int.fract (M x (unitTest U) / r) := by
    have e : (fun x => Int.fract (M x (unitTest U) / r)) =
        fun x => N25_1Fin.phase (cis (M x ((2 * π / r) • unitTest U))) := funext fun x => by
      rw [map_smul, smul_eq_mul, ← N25_1Fin.phase_cis]
      congr 2
      ring
    rw [e]
    exact N25_1Fin.measurable_phase.comp (h _ hζ)
  refine N25_1Fin.com_fld fun φ => ?_
  have h2 : Measurable[N25_1Fin.Com L P] fun x => M x (N25_1Fin.mz φ) := by
    refine com_of_cis fun n => ?_
    have hres : resonant r (((n : ℝ) + 1)⁻¹ • N25_1Fin.mz φ) :=
      ⟨0, by rw [N25_1Fin.mass_smul', N25_1Fin.mass_mz hU]; simp⟩
    simpa only [map_smul, smul_eq_mul] using h _ hres
  have e : (fun x => (Gauge.turns r).pin (M x) φ) =
      fun x => M x (N25_1Fin.mz φ) + Int.fract (M x (unitTest U) / r) * (r * mass φ) := funext fun x => by
    rw [N25_2Pin.pin_turns hU h0]
    unfold N25_2Pin.canon N25_1Fin.mz
    rw [N25_2Pin.shift_apply, map_sub, map_smul, smul_eq_mul]
    have h3 : Int.fract (M x (unitTest U) / r) = M x (unitTest U) / r - ⌊M x (unitTest U) / r⌋ := rfl
    rw [h3, sub_mul]
    have h4 : M x (unitTest U) / r * (r * mass φ) = M x (unitTest U) * mass φ := by field_simp
    rw [h4]
    push_cast
    ring
  rw [e]
  exact h2.add (h1.mul_const _)

/-- The pinned field is known if the characters of all tests which have one are known. -/
private theorem pin_known {b : Background} {p : Seed} (hb : offCoreFits b p)
    (hk : flowing p.q) (hU : (points b.U).Nonempty) {M : Ω → Fld b.U}
    (h : ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
      Measurable[N25_1Fin.Com L P] fun x => cis (M x φ)) :
    Measurable[N25_1Fin.Com L P] (b.gauge.pin ∘ M) := by
  by_cases hT : b.U = ⊤
  · obtain rfl : b = Background.plane (period p.q) := hb.resolve_left fun h' => h'.2 hT
    exact pin_known_turns hU (Lib.N26_1.period_pos hk) fun φ hφ => h φ fun _ => hφ
  · have hg : b.gauge = .absolute := by
      rcases valid_of_core hb hk with ⟨-, -, -, hg⟩ | ⟨hU', -⟩
      · exact hg
      · exact absurd hU' hT
    have e : b.gauge.pin ∘ M = M := funext fun x => by
      show b.gauge.pin (M x) = M x
      rw [hg]
      rfl
    rw [e]
    exact N25_1Fin.com_fld fun φ => com_of_cis fun n => by
      simpa only [map_smul, smul_eq_mul] using h (((n : ℝ) + 1)⁻¹ • φ) fun h' => absurd h' hT

end Abstract

/-- The character of a test which has one does not change when the field is pinned. -/
private theorem cis_pin {b : Background} {p : Seed} (hb : offCoreFits b p) (hk : flowing p.q)
    (hU : (points b.U).Nonempty) (g : Fld b.U) (φ : Test b.U) (hφ : b.U = ⊤ → resonant (period p.q) φ) :
    cis (g φ) = cis (b.gauge.pin g φ) := by
  by_cases hT : b.U = ⊤
  · obtain rfl : b = Background.plane (period p.q) := hb.resolve_left fun h' => h'.2 hT
    obtain ⟨n, hn⟩ := hφ hT
    show cis (g φ) = cis ((Gauge.turns (period p.q)).pin g φ)
    rw [N25_2Pin.pin_turns hU (Lib.N26_1.period_pos hk)]
    unfold N25_2Pin.canon
    rw [N25_2Pin.shift_apply]
    exact (cis_shift_res _ _ hn).symm
  · have hg : b.gauge = .absolute := by
      rcases valid_of_core hb hk with ⟨-, -, -, hg⟩ | ⟨hU', -⟩
      · exact hg
      · exact absurd hU' hT
    show cis (g φ) = cis (Gauge.pin b.gauge g φ)
    rw [hg]
    rfl

/-! ### The two stopped lines -/

/-- The hypotheses of the splitting of the field. -/
structure Setup (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ) (F₁ F₂ : Fld b.U → OffRay)
    (W₁ W₂ : ArcRule) (N₁ N₂ : ℝ → Fld b.U → ℤ) (T₁ T₂ : ℕ → Fld b.U → ℝ) (T : Fld b.U → ℝ) (q : ℝ) :
    Prop where
  hb : offCoreFits b p
  hp : p.good
  hk : p.q < 4
  h0 : 0 ∈ points b.U
  hu₁ : Complex.exp u₁ ∈ points b.U
  hu₂ : Complex.exp u₂ ∈ points b.U
  hF₁ : OffGraph b p u₁ v₁ F₁
  hF₂ : OffGraph b p u₂ v₂ F₂
  hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂
  hT₁ : ∀ n, LineStop b F₁ (T₁ n)
  hT₂ : ∀ n, LineStop b F₂ (T₂ n)
  hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f
  hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f
  he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f
  he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f
  hTm : Measurable T
  hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T
  hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f
  hq : 0 < q
  h8 : NorStopped b p F₁ F₂ T N₁ N₂ q
  hE : b.law {f | q ≤ T f} ≠ 0

/-- The two lines inside the domain. -/
private def jointSet (b : Background) (y : (ℚ → Option Curve) × Curve) : Set ℂ := points b.U ∩ offBoth y

/-- The window left by the two lines. -/
private abbrev lineWin (b : Background) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ) : Fld b.U → Window :=
  fun f => win (points b.U \ offBoth (stoppedLines b F₁ F₂ T f))

/-- The record with the heights. -/
private abbrev recSigma (b : Background) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ) (N₁ N₂ : ℝ → Fld b.U → ℤ)
    (q : ℝ) : MeasurableSpace (Fld b.U) :=
  readSigma b.law (stoppedRecord b F₁ F₂ T (stoppedHeights b F₁ F₂ N₁ N₂ q))

/-- The record with the germ of the field at the two lines. -/
private abbrev germSigma (b : Background) (F₁ F₂ : Fld b.U → OffRay) (T : Fld b.U → ℝ) :
    MeasurableSpace (Fld b.U) :=
  ⨅ m : ℕ, readSigma b.law fun h => (stoppedLines b F₁ F₂ T h,
    (⟨N25_1.gridWin b.U (b.wall (lineWin b F₁ F₂ T h)) m,
      b.gauge.localize (N25_1.gridWin b.U (b.wall (lineWin b F₁ F₂ T h)) m) h⟩ : Patch))

variable {b : Background} {p : Seed} {u₁ u₂ : ℂ} {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} {W₁ W₂ : ArcRule}
  {N₁ N₂ : ℝ → Fld b.U → ℤ} {T₁ T₂ : ℕ → Fld b.U → ℝ} {T : Fld b.U → ℝ} {q : ℝ}

/-! ### The set of the two lines -/

/-- A curve moves if and only if it leaves its starting point at some rational time. -/
private theorem nontrivial_iff (c : Curve) : c.Nontrivial ↔ ∃ q : ℚ, c.run q ≠ c.run 0 := by
  constructor
  · intro h
    have h' : c.trace.Nontrivial := h
    obtain ⟨s, hs⟩ : ∃ s : ℝ, c.run s ≠ c.run 0 := by
      by_contra hne
      refine Set.not_nontrivial_singleton (x := c.run 0) (h'.mono fun y hy => ?_)
      have hy' : y ∈ c.run '' unitInterval := hy
      obtain ⟨t, -, rfl⟩ := hy'
      by_contra hn
      exact hne ⟨t, hn⟩
    have hU : IsOpen (c.run ⁻¹' {c.run 0}ᶜ) :=
      isOpen_compl_singleton.preimage (N17_2Window.continuous_run c)
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨s, hs⟩
    exact ⟨q, hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, N9_8.run_mem_trace c q, _, N9_8.run_mem_trace c 0, hq⟩

/-- The curves which move form a measurable set. -/
private theorem measurableSet_nontrivial : MeasurableSet {c : Curve | c.Nontrivial} := by
  have : BorelSpace Sph := ⟨rfl⟩
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have e : {c : Curve | c.Nontrivial} = ⋃ q : ℚ, {c : Curve | c.run q = c.run 0}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff]
    exact nontrivial_iff c
  rw [e]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_eq_fun (N1_1.measurable_run (q : ℝ)) (N1_1.measurable_run 0)).compl

/-- The set of the two lines is closed if the first line is continuous. -/
private theorem closed_both {a : OffRay} (ha : Continuous a.u) (R : ℚ → Option Curve) (s : ℝ) :
    IsClosed (offBoth (R, offStopped a s)) := by
  show IsClosed (offWhole R ∪ offHit (offStopped a s))
  refine isClosed_closure.union ?_
  unfold offHit
  split_ifs
  · exact isClosed_offSet ha _
  · exact isClosed_empty

/-- The points of all recorded pieces of the second line, together with the stopped first line if it has moved. -/
private def pairSet (D : (ℚ → Option Curve) × Curve) : Set ℂ :=
  (⋃ q : ℚ, ⋃ c ∈ D.1 q, offSet c) ∪ offHit D.2

/-- Whether the set of both lines misses a closed set is read measurably from the record. -/
private theorem measurableSet_disjoint_pairSet {C : Set ℂ} (hC : IsClosed C) :
    MeasurableSet {D : (ℚ → Option Curve) × Curve | Disjoint (pairSet D) C} := by
  have h1 : MeasurableSet {o : Option Curve | ∀ c ∈ o, Disjoint (offSet c) C} := by
    have e : {o : Option Curve | ∀ c ∈ o, Disjoint (offSet c) C} =
        (some '' {c : Curve | Disjoint (offSet c) C}ᶜ)ᶜ := by
      ext o
      cases o <;> simp
    have h0 : MeasurableSet (some '' {c : Curve | Disjoint (offSet c) C}ᶜ : Set (Option Curve)) :=
      MeasurableSpace.measurableSet_generateFrom
        (mem_insert_of_mem _ ⟨_, (measurableSet_disjoint_offSet hC).compl, rfl⟩)
    rw [e]
    exact h0.compl
  have h2 : MeasurableSet {c : Curve | Disjoint (offHit c) C} := by
    have e : {c : Curve | Disjoint (offHit c) C} =
        {c : Curve | c.Nontrivial}ᶜ ∪ {c : Curve | Disjoint (offSet c) C} := by
      ext c
      by_cases hc : c.Nontrivial <;> simp [offHit, hc]
    rw [e]
    exact measurableSet_nontrivial.compl.union (measurableSet_disjoint_offSet hC)
  have e : {D : (ℚ → Option Curve) × Curve | Disjoint (pairSet D) C} =
      (⋂ q : ℚ, (fun D : (ℚ → Option Curve) × Curve => D.1 q) ⁻¹'
        {o : Option Curve | ∀ c ∈ o, Disjoint (offSet c) C}) ∩
      Prod.snd ⁻¹' {c : Curve | Disjoint (offHit c) C} := by
    ext D
    simp only [pairSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, disjoint_union_left,
      disjoint_iUnion_left]
  rw [e]
  exact (MeasurableSet.iInter fun q => h1.preimage ((measurable_pi_apply q).comp measurable_fst)).inter
    (h2.preimage measurable_snd)

/-- The closure of the set of both lines is the second line together with the stopped first line. -/
private theorem closure_pairSet {a : OffRay} (ha : Continuous a.u) (R : ℚ → Option Curve) (s : ℝ) :
    closure (pairSet (R, offStopped a s)) = offBoth (R, offStopped a s) := by
  have h2 : closure (offHit (offStopped a s)) = offHit (offStopped a s) := by
    unfold offHit
    split_ifs
    · exact (isClosed_offSet ha s).closure_eq
    · exact closure_empty
  show closure ((⋃ q : ℚ, ⋃ c ∈ R q, offSet c) ∪ offHit (offStopped a s)) =
    offWhole R ∪ offHit (offStopped a s)
  rw [closure_union, h2, offWhole]

/-! ### The record of the two lines -/

/-- At size zero a maximal line is its starting point, whatever the field. -/
private theorem at_zero {a a' : OffRay} {U : Window} {u : ℂ} (ha : a.maximal U u) (ha' : a'.maximal U u) :
    offStopped a 0 = offStopped a' 0 ∧ offPast a 0 = offPast a' 0 := by
  have ht : ∀ {c : OffRay}, Continuous c.u → offTime c 0 = 0 := fun {c} hc => by
    have h := offTime_least hc ⟨0, le_rfl, size_start hc⟩
    exact le_antisymm (h.2 ⟨le_rfl, size_start hc⟩) h.1.1
  have hst : offStopped a 0 = offStopped a' 0 := by
    unfold offStopped
    rw [ht ha.1, ht ha'.1]
    unfold OffRay.liftedPart
    simp only [zero_mul, ha.2.1 0 le_rfl, ha'.2.1 0 le_rfl]
  refine ⟨hst, funext fun r => ?_⟩
  unfold offPast
  split_ifs with hr
  · by_cases h0 : (r : ℝ) = 0
    · have hh : ∀ {c : OffRay}, Continuous c.u → Hit c r := fun hc => ⟨0, le_rfl, (size_start hc).trans h0.symm⟩
      rw [sample_some (hh ha.1), sample_some (hh ha'.1), h0, hst]
    · have hn : ∀ c : OffRay, ¬ Hit c r := fun c h => h0 (le_antisymm hr (hit_nonneg h))
      rw [sample_none (hn _), sample_none (hn _)]
  · rfl

/-- The two stopped lines form a record which is seen in a window. -/
private theorem seen_joint (S : Setup b p u₁ u₂ v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂ T₁ T₂ T q) :
    ∃ G : Set (Fld b.U), SeenRecord b (stoppedLines b F₁ F₂ T) (jointSet b) G := by
  have hq : flowing p.q := ⟨S.hp.1, S.hk⟩
  have hbg : Bgd b p := S.hb.imp And.left id
  have := hbg.isProb S.hp hq
  obtain ⟨G₂, R₂⟩ := seenRecord_whole S.hb S.hp S.hk S.hu₂ S.hF₂ S.hT₂ S.he₂
  obtain ⟨hG, ⟨Φ, hΦ⟩, -⟩ := graph28_3 frozen27_5 N28_2Proof.n28_2 hq
  have hv : v₁ / (sd p.q).σ * (sd p.q).σ = v₁ := div_mul_cancel₀ _ (N28_2Fin.σ_ne (good hq) hq.2)
  have hr : ∀ s : ℚ, ∃ C : Set ((ℚ → Option Curve) × (ℚ → Option Curve)),
      ∀ᵐ f ∂b.law, T f ≤ s ↔ ((F₂ f).sample, offPast (F₁ f) s) ∈ C := by
    intro s
    obtain ⟨B, ⟨C, -, rfl⟩, h⟩ := S.hT.2 (s : ℝ)
    exact ⟨C, h⟩
  choose C hC using hr
  set G : Set (Fld b.U) := {f | f ∈ G₂ ∧ (F₁ f).maximal b.U u₁ ∧ Hit (F₁ f) (T f) ∧
    (∀ s : ℚ, T f ≤ s ↔ ((F₂ f).sample, offPast (F₁ f) s) ∈ C s) ∧
    (0 < T f → Nice hq hG Φ (v₁ / (sd p.q).σ) v₁ u₁ (fun s => {m | ((F₂ f).sample, m) ∈ C s}) f (F₁ f) (T f))}
    with hGdef
  have hgood : ∀ᵐ f ∂b.law, f ∈ G := by
    filter_upwards [R₂.ae, S.hF₁.2, hbg.lift S.hp hq (ae_gst hq hG hΦ (v₁ / (sd p.q).σ) (Complex.exp u₁)),
      ae_all_iff.2 hC, S.hTr] with f h0 h1 h2 h3 h4
    exact ⟨h0, h1.1.1, h4, h3, fun hpos =>
      ⟨h1.1, fun L hL => (h2 L hL).imp fun g hg => ⟨hg.1.1, hg.2⟩, h3, hpos, h4⟩⟩
  -- A time which vanishes is seen from the second line.
  have hT0 : ∀ f ∈ G, ∀ f' ∈ G, (F₂ f').sample = (F₂ f).sample → T f = 0 → T f' = 0 := by
    intro f hf f' hf' e h0
    refine le_antisymm ?_ (hit_nonneg hf'.2.2.1)
    have h1 := (hf.2.2.2.1 0).1 (by rw [h0, Rat.cast_zero])
    have h2 : T f' ≤ ((0 : ℚ) : ℝ) := (hf'.2.2.2.1 0).2 (by
      rw [e, Rat.cast_zero, (at_zero hf'.2.1 hf.2.1).2]
      rwa [Rat.cast_zero] at h1)
    rwa [Rat.cast_zero] at h2
  have hstop : AEMeasurable (fun f => offStopped (F₁ f) (T f)) b.law :=
    aemeasurable_stopped S.hF₁.1 S.hTm.aemeasurable (by
      filter_upwards [line_good S.hF₁, S.hTr] with f h1 h2
      exact ⟨h1.1, h2⟩)
  refine ⟨G, ?_⟩
  refine
    { meas := R₂.meas.prodMk hstop
      window := ?_
      away := fun W => ?_
      ae := hgood
      wall := fun f hf => ?_
      nonempty := fun f hf => (R₂.nonempty f hf.1).mono (inter_subset_inter_right _ subset_union_left)
      allowed := fun f hf => ⟨fun z hz => (interior_subset hz).1, fun hU =>
        N26_1Fin.adm_mono ((R₂.allowed f hf.1).2 hU)
          (interior_mono (sdiff_subset_sdiff_right (inter_subset_inter_right _ subset_union_left)))⟩
      read := fun W hW f hf f' hf' e hd => ?_ }
  · have e : (fun y => win (points b.U \ jointSet b y)) = fun y : (ℚ → Option Curve) × Curve =>
        win (points b.U \ (points b.U ∩ offWhole y.1)) ⊓ win (points b.U \ (points b.U ∩ offHit y.2)) :=
      funext fun y => by
        rw [← win_union, ← inter_union_distrib_left]
        rfl
    rw [e]
    refine N30_2Fin.measurable_inf_window.comp ((R₂.window.comp measurable_fst).prodMk ?_)
    have e' : (fun y : (ℚ → Option Curve) × Curve => win (points b.U \ (points b.U ∩ offHit y.2))) =
        fun y => if y.2.Nontrivial then win (points b.U \ offSet y.2) else win (points b.U) :=
      funext fun y => by
        rw [sdiff_self_inter]
        unfold offHit
        split_ifs
        · rfl
        · rw [sdiff_empty]
    show Measurable fun y : (ℚ → Option Curve) × Curve => win (points b.U \ (points b.U ∩ offHit y.2))
    rw [e']
    exact Measurable.ite (measurableSet_nontrivial.preimage measurable_snd)
      ((measurable_awayWin b.U).comp measurable_snd) measurable_const
  · have e : {y | Disjoint (jointSet b y) (points b.U \ points W)} =
        Prod.fst ⁻¹' {R | Disjoint (points b.U ∩ offWhole R) (points b.U \ points W)} ∩
          Prod.snd ⁻¹' ({c : Curve | c.Nontrivial}ᶜ ∪ {c | Disjoint (offSet c) (points b.U \ points W)}) := by
      ext y
      have h : Disjoint (points b.U ∩ offHit y.2) (points b.U \ points W) ↔
          ¬ y.2.Nontrivial ∨ Disjoint (offSet y.2) (points b.U \ points W) := by
        unfold offHit
        split_ifs with hc
        · simp only [hc, not_true, false_or]
          exact ⟨fun h => Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 h ⟨hz'.1, hz⟩ hz',
            fun h => h.mono_left inter_subset_right⟩
        · simp [hc]
      simp only [jointSet, offBoth, inter_union_distrib_left, disjoint_union_left, mem_ofPred_eq, mem_inter_iff,
        mem_preimage, mem_union, mem_compl_iff, h]
    rw [e]
    exact ((R₂.away W).preimage measurable_fst).inter ((measurableSet_nontrivial.compl.union
      (measurableSet_away b.U.isOpen W.isOpen)).preimage measurable_snd)
  · have hc : IsClosed (offBoth (stoppedLines b F₁ F₂ T f)) := closed_both hf.2.1.1 _ _
    have e1 : points (win (points b.U \ jointSet b (stoppedLines b F₁ F₂ T f))) =
        points b.U \ offBoth (stoppedLines b F₁ F₂ T f) := by
      unfold jointSet
      rw [sdiff_self_inter]
      exact (b.U.isOpen.sdiff hc).interior_eq
    show points b.U \ points (win (points b.U \ jointSet b (stoppedLines b F₁ F₂ T f))) =
      jointSet b (stoppedLines b F₁ F₂ T f)
    rw [e1, Set.sdiff_sdiff_right_self]
    rfl
  · have h2 : (F₂ f').sample = (F₂ f).sample :=
      R₂.read W hW f hf.1 f' hf'.1 e (hd.mono_left (inter_subset_inter_right _ subset_union_left))
    have h1 : offStopped (F₁ f') (T f') = offStopped (F₁ f) (T f) := by
      by_cases h0 : T f = 0
      · rw [h0, hT0 f hf f' hf' h2 h0]
        exact (at_zero hf'.2.1 hf.2.1).1
      · have hpos : 0 < T f := lt_of_le_of_ne (hit_nonneg hf.2.2.1) (Ne.symm h0)
        have hpos' : 0 < T f' := lt_of_le_of_ne (hit_nonneg hf'.2.2.1) fun h' =>
          h0 (hT0 f' hf' f hf h2.symm h'.symm)
        have hN := hf.2.2.2.2 hpos
        have hN' := hf'.2.2.2.2 hpos'
        rw [h2] at hN'
        refine Nice.stopped_eq hv hW hN hN' (alike_of_localize S.hb hq e) ?_
        have hnt : (offStopped (F₁ f) (T f)).Nontrivial := by
          obtain ⟨w, ⟨a, ha, rfl⟩, z, ⟨a', ha', rfl⟩, hne⟩ := hN.two
          exact ⟨_, ha, _, ha', fun h => hne (by rw [OnePoint.coe_injective h])⟩
        refine hd.mono_left ?_
        intro x hx
        refine ⟨hN.sub hx, Or.inr ?_⟩
        show x ∈ offHit (offStopped (F₁ f) (T f))
        unfold offHit
        rw [ite_eq_left hnt]
        exact hx
    exact Prod.ext h2 h1

/-- The set of the two stopped lines is almost surely closed. -/
private theorem closed_ae (S : Setup b p u₁ u₂ v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂ T₁ T₂ T q) :
    ∀ᵐ f ∂b.law, IsClosed (offBoth (stoppedLines b F₁ F₂ T f)) :=
  (line_good S.hF₁).mono fun _ h => closed_both h.1.1 _ _

/-- The event `q ≤ T` is read from the two stopped lines. -/
private theorem event_lines (S : Setup b p u₁ u₂ v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂ T₁ T₂ T q) :
    ∃ C : Set ((ℚ → Option Curve) × Curve), MeasurableSet C ∧
      ∀ᵐ f ∂b.law, (f ∈ {f | q ≤ T f} ↔ stoppedLines b F₁ F₂ T f ∈ C) := by
  refine ⟨{y | q ≤ curveSize y.2}, measurableSet_le measurable_const (measurable_curveSize.comp measurable_snd), ?_⟩
  filter_upwards [line_good S.hF₁, S.hTr] with f h1 h2
  show q ≤ T f ↔ q ≤ curveSize (offStopped (F₁ f) (T f))
  rw [curveSize_stopped h1.1.1 h2]

/-! ### The heights from the germ -/

/-- A line stopped at a positive size moves. -/
private theorem nontrivial_stopped {a : OffRay} (ha : Arcy a) {s : ℝ} (hs : Hit a s) (h0 : 0 < s) :
    (offStopped a s).Nontrivial := by
  obtain ⟨t, ht, e⟩ := hs
  have ht0 : 0 < t := lt_of_le_of_ne ht fun h => h0.ne (by rw [← e, ← h, size_start ha.1])
  have hT : offTime a s = t := by rw [← e, offTime_size ha ht]
  obtain ⟨d, hd, -, hi⟩ := ha.2 t ht0
  have h1 : max 0 (t - d) < t := max_lt ht0 (by linarith)
  have hne : a.pos (max 0 (t - d)) ≠ a.pos t := fun h2 =>
    h1.ne (hi ⟨le_max_right _ _, by linarith⟩ ⟨by linarith, by linarith⟩ h2)
  have hw : a.pos t ∈ offSet (offStopped a s) := by
    rw [offSet_stopped ha.1, hT]
    exact ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  have hz : a.pos (max 0 (t - d)) ∈ offSet (offStopped a s) := by
    rw [offSet_stopped ha.1, hT]
    exact ⟨_, ⟨le_max_left _ _, h1.le⟩, rfl⟩
  obtain ⟨x, hx, ex⟩ := hz
  obtain ⟨y, hy, ey⟩ := hw
  exact ⟨_, hx, _, hy, fun h => hne (by rw [← ex, ← ey, OnePoint.coe_injective h])⟩

/-- A line stopped at a smaller size is part of the line stopped at a larger one. -/
private theorem offSet_le {a : OffRay} (ha : Arcy a) {s s' : ℝ} (hs : Hit a s) (hs' : Hit a s') (h : s ≤ s') :
    offSet (offStopped a s) ⊆ offSet (offStopped a s') := by
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨t', ht', rfl⟩ := hs'
  have htt : t ≤ t' := by
    by_contra hc
    exact absurd (size_lt ha ht' (not_le.1 hc)) (not_lt.2 h)
  rw [offSet_stopped ha.1, offSet_stopped ha.1, offTime_size ha ht, offTime_size ha ht']
  exact image_mono (Icc_subset_Icc_right htt)

/-- The value of an optional curve, with a second curve if there is none, is a measurable function. -/
private theorem measurable_orElse : Measurable fun x : Option Curve × Curve => x.1.getD x.2 := by
  intro s hs
  have h1 : MeasurableSet (some '' s : Set (Option Curve)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, hs, rfl⟩)
  have h2 : MeasurableSet ({none} : Set (Option Curve)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have e : (fun x : Option Curve × Curve => x.1.getD x.2) ⁻¹' s =
      Prod.fst ⁻¹' (some '' s) ∪ (Prod.fst ⁻¹' {none} ∩ Prod.snd ⁻¹' s) := by
    ext ⟨o, c⟩
    cases o <;> simp
  rw [e]
  exact (h1.preimage measurable_fst).union ((h2.preimage measurable_fst).inter (hs.preimage measurable_snd))

/-- On the event `q ≤ T` the heights are known from the germ of the field at the two lines. -/
private theorem heights_com (S : Setup b p u₁ u₂ v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂ T₁ T₂ T q) :
    Measurable[N25_1Fin.Com (germSigma b F₁ F₂ T) (ProbabilityTheory.cond b.law {f | q ≤ T f})]
      (stoppedHeights b F₁ F₂ N₁ N₂ q) := by
  have hq : flowing p.q := ⟨S.hp.1, S.hk⟩
  have := (show Bgd b p from S.hb.imp And.left id).isProb S.hp hq
  have hEm : MeasurableSet {f : Fld b.U | q ≤ T f} := measurableSet_le measurable_const S.hTm
  have hQP : ProbabilityTheory.cond b.law {f | q ≤ T f} ≪ b.law := cond_absolutelyContinuous
  have hQE : ∀ᵐ f ∂ProbabilityTheory.cond b.law {f | q ≤ T f}, q ≤ T f := ae_cond_mem hEm
  obtain ⟨CE, hCE, hEC⟩ := event_lines S
  -- The reference sizes. On the event the one of line 1 is a number.
  obtain ⟨rk, hrk⟩ : ∃ rk : ℕ → ℚ, ∀ k, (rk k : ℝ) = 1 / ((k : ℝ) + 1) :=
    ⟨fun k => 1 / ((k : ℚ) + 1), fun k => by simp⟩
  have hrkpos : ∀ k, (0 : ℝ) < (rk k : ℝ) := fun k => by
    rw [hrk]
    positivity
  have hne : {j : ℕ | (rk j : ℝ) ≤ q}.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt S.hq
    exact ⟨n, (hrk n).trans_le hn.le⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (rk (sInf {j : ℕ | (rk j : ℝ) ≤ q}) : ℝ) := ⟨_, rfl⟩
  have hrpos : 0 < r := hr ▸ hrkpos _
  have hrq : r ≤ q := hr ▸ Nat.sInf_mem hne
  have hfix : ∀ᵐ f ∂b.law, q ≤ T f → refSize (F₁ f) q = r := by
    filter_upwards [line_good S.hF₁, S.hTr] with f h1 h2 hE
    have e : {j : ℕ | 1 / ((j : ℝ) + 1) ≤ q ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = 1 / ((j : ℝ) + 1)} =
        {j : ℕ | (rk j : ℝ) ≤ q} := by
      ext j
      simp only [mem_ofPred_eq, hrk]
      exact and_iff_left_of_imp fun h => hit_below h1.1.1 h2 ⟨by positivity, h.trans hE⟩
    unfold refSize
    rw [e, hr]
    exact (hrk _).symm
  have hhit : ∀ (f : Fld b.U) (k : ℕ), (F₂ f).sample (rk k) ≠ none ↔ Hit (F₂ f) (rk k) := fun f k => by
    constructor
    · intro h
      by_contra hn
      exact h (sample_none hn)
    · intro h
      rw [sample_some h]
      exact Option.some_ne_none _
  have hfix2 : ∀ (f : Fld b.U) (k : ℕ), (F₂ f).sample (rk k) ≠ none → (∀ j < k, (F₂ f).sample (rk j) = none) →
      refSize (F₂ f) 1 = (rk k : ℝ) := by
    intro f k hk hn
    have h1 : ∀ j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := fun j => by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg j)
    have e : IsLeast {j : ℕ | 1 / ((j : ℝ) + 1) ≤ 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₂ f).size t = 1 / ((j : ℝ) + 1)}
        k := by
      refine ⟨⟨h1 k, ?_⟩, fun j hj => not_lt.1 fun hlt => ?_⟩
      · rw [← hrk]
        exact (hhit f k).1 hk
      · have h2 : Hit (F₂ f) (rk j) := by
          rw [hrk]
          exact hj.2
        exact (hhit f j).2 h2 (hn j hlt)
    unfold refSize
    rw [e.csInf_eq, hrk]
  -- The stopped lines of the approximation and their means.
  have hmax₁ : ∀ᵐ f ∂b.law, (F₁ f).maximal b.U u₁ := S.hF₁.2.mono fun _ h => h.1.1
  have hmax₂ : ∀ᵐ f ∂b.law, (F₂ f).maximal b.U u₂ := S.hF₂.2.mono fun _ h => h.1.1
  have hS₁ : ∀ n, LineStop b F₁ fun f => min r (T₁ n f) := fun n =>
    reachedStop_min (P := b.law) (a := F₁) hmax₁ (S.hT₁ n) hrpos
  have hS₂ : ∀ k n, LineStop b F₂ fun f => min (rk k : ℝ) (T₂ n f) := fun k n =>
    reachedStop_min (P := b.law) (a := F₂) hmax₂ (S.hT₂ n) (hrkpos k)
  have hφ₁ : ∀ n, ∃ φ : (ℚ → Option Curve) → Curve, Measurable φ ∧
      ∀ᵐ f ∂b.law, φ (offPast (F₁ f) r) = offStopped (F₁ f) (min r (T₁ n f)) := fun n => by
    obtain ⟨-, φ, hφ, e⟩ := reachedStop_of_past (P := b.law) (a := F₁) S.hF₁.1.aemeasurable hmax₁ (hS₁ n)
      (q := r) (ae_of_all _ fun _ => min_le_left _ _)
    exact ⟨φ, hφ, e⟩
  have hφ₂ : ∀ k n, ∃ φ : (ℚ → Option Curve) → Curve, Measurable φ ∧
      ∀ᵐ f ∂b.law, φ (offPast (F₂ f) (rk k)) = offStopped (F₂ f) (min (rk k : ℝ) (T₂ n f)) := fun k n => by
    obtain ⟨-, φ, hφ, e⟩ := reachedStop_of_past (P := b.law) (a := F₂) S.hF₂.1.aemeasurable hmax₂ (hS₂ k n)
      (q := (rk k : ℝ)) (ae_of_all _ fun _ => min_le_left _ _)
    exact ⟨φ, hφ, e⟩
  choose φ₁ hφ₁m hφ₁e using hφ₁
  choose φ₂ hφ₂m hφ₂e using hφ₂
  choose M hM using fun k n => exists_pairMean S.hb S.hp S.hk S.h0 S.hu₁ S.hu₂ S.hF₁ S.hF₂ (hS₁ n) (hS₂ k n)
  choose g hg hread using fun k n =>
    read_heights_of_mean S.hb S.hp S.hk S.hF₁ S.hF₂ S.hN (hS₁ n) (hS₂ k n) (hM k n) hrpos (hrkpos k)
  -- The records of the approximation are functions of the record of the two lines, on the event.
  obtain ⟨past, hpast⟩ : ∃ past : Curve → ℚ → Option Curve,
      ∀ c s, past c s = if 0 ≤ s ∧ (s : ℝ) ≤ r then some (cutAt c s) else none := ⟨_, fun _ _ => rfl⟩
  have hpastm : Measurable past := measurable_pi_iff.2 fun s => by
    simp only [hpast]
    split_ifs
    · exact N25_1.measurable_option_some.comp (measurable_cut measurable_id measurable_const)
    · exact measurable_const
  obtain ⟨past₂, hpast₂⟩ : ∃ past₂ : ℕ → (ℚ → Option Curve) → ℚ → Option Curve,
      ∀ k R s, past₂ k R s = if (s : ℝ) ≤ (rk k : ℝ) then R s else none := ⟨_, fun _ _ _ => rfl⟩
  have hpast₂m : ∀ k, Measurable (past₂ k) := fun k => measurable_pi_iff.2 fun s => by
    simp only [hpast₂]
    split_ifs
    · exact measurable_pi_apply s
    · exact measurable_const
  have hrec : ∀ k n, ∀ᵐ f ∂b.law, q ≤ T f →
      (offStopped (F₁ f) (min r (T₁ n f)), offStopped (F₂ f) (min (rk k : ℝ) (T₂ n f))) =
        (φ₁ n (past (stoppedLines b F₁ F₂ T f).2), φ₂ k n (past₂ k (stoppedLines b F₁ F₂ T f).1)) ∧
      offBoth (stoppedLines b F₁ F₂ T f) ∪ (offSet (offStopped (F₁ f) (min r (T₁ n f))) ∪
        offSet (offStopped (F₂ f) (min (rk k : ℝ) (T₂ n f)))) = offBoth (stoppedLines b F₁ F₂ T f) := by
    intro k n
    filter_upwards [line_good S.hF₁, line_good S.hF₂, S.hTr, hφ₁e n, hφ₂e k n, (hS₁ n).2, (hS₂ k n).2]
      with f h1 h2 h3 h4 h5 h6 h7 hE
    have hrT : r ≤ T f := hrq.trans hE
    have hp1 : past (offStopped (F₁ f) (T f)) = offPast (F₁ f) r := by
      funext s
      rw [hpast]
      unfold offPast
      by_cases hs : (s : ℝ) ≤ r
      · by_cases h0 : 0 ≤ s
        · have h0' : (s : ℝ) ∈ Icc 0 (T f) := ⟨by exact_mod_cast h0, hs.trans hrT⟩
          rw [ite_eq_left ⟨h0, hs⟩, ite_eq_left hs, sample_some (hit_below h1.1.1 h3 h0'),
            cutAt_stopped h1.1.1 h3 h0']
        · rw [ite_eq_right fun h => h0 h.1, ite_eq_left hs,
            sample_none fun h => h0 (by exact_mod_cast hit_nonneg h)]
      · rw [ite_eq_right fun h => hs h.2, ite_eq_right hs]
    have hp2 : past₂ k (F₂ f).sample = offPast (F₂ f) (rk k) := by
      funext s
      rw [hpast₂]
      rfl
    refine ⟨Prod.ext ?_ ?_, union_eq_left.2 (union_subset ?_ ?_)⟩
    · show offStopped (F₁ f) (min r (T₁ n f)) = φ₁ n (past (offStopped (F₁ f) (T f)))
      rw [hp1, h4]
    · show offStopped (F₂ f) (min (rk k : ℝ) (T₂ n f)) = φ₂ k n (past₂ k (F₂ f).sample)
      rw [hp2, h5]
    · refine (offSet_le h1.1 h6.2 h3 ((min_le_left _ _).trans hrT)).trans fun w hw => Or.inr ?_
      show w ∈ offHit (offStopped (F₁ f) (T f))
      unfold offHit
      rw [ite_eq_left (nontrivial_stopped h1.1 h3 (S.hq.trans_le hE))]
      exact hw
    · exact (wholeSeen_subset h2.1 h7.2).trans subset_union_left
  -- The pinned means are known from the germ at the two lines.
  have hpinC : ∀ k n, Measurable[N25_1Fin.Com (germSigma b F₁ F₂ T) (ProbabilityTheory.cond b.law {f | q ≤ T f})]
      (b.gauge.pin ∘ M k n) := by
    intro k n V hV
    obtain ⟨B₀, hB₀, hVB⟩ := (hM k n).germ.2.2.1.2 V hV
    have hmem : MeasurableSet[germSigma b F₁ F₂ T] (B₀ ∩ {f | q ≤ T f}) := by
      refine MeasurableSpace.measurableSet_iInf.2 fun m => ?_
      let Rs : Fld b.U → Curve × Curve := fun f =>
        (offStopped (F₁ f) (min r (T₁ n f)), offStopped (F₂ f) (min (rk k : ℝ) (T₂ n f)))
      let As : Fld b.U → Window := fun f => win (points b.U \ (offSet (Rs f).1 ∪ offSet (Rs f).2))
      let Ab : Fld b.U → Window := fun f =>
        win (points b.U \ (offBoth (stoppedLines b F₁ F₂ T f) ∪ (offSet (Rs f).1 ∪ offSet (Rs f).2)))
      have hfm : Measurable fun x : Curve × Curve => win (points b.U \ (offSet x.1 ∪ offSet x.2)) := by
        simp only [win_union]
        exact N30_2Fin.measurable_inf_window.comp (((measurable_awayWin b.U).comp measurable_fst).prodMk
          ((measurable_awayWin b.U).comp measurable_snd))
      have hsub : ∀ f, b.wall (As f) ⊆ b.wall (Ab f) := fun f =>
        sdiff_subset_sdiff_right (interior_mono (sdiff_subset_sdiff_right subset_union_right))
      have hle := germ_le (b := b) (valid_of_core S.hb hq) (plane_of_core S.hb hq)
        (Z := fun f => (stoppedLines b F₁ F₂ T f, Rs f)) (prj := Prod.snd) measurable_snd (A := Ab) (A' := As)
        (f := fun x : Curve × Curve => win (points b.U \ (offSet x.1 ∪ offSet x.2))) hfm
        (ae_of_all _ fun _ => rfl) hsub m
      obtain ⟨hBm, C, hC, hae⟩ := N22_1Fin.mem_readSigma.1 (hle _ (MeasurableSpace.measurableSet_iInf.1 hB₀ m))
      refine N22_1Fin.mem_readSigma.2 ⟨hBm.inter hEm,
        {y | ((y.1, (φ₁ n (past y.1.2), φ₂ k n (past₂ k y.1.1))), y.2) ∈ C ∧ y.1 ∈ CE}, ?_, ?_⟩
      · have h1 : Measurable fun y : ((ℚ → Option Curve) × Curve) × Patch =>
            ((y.1, (φ₁ n (past y.1.2), φ₂ k n (past₂ k y.1.1))), y.2) :=
          (measurable_fst.prodMk (((hφ₁m n).comp (hpastm.comp (measurable_snd.comp measurable_fst))).prodMk
            ((hφ₂m k n).comp ((hpast₂m k).comp (measurable_fst.comp measurable_fst))))).prodMk measurable_snd
        exact (h1 hC).inter (measurable_fst hCE)
      · filter_upwards [hae, hrec k n, hEC] with f h1 h2 h3
        show f ∈ B₀ ∧ q ≤ T f ↔
          ((stoppedLines b F₁ F₂ T f, (φ₁ n (past (stoppedLines b F₁ F₂ T f).2),
              φ₂ k n (past₂ k (stoppedLines b F₁ F₂ T f).1))),
            germPatch b (lineWin b F₁ F₂ T f) m f) ∈ C ∧ stoppedLines b F₁ F₂ T f ∈ CE
        by_cases hE : q ≤ T f
        · have hR : Rs f = (φ₁ n (past (stoppedLines b F₁ F₂ T f).2),
              φ₂ k n (past₂ k (stoppedLines b F₁ F₂ T f).1)) := (h2 hE).1
          have hA : Ab f = lineWin b F₁ F₂ T f := congrArg (fun X => win (points b.U \ X)) (h2 hE).2
          rw [← hR, ← hA]
          exact and_congr h1 h3
        · exact iff_of_false (fun h => hE h.2) fun h => hE (h3.2 h.2)
    refine N25_1Fin.measurableSet_com.2 (N25_1Fin.known_congr ?_ ⟨_, hmem, ae_of_all _ fun _ => Iff.rfl⟩)
    filter_upwards [hQP.ae_le hVB, hQE] with f h1 h2
    exact h1.trans ⟨fun h => ⟨h, h2⟩, fun h => h.1⟩
  -- The record of the two lines is known from the germ.
  have hslC : Measurable[N25_1Fin.Com (germSigma b F₁ F₂ T) (ProbabilityTheory.cond b.law {f | q ≤ T f})]
      (stoppedLines b F₁ F₂ T) := by
    obtain ⟨G, hR⟩ := seen_joint S
    have hR' : Measurable[germSigma b F₁ F₂ T] (hR.meas.mk _) := fun B hB =>
      MeasurableSpace.measurableSet_iInf.2 fun _ =>
        measurable_readSigma_of hR.meas.measurable_mk measurable_fst (hR.meas.ae_eq_mk.mono fun _ h => h.symm) hB
    exact N25_1Fin.measurable_com_congr (hQP.ae_le hR.meas.ae_eq_mk) (hR'.mono N25_1Fin.le_com le_rfl)
  -- The heights are the limit of what is read from these.
  obtain ⟨cur, hcur⟩ : ∃ cur : ℕ → (ℚ → Option Curve) × Curve → Curve × Curve,
      ∀ k y, cur k y = (cutAt y.2 r, (y.1 (rk k)).getD y.2) := ⟨_, fun _ _ => rfl⟩
  have hcurm : ∀ k, Measurable (cur k) := fun k => by
    have h1 : Measurable fun y : (ℚ → Option Curve) × Curve => (y.1 (rk k), y.2) :=
      ((measurable_pi_apply (rk k)).comp measurable_fst).prodMk measurable_snd
    have h2 : Measurable fun y : (ℚ → Option Curve) × Curve => (y.1 (rk k)).getD y.2 := measurable_orElse.comp h1
    rw [funext (hcur k)]
    exact (measurable_cut measurable_snd measurable_const).prodMk h2
  have hEk : ∀ k, MeasurableSet {R : ℚ → Option Curve | R (rk k) ≠ none ∧ ∀ j < k, R (rk j) = none} := by
    intro k
    have h0 : MeasurableSet ({none} : Set (Option Curve)) :=
      MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    have hn : ∀ j, MeasurableSet {R : ℚ → Option Curve | R (rk j) = none} := fun j =>
      h0.preimage (measurable_pi_apply (rk j))
    have h : MeasurableSet {R : ℚ → Option Curve | ∀ j < k, R (rk j) = none} := by
      have e : {R : ℚ → Option Curve | ∀ j < k, R (rk j) = none} =
          ⋂ j, ⋂ _ : j < k, {R : ℚ → Option Curve | R (rk j) = none} := by
        ext R
        simp only [mem_ofPred_eq, mem_iInter]
      rw [e]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hn j
    exact (hn k).compl.inter h
  have hex : ∀ᵐ f ∂b.law, ∃ k, (F₂ f).sample (rk k) ≠ none ∧ ∀ j < k, (F₂ f).sample (rk j) = none := by
    filter_upwards [line_good S.hF₂, (S.hT₂ 0).2] with f h1 h2
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt h2.1
    have h : ∃ k, (F₂ f).sample (rk k) ≠ none :=
      ⟨k, (hhit f k).2 (hit_below h1.1.1 h2.2 ⟨(hrkpos k).le, (hrk k).trans_le hk.le⟩)⟩
    exact ⟨Nat.find h, Nat.find_spec h, fun j hj => not_not.1 (Nat.find_min h hj)⟩
  have hval : ∀ᵐ f ∂b.law, q ≤ T f → ∀ k, (F₂ f).sample (rk k) ≠ none → (∀ j < k, (F₂ f).sample (rk j) = none) →
      ∀ᶠ n in atTop, g k n (cur k (stoppedLines b F₁ F₂ T f), b.gauge.pin (M k n f)) =
        stoppedHeights b F₁ F₂ N₁ N₂ q f := by
    filter_upwards [line_good S.hF₁, S.hTr, hfix, S.he₁, S.he₂, ae_all_iff.2 fun k => ae_all_iff.2 (hread k)]
      with f h1 h3 h4 h5 h6 h7 hE k hk hn
    have h0 : r ∈ Icc 0 (T f) := ⟨hrpos.le, hrq.trans hE⟩
    have hit2 := (hhit f k).1 hk
    obtain ⟨t₁, ht₁, e1⟩ := hit_below h1.1.1 h3 h0
    obtain ⟨t₂, ht₂, e2⟩ := id hit2
    filter_upwards [h5 t₁ ht₁, h6 t₂ ht₂] with n a1 a2
    rw [e1] at a1
    rw [e2] at a2
    have hc : cur k (stoppedLines b F₁ F₂ T f) =
        (offStopped (F₁ f) (min r (T₁ n f)), offStopped (F₂ f) (min (rk k : ℝ) (T₂ n f))) := by
      rw [hcur, min_eq_left a1, min_eq_left a2]
      refine Prod.ext (cutAt_stopped h1.1.1 h3 h0) ?_
      show ((F₂ f).sample (rk k)).getD _ = _
      rw [sample_some hit2]
      rfl
    rw [hc, ← h7 k n (le_min le_rfl a1) (le_min le_rfl a2)]
    unfold stoppedHeights
    rw [h4 hE, hfix2 f k hk hn]
  intro s _
  rw [← biUnion_preimage_singleton]
  refine MeasurableSet.biUnion s.to_countable fun z _ => ?_
  have hW : MeasurableSet[N25_1Fin.Com (germSigma b F₁ F₂ T) (ProbabilityTheory.cond b.law {f | q ≤ T f})]
      (⋃ k, {x | (stoppedLines b F₁ F₂ T x).1 ∈
          {R : ℚ → Option Curve | R (rk k) ≠ none ∧ ∀ j < k, R (rk j) = none}} ∩
        {x | ∀ᶠ n in atTop, g k n (cur k (stoppedLines b F₁ F₂ T x), b.gauge.pin (M k n x)) = z}) := by
    refine MeasurableSet.iUnion fun k => MeasurableSet.inter ((measurable_fst.comp hslC) (hEk k)) ?_
    have e : {x | ∀ᶠ n in atTop, g k n (cur k (stoppedLines b F₁ F₂ T x), b.gauge.pin (M k n x)) = z} =
        ⋃ N : ℕ, ⋂ n, ⋂ _ : N ≤ n,
          {x | g k n (cur k (stoppedLines b F₁ F₂ T x), b.gauge.pin (M k n x)) = z} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, eventually_atTop]
    rw [e]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      ((hg k n).comp (((hcurm k).comp hslC).prodMk (hpinC k n))) (measurableSet_singleton z)
  refine N25_1Fin.measurableSet_com.2 (N25_1Fin.known_congr ?_ (N25_1Fin.measurableSet_com.1 hW))
  filter_upwards [hQE, hQP.ae_le hex, hQP.ae_le hval] with x hx h1 h2
  simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hz
    obtain ⟨k, hk, hn⟩ := h1
    exact ⟨k, ⟨hk, hn⟩, (h2 hx k hk hn).mono fun n hn' => hn'.trans hz⟩
  · rintro ⟨k, ⟨hk, hn⟩, hz⟩
    obtain ⟨n, a1, a2⟩ := ((h2 hx k hk hn).and hz).exists
    exact a1.symm.trans a2

/-- The Green variance off the two lines is read from the record. -/
private theorem var_meas (S : Setup b p u₁ u₂ v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂ T₁ T₂ T q) (φ : Test b.U) :
    AEStronglyMeasurable[recSigma b F₁ F₂ T N₁ N₂ q]
      (fun f => greenCov (points b.U \ offBoth (stoppedLines b F₁ F₂ T f)) φ φ) b.law := by
  obtain ⟨G, hR⟩ := seen_joint S
  have hR' : Measurable[recSigma b F₁ F₂ T N₁ N₂ q] (hR.meas.mk _) :=
    measurable_readSigma_of hR.meas.measurable_mk measurable_fst
      (hR.meas.ae_eq_mk.mono fun _ h => h.symm)
  have hg : Measurable fun y => greenCov (points b.U \ closure (pairSet y)) φ φ :=
    measurable_green_closure b.U (fun _ hC => measurableSet_disjoint_pairSet hC) φ
  refine ⟨_, (hg.comp hR').stronglyMeasurable, ?_⟩
  filter_upwards [hR.meas.ae_eq_mk, line_good S.hF₁] with f h1 h2
  show _ = greenCov (points b.U \ closure (pairSet (hR.meas.mk _ f))) φ φ
  rw [← h1]
  unfold stoppedLines
  rw [closure_pairSet h2.1.1]

/-- The two stopped lines form a local record with a mean. -/
private theorem exists_record (S : Setup b p u₁ u₂ v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂ T₁ T₂ T q) :
    ∃ M : Fld b.U → Fld b.U, LocalRecord b (stoppedLines b F₁ F₂ T) (lineWin b F₁ F₂ T) M := by
  have hq : flowing p.q := ⟨S.hp.1, S.hk⟩
  have := (show Bgd b p from S.hb.imp And.left id).isProb S.hp hq
  obtain ⟨G, hR⟩ := seen_joint S
  obtain ⟨M, hM⟩ := hR.exists_mean (valid_of_core S.hb hq) (plane_of_core S.hb hq)
  have e : (fun f => win (points b.U \ jointSet b (stoppedLines b F₁ F₂ T f))) = lineWin b F₁ F₂ T :=
    funext fun f => by
      show win _ = win _
      congr 1
      ext z
      simp only [jointSet, Set.mem_sdiff, mem_inter_iff]
      tauto
  rw [e] at hM
  exact ⟨M, hM⟩

/-- **The splitting on the setup.** -/
theorem main (S : Setup b p u₁ u₂ v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂ T₁ T₂ T q) :
    ∃ M : Fld b.U → Fld b.U, SplitStopped b F₁ F₂ T N₁ N₂ q M := by
  have hq : flowing p.q := ⟨S.hp.1, S.hk⟩
  have := (show Bgd b p from S.hb.imp And.left id).isProb S.hp hq
  have : IsProbabilityMeasure (ProbabilityTheory.cond b.law {f | q ≤ T f}) := cond_isProbabilityMeasure S.hE
  have hQP : ProbabilityTheory.cond b.law {f | q ≤ T f} ≪ b.law := cond_absolutelyContinuous
  obtain ⟨M, hLR⟩ := exists_record S
  have hG₁ : recSigma b F₁ F₂ T N₁ N₂ q ≤ _ := N21_3.readSigma_le _ _
  have hG₂ : germSigma b F₁ F₂ T ≤ _ := iInf_le_of_le 0 (N21_3.readSigma_le _ _)
  have hEm : MeasurableSet {f : Fld b.U | q ≤ T f} := measurableSet_le measurable_const S.hTm
  obtain ⟨C, hC, hEC⟩ := event_lines S
  have hE₁ : MeasurableSet[recSigma b F₁ F₂ T N₁ N₂ q] {f | q ≤ T f} :=
    mem_readSigma_fst (J := stoppedHeights b F₁ F₂ N₁ N₂ q) hEm hC hEC
  have hE₂ : MeasurableSet[germSigma b F₁ F₂ T] {f | q ≤ T f} :=
    MeasurableSpace.measurableSet_iInf.2 fun _ => mem_readSigma_fst hEm hC hEC
  have hc : (b.law {f | q ≤ T f})⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc' : (b.law {f | q ≤ T f})⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 S.hE
  have hsQ : SplitMean b (ProbabilityTheory.cond b.law {f | q ≤ T f}) (germSigma b F₁ F₂ T) id
      (lineWin b F₁ F₂ T) M := N30_2Fin.splitMean_restrict hG₂ aemeasurable_id hLR.germ hE₂ hc hc'
  obtain ⟨⟨R', hR'm, hRR'⟩, k, hk, hkA⟩ := hLR.reads
  have hR'G₁ : Measurable[recSigma b F₁ F₂ T N₁ N₂ q] R' :=
    measurable_readSigma_of hR'm measurable_fst (hRR'.mono fun x hx => hx.symm)
  have hR'G₂ : Measurable[germSigma b F₁ F₂ T] R' := fun B hB =>
    MeasurableSpace.measurableSet_iInf.2 fun _ =>
      measurable_readSigma_of hR'm measurable_fst (hRR'.mono fun x hx => hx.symm) hB
  have hRcom : Measurable[N25_1Fin.Com (germSigma b F₁ F₂ T) (ProbabilityTheory.cond b.law {f | q ≤ T f})]
      (stoppedLines b F₁ F₂ T) :=
    N25_1Fin.measurable_com_congr (hQP.ae_le hRR') (hR'G₂.mono N25_1Fin.le_com le_rfl)
  have h12 : recSigma b F₁ F₂ T N₁ N₂ q ≤
      N25_1Fin.Com (germSigma b F₁ F₂ T) (ProbabilityTheory.cond b.law {f | q ≤ T f}) :=
    readSigma_le_com hQP (hRcom.prodMk (heights_com S))
  have hA : Recorded (ProbabilityTheory.cond b.law {f | q ≤ T f}) (recSigma b F₁ F₂ T N₁ N₂ q)
      (lineWin b F₁ F₂ T) :=
    recorded_ac hQP (recorded_of_ae hG₁ (hk.comp hR'G₁) (by
      filter_upwards [hkA, hRR'] with f h1 h2
      exact h1.symm.trans (congrArg k h2)))
  have hpts : ∀ᵐ f ∂b.law, points (lineWin b F₁ F₂ T f) = points b.U \ offBoth (stoppedLines b F₁ F₂ T f) :=
    (closed_ae S).mono fun f hf => (b.U.isOpen.sdiff hf).interior_eq
  have hvar : ∀ φ : Test b.U, AEStronglyMeasurable[recSigma b F₁ F₂ T N₁ N₂ q]
      (fun f => greenCov (points (lineWin b F₁ F₂ T f)) φ φ) (ProbabilityTheory.cond b.law {f | q ≤ T f}) :=
    fun φ => ((var_meas S φ).mono_ac hQP).congr (hQP.ae_le (hpts.mono fun f hf =>
      congrArg (fun A => greenCov A φ φ) hf.symm))
  have hpinC : Measurable[N25_1Fin.Com (germSigma b F₁ F₂ T) (ProbabilityTheory.cond b.law {f | q ≤ T f})]
      (b.gauge.pin ∘ M) := fun B hB => N25_1Fin.measurableSet_com.2 (hsQ.2.2.1.2 B hB)
  have hcis : ∀ φ : Test b.U, (b.U = ⊤ → resonant (period p.q) φ) →
      Measurable[N25_1Fin.Com (recSigma b F₁ F₂ T N₁ N₂ q) (ProbabilityTheory.cond b.law {f | q ≤ T f})]
        fun x => cis (M x φ) := by
    intro φ hφ
    have e : (fun x => cis (M x φ)) = fun x => cis ((b.gauge.pin ∘ M) x φ) :=
      funext fun x => cis_pin S.hb hq ⟨0, S.h0⟩ (M x) φ hφ
    have hY2 : AEStronglyMeasurable[germSigma b F₁ F₂ T] (fun x => cis (M x φ))
        (ProbabilityTheory.cond b.law {f | q ≤ T f}) := by
      refine aesm_of_com_complex hG₂ ?_
      rw [e]
      exact cis_cont.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp hpinC)
    have h2 := split_pull aemeasurable_id hsQ φ hY2
    obtain ⟨c, -, hn⟩ := (S.h8 φ hφ).2
    have hn1 := hn 1
    simp only [Int.cast_one, one_mul, one_pow] at hn1
    have hX : Integrable (fun y : Fld b.U => cis (y φ)) b.law :=
      cis_integrable (LQGMetric.measurable_distOn_apply φ).aemeasurable
    have hXQ : Integrable (fun y : Fld b.U => cis (y φ)) (ProbabilityTheory.cond b.law {f | q ≤ T f}) :=
      cis_integrable (LQGMetric.measurable_distOn_apply φ).aemeasurable
    have h1 : condExp (recSigma b F₁ F₂ T N₁ N₂ q) (ProbabilityTheory.cond b.law {f | q ≤ T f})
        (fun y => cis (y φ)) =ᵐ[ProbabilityTheory.cond b.law {f | q ≤ T f}]
        fun x => ((Real.exp (-greenCov (points (lineWin b F₁ F₂ T x)) φ φ / 2) : ℝ) : ℂ) * cis (c x) := by
      filter_upwards [condExp_cond_eq hG₁ hE₁ S.hE hX hn1, hQP.ae_le hpts] with x a1 a2
      exact a1.trans (by rw [charGaussian_eq, a2])
    exact cis_known hG₁ hG₂ h12 hXQ (hY2.mono hG₂) (fun _ => cis_norm _) (hvar φ) h2 h1
  have hpin : Recorded (ProbabilityTheory.cond b.law {f | q ≤ T f}) (recSigma b F₁ F₂ T N₁ N₂ q)
      (b.gauge.pin ∘ M) :=
    recorded_of_com hsQ.2.2.1.1 (pin_known S.hb hq ⟨0, S.h0⟩ hcis)
  exact ⟨M, split_core hG₁ hG₂ h12 aemeasurable_id hsQ hA hpin hvar⟩

end PrintedP5B9SplitMean

/-- On the event `q ≤ T` one mean splits the field off the two lines. -/
theorem split_stopped {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    {T : Fld b.U → ℝ} (hTm : Measurable T)
    (hT : RecordStop b.law (fun f s => ((F₂ f).sample, offPast (F₁ f) s)) T)
    (hTr : ∀ᵐ f ∂b.law, ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T f)
    {q : ℝ} (hq : 0 < q)
    (h8 : NorStopped b p F₁ F₂ T N₁ N₂ q) (hE : b.law {f | q ≤ T f} ≠ 0) :
    ∃ M : Fld b.U → Fld b.U, SplitStopped b F₁ F₂ T N₁ N₂ q M := by
  exact PrintedP5B9SplitMean.main ⟨hb, hp, hk, h0, hu₁, hu₂, hF₁, hF₂, hN, hT₁, hT₂, hm₁, hm₂, he₁, he₂, hTm, hT,
    hTr, hq, h8, hE⟩

end IGBlueprint.PrintedP5
