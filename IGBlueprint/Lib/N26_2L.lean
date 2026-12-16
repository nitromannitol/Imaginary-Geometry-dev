import IGBlueprint.Lib.N26_2E
import InteractingSLE.GFF.LocalSets.BoundaryVanishing
import LQGMetric.Field.MarkovWeyl2Fam

/-!
# Node 26.2, the probabilistic log bounds

Route of the printed proof, in the layer form: the conditional mean `M` paired with the radial
bump of radius `δₙ = δ₀ 2⁻ⁿ` has exponential moments `E e^{|M(ρ)|/∫ρ} ≤ 2 e^{|m| + Var/2}`
(conditional Jensen and the Gaussian moment generating function); Tonelli and Markov on dyadic
scales and Borel–Cantelli bound `∫_Q e^{|M(ρ_{y,δₙ})|/∫ρ} dy` by `e^{(c+1)n+b}` for all large `n`;
the sub-mean value inequality for `e^{|u|}`, `u` harmonic, turns this into `|u| ≤ α + β n` at
clearance `2 δₙ` from the exceptional set.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N26_2

open IGBlueprint
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest
  integral_mul_bumpFun_of_harmonic tsupport_bumpFun_subset
  ofReal_exp_mul_le_lintegral_of_harmonic lintegral_ofReal_exp_of_hasGaussianLaw)
open LQGMetric.GM (radProf contDiff_radProf radProf_eq_zero)
open QuantumZipper (zeroGFFTestCov)

/-- Restated with the body of `IGBlueprint.ConditionalField` (`S26Reflection.lean`). -/
def ConditionalField {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {U : Window} (P : Measure Ω) (h M : Ω → Fld U) :=
  G ≤ mΩ ∧ Recorded P G M ∧
    ∀ φ : Test U, condExp G P (fun x => h x φ) =ᵐ[P] fun x => M x φ

/-- **Borel–Cantelli on dyadic scales.** If the exponential moments of a jointly measurable
field are at most `e^{c n + b}` on regions of bounded area, then almost surely, for all large `n`,
the integral of `e^{|F n|}` over the region is below `e^{(c+1) n + b}`. -/
theorem ae_eventually_lintegral_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {F : ℕ → Ω × ℂ → ℝ} (hF : ∀ n, Measurable (F n)) {S : ℕ → Set ℂ} {A : ℝ≥0∞}
    (hA : A ≠ ⊤) (hS : ∀ n, volume (S n) ≤ A) {c b : ℝ}
    (hmom : ∀ n : ℕ, ∀ y ∈ S n, ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P ≤
      ENNReal.ofReal (Real.exp (c * n + b))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∫⁻ y in S n, ENNReal.ofReal (Real.exp |F n (ω, y)|) <
      ENNReal.ofReal (Real.exp ((c + 1) * n + b)) := by
  set I : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ y in S n, ENNReal.ofReal (Real.exp |F n (ω, y)|)
    with hI
  have hm : ∀ n, Measurable fun p : Ω × ℂ => ENNReal.ofReal (Real.exp |F n p|) := fun n =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hF n).abs)
  have hIm : ∀ n, Measurable (I n) := fun n => (hm n).lintegral_prod_right'
  have hEI : ∀ n : ℕ, ∫⁻ ω, I n ω ∂P ≤ A * ENNReal.ofReal (Real.exp (c * n + b)) := by
    intro n
    rw [hI, lintegral_lintegral_swap (hm n).aemeasurable]
    calc ∫⁻ y in S n, ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P
        ≤ ∫⁻ _ in S n, ENNReal.ofReal (Real.exp (c * n + b)) :=
          setLIntegral_mono measurable_const fun y hy => hmom n y hy
      _ = ENNReal.ofReal (Real.exp (c * n + b)) * volume (S n) := setLIntegral_const _ _
      _ ≤ A * ENNReal.ofReal (Real.exp (c * n + b)) := by rw [mul_comm]; gcongr; exact hS n
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1)) with hr
  have hr1 : r < 1 := ENNReal.ofReal_lt_one.2 (by
    simpa using Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num))
  have hPF : ∀ n : ℕ,
      P {ω | ENNReal.ofReal (Real.exp ((c + 1) * n + b)) ≤ I n ω} ≤ A * r ^ n := by
    intro n
    refine (meas_ge_le_lintegral_div (hIm n).aemeasurable
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_
    refine ENNReal.div_le_of_le_mul ((hEI n).trans (le_of_eq ?_))
    rw [hr, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have hsum : ∑' n : ℕ, P {ω | ENNReal.ofReal (Real.exp ((c + 1) * n + b)) ≤ I n ω} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, A * r ^ n) ?_ (ENNReal.tsum_le_tsum hPF)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hA (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hr1).ne')
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  simpa [not_le] using hn

/-- **Sub-mean value bound.** If `g` is harmonic near `B̄(z, δ)` and agrees there with `F`, then
`|g z|` is bounded through the integral of `e^{|F|}` over any `S ⊇ B̄(z, δ)`. -/
theorem abs_le_of_lintegral {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g V) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall z δ ⊆ V) {S : Set ℂ} (hBS : closedBall z δ ⊆ S) {F : ℂ → ℝ}
    (hF : ∀ y ∈ closedBall z δ, F y = g y) {B : ℝ}
    (hI : ∫⁻ y in S, ENNReal.ofReal (Real.exp |F y|) ≤ ENNReal.ofReal (Real.exp B)) :
    |g z| ≤ B + Real.log (expNegInvGlue 1) - Real.log (δ ^ 2 * bumpMass) := by
  set lam : ℝ := if 0 ≤ g z then 1 else -1 with hlam
  have hlz : lam * g z = |g z| := by
    rw [hlam]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
  have hly : ∀ y, lam * g y ≤ |g y| := fun y => by
    rw [hlam]; split_ifs
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have h1 := ofReal_exp_mul_le_lintegral_of_harmonic hV hg hδ hB lam (subset_refl _)
  have h2 : ∫⁻ y in closedBall z δ, ENNReal.ofReal (Real.exp (lam * g y)) ≤
      ENNReal.ofReal (Real.exp B) := by
    refine le_trans ?_ ((lintegral_mono_set hBS).trans hI)
    refine setLIntegral_mono' measurableSet_closedBall fun y hy => ?_
    rw [hF y hy]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hly y))
  have e1 : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  have hm : 0 < δ ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  have hpos : 0 < expNegInvGlue 1 * Real.exp B := mul_pos e1 (Real.exp_pos _)
  have h3 : Real.exp |g z| * (δ ^ 2 * bumpMass) ≤ expNegInvGlue 1 * Real.exp B := by
    rw [← hlz]
    have h2' : ENNReal.ofReal (expNegInvGlue 1) *
        ∫⁻ y in closedBall z δ, ENNReal.ofReal (Real.exp (lam * g y)) ≤
        ENNReal.ofReal (expNegInvGlue 1) * ENNReal.ofReal (Real.exp B) := by gcongr
    have := h1.trans h2'
    rwa [← ENNReal.ofReal_mul e1.le, ENNReal.ofReal_le_ofReal_iff hpos.le] at this
  have h4 : Real.exp |g z| ≤ expNegInvGlue 1 * Real.exp B / (δ ^ 2 * bumpMass) := by
    rw [le_div_iff₀ hm]; exact h3
  have h5 := Real.log_le_log (Real.exp_pos _) h4
  rwa [Real.log_exp, Real.log_div hpos.ne' hm.ne', Real.log_mul e1.ne' (Real.exp_pos _).ne',
    Real.log_exp, add_comm (Real.log _) B] at h5

/-- The Gaussian bound `E e^{|s (X + c)|} ≤ 2 e^{|s c| + s² Var X / 2}`. -/
theorem lintegral_exp_abs_add_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hX0 : ∫ ω, X ω ∂P = 0)
    (c s : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp |s * (X ω + c)|) ∂P ≤
      2 * ENNReal.ofReal (Real.exp (|s * c| + s ^ 2 * Var[X; P] / 2)) := by
    have hXm : AEMeasurable X P := hX.aemeasurable
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp |s * (X ω + c)|) ≤
        ENNReal.ofReal (Real.exp |s * c|) * (ENNReal.ofReal (Real.exp (s * X ω)) +
          ENNReal.ofReal (Real.exp (-s * X ω))) := by
      intro ω
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |s * (X ω + c)| ≤ |s * c| + |s * X ω| := by
        rw [mul_add, add_comm (s * X ω)]; exact abs_add_le _ _
      have h2 : Real.exp |s * X ω| ≤ Real.exp (s * X ω) + Real.exp (-s * X ω) := by
        rcases abs_choice (s * X ω) with h | h
        · rw [h]; linarith [Real.exp_pos (-s * X ω)]
        · rw [h, neg_mul]; linarith [Real.exp_pos (s * X ω)]
      calc Real.exp |s * (X ω + c)| ≤ Real.exp (|s * c| + |s * X ω|) := Real.exp_le_exp.2 h1
        _ = Real.exp |s * c| * Real.exp |s * X ω| := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have hm1 : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (s * X ω))) P :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_id.const_mul s))).comp_aemeasurable hXm
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp |s * (X ω + c)|) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp |s * c|) * (ENNReal.ofReal (Real.exp (s * X ω)) +
          ENNReal.ofReal (Real.exp (-s * X ω))) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp |s * c|) *
          (ENNReal.ofReal (Real.exp (s ^ 2 * Var[X; P] / 2)) +
            ENNReal.ofReal (Real.exp (s ^ 2 * Var[X; P] / 2))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm1,
          lintegral_ofReal_exp_of_hasGaussianLaw hX hX0,
          lintegral_ofReal_exp_of_hasGaussianLaw hX hX0, neg_sq]
      _ = 2 * ENNReal.ofReal (Real.exp (|s * c| + s ^ 2 * Var[X; P] / 2)) := by
        rw [← two_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring

/-- **Conditional Jensen with a Gaussian moment.** If `X` is a centred Gaussian variable and `Y`
is a version of `E[X + c | G]`, then `E e^{|t Y|} ≤ 2 e^{|t c| + t² Var X / 2}`. -/
theorem lintegral_exp_abs_condExp_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {X Y : Ω → ℝ}
    (hX : HasGaussianLaw X P) (hX0 : ∫ ω, X ω ∂P = 0) (c t : ℝ)
    (hY : condExp G P (fun ω => X ω + c) =ᵐ[P] Y) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp |t * Y ω|) ∂P ≤
      2 * ENNReal.ofReal (Real.exp (|t * c| + t ^ 2 * Var[X; P] / 2)) := by
  have hXm : AEMeasurable X P := hX.aemeasurable
  have hL := lintegral_exp_abs_add_le (mΩ := mΩ) hX hX0 c
  have hint : ∀ s : ℝ, Integrable (fun ω => Real.exp |s * (X ω + c)|) P := by
    intro s
    refine ⟨(by fun_prop : Continuous fun v : ℝ => Real.exp |s * (v + c)|).comp_aestronglyMeasurable
      hXm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    exact (hL s).trans_lt (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top).lt_top
  have hfi : Integrable (fun ω => X ω + c) P := by
    refine (hint 1).mono' ((by fun_prop : Continuous fun v : ℝ => v + c).comp_aestronglyMeasurable
      hXm.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    rw [one_mul, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp |X ω + c|]
  have hcv : ConvexOn ℝ univ (fun v : ℝ => Real.exp |t * v|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 : |t * (a • x + b • y)| ≤ a • |t * x| + b • |t * y| := by
      simp only [smul_eq_mul]
      calc |t * (a * x + b * y)| = |a * (t * x) + b * (t * y)| := by ring_nf
        _ ≤ |a * (t * x)| + |b * (t * y)| := abs_add_le _ _
        _ = a * |t * x| + b * |t * y| := by
          simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc Real.exp |t * (a • x + b • y)| ≤ Real.exp (a • |t * x| + b • |t * y|) :=
          Real.exp_le_exp.2 h1
      _ ≤ a • Real.exp |t * x| + b • Real.exp |t * y| :=
          convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hcont : Continuous (fun v : ℝ => Real.exp |t * v|) := by fun_prop
  have hJ := hcv.map_condExp_le_univ hG hcont.lowerSemicontinuous hfi (hint t)
  have hnn : 0 ≤ᵐ[P] condExp G P ((fun v : ℝ => Real.exp |t * v|) ∘ fun ω => X ω + c) :=
    condExp_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp |t * Y ω|) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal
          (condExp G P ((fun v : ℝ => Real.exp |t * v|) ∘ fun ω => X ω + c) ω) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hJ, hY] with ω h1 h2
        rw [← h2]; exact ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal
          (∫ ω, condExp G P ((fun v : ℝ => Real.exp |t * v|) ∘ fun ω => X ω + c) ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal integrable_condExp hnn).symm
    _ = ENNReal.ofReal (∫ ω, Real.exp |t * (X ω + c)| ∂P) := by rw [integral_condExp hG]; rfl
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp |t * (X ω + c)|) ∂P :=
        ofReal_integral_eq_lintegral_ofReal (hint t)
          (Eventually.of_forall fun ω => (Real.exp_pos _).le)
    _ ≤ _ := hL t

/-- The point value `hvalue` agrees with any harmonic representative on an open set. -/
theorem hvalue_eq {U : Window} {T : Fld U} {A : Set ℂ} (hA : IsOpen A) (hAU : A ⊆ points U)
    {g : ℂ → ℝ} (hg : Harmonic A g) (hT : Represents T A g) {z : ℂ} (hz : z ∈ A) :
    hvalue T z = g z := by
  have hex : ∃ v, ∃ A' g', IsOpen A' ∧ z ∈ A' ∧ A' ⊆ points U ∧ Harmonic A' g' ∧
      Represents T A' g' ∧ g' z = v := ⟨g z, A, g, hA, hz, hAU, hg, hT, rfl⟩
  obtain ⟨A', g', hA', hz', hA'U, hg', hT', hv⟩ := Classical.epsilon_spec hex
  rw [hvalue, ← hv]
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 (hA.inter hA') z ⟨hz, hz'⟩
  have hδ : 0 < ε / 2 := half_pos hε
  have hBA : closedBall z (ε / 2) ⊆ A ∩ A' :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεA
  have hBU : closedBall z (ε / 2) ⊆ (U : Set ℂ) := hBA.trans (inter_subset_left.trans hAU)
  have hs : tsupport (bumpFun z (ε / 2)) ⊆ closedBall z (ε / 2) := tsupport_bumpFun_subset hδ
  have e1 := hT (bumpTest z hδ hBU) (hs.trans (hBA.trans inter_subset_left))
  have e2 := hT' (bumpTest z hδ hBU) (hs.trans (hBA.trans inter_subset_right))
  rw [coe_bumpTest, integral_mul_bumpFun_of_harmonic hA hg hδ
    (hBA.trans inter_subset_left)] at e1
  rw [coe_bumpTest, integral_mul_bumpFun_of_harmonic hA' hg' hδ
    (hBA.trans inter_subset_right)] at e2
  have hm : 0 < (ε / 2) ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  exact mul_right_cancel₀ hm.ne' (e2.symm.trans e1)

open Classical in
/-- The normalized bump pairing `y ↦ T(ρ_{y,δ}) / ∫ ρ_{y,δ}` on `Q`, extended by `0`. -/
def bumpField {U : Window} (Q : Set ℂ) {δ : ℝ} (hδ : 0 < δ) (hQ : cthickening δ Q ⊆ points U)
    (T : Fld U) (y : ℂ) : ℝ :=
  if hy : y ∈ Q then
    T (bumpTest y hδ ((closedBall_subset_cthickening hy δ).trans hQ)) / (δ ^ 2 * bumpMass)
  else 0

/-- On `Q`, at clearance `δ` inside a set where `T` is represented by a harmonic `g`, the bump
field is `g`. -/
theorem bumpField_eq {U : Window} {Q : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hQ : cthickening δ Q ⊆ points U) {T : Fld U} {A : Set ℂ} (hA : IsOpen A) {g : ℂ → ℝ}
    (hg : Harmonic A g) (hT : Represents T A g) {y : ℂ} (hy : y ∈ Q)
    (hyA : closedBall y δ ⊆ A) : bumpField Q hδ hQ T y = g y := by
  rw [bumpField, dif_pos hy,
    hT (bumpTest y hδ ((closedBall_subset_cthickening hy δ).trans hQ))
      ((tsupport_bumpFun_subset hδ).trans hyA), coe_bumpTest,
    integral_mul_bumpFun_of_harmonic hA hg hδ hyA]
  have : 0 < δ ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  have hb := bumpMass_pos.ne'
  field_simp

/-- The bump field of a measurable random distribution is jointly measurable. -/
theorem measurable_bumpField {U : Window} {Q : Set ℂ} (hQc : IsCompact Q) {δ : ℝ} (hδ : 0 < δ)
    (hQ : cthickening δ Q ⊆ points U) {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Fld U}
    (hT : Measurable T) : Measurable fun p : Ω × ℂ => bumpField Q hδ hQ (T p.1) p.2 := by
  classical
  let K : TopologicalSpace.Compacts ℂ := ⟨cthickening δ Q, hQc.cthickening⟩
  have hKU : (K : Set ℂ) ⊆ U := hQ
  have hid : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : ℂ => v / (δ : ℂ)) :=
    contDiff_id.div_const _
  have hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : ℂ => radProf 1 (v / δ)) :=
    (contDiff_radProf 1).comp hid
  have hρs : ∀ v : ℂ, δ < ‖v‖ → radProf 1 (v / δ) = 0 := fun v hv =>
    radProf_eq_zero zero_le_one (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, le_div_iff₀ hδ,
        one_mul]; exact hv.le)
  have hqK : ∀ y : Q, closedBall (y : ℂ) δ ⊆ K := fun y => closedBall_subset_cthickening y.2 δ
  let u : Q → Ω → ℝ := fun y ω =>
    T ω (bumpTest (y : ℂ) hδ ((hqK y).trans hKU)) / (δ ^ 2 * bumpMass)
  have hcont : ∀ ω, Continuous fun y : Q => u y ω := by
    intro ω
    have hc := ((T ω).comp (TestFunction.ofSupportedInCLM ℝ hKU)).continuous.comp
      (LQGMetric.MarkovWeyl2.continuous_transFam hρ hρs hqK continuous_subtype_val)
    refine (hc.div_const (δ ^ 2 * bumpMass)).congr fun y => ?_
    have e : TestFunction.ofSupportedInCLM ℝ hKU
        (LQGMetric.MarkovWeyl2.transFam hρ hρs hqK y) =
        bumpTest (y : ℂ) hδ ((hqK y).trans hKU) := TestFunction.ext fun w => rfl
    simp only [u, Function.comp_apply]
    exact congrArg (fun φ => T ω φ / (δ ^ 2 * bumpMass)) e
  have hmeas : ∀ y : Q, Measurable (u y) := fun y =>
    ((LQGMetric.measurable_distOn_apply _).comp hT).div_const _
  have hJ : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  have hsm : MeasurableSet (Prod.snd ⁻¹' Q : Set (Ω × ℂ)) :=
    measurable_snd hQc.isClosed.measurableSet
  have e : (fun p : Ω × ℂ => bumpField Q hδ hQ (T p.1) p.2) =
      fun p => if hp : p ∈ Prod.snd ⁻¹' Q then u ⟨p.2, hp⟩ p.1 else 0 := by
    funext p
    by_cases hp : p.2 ∈ Q
    · have hp' : p ∈ Prod.snd ⁻¹' Q := hp
      rw [dif_pos hp', bumpField, dif_pos hp]
    · have hp' : p ∉ Prod.snd ⁻¹' Q := hp
      rw [dif_neg hp', bumpField, dif_neg hp]
  rw [e]
  refine Measurable.dite (f := fun q : (Prod.snd ⁻¹' Q : Set (Ω × ℂ)) => u ⟨q.1.2, q.2⟩ q.1.1)
    ?_ measurable_const hsm
  exact hJ.comp ((Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe)).prodMk
    (measurable_fst.comp measurable_subtype_coe))

/-- **Exponential moment of the normalized conditional bump pairing.** -/
theorem lintegral_exp_bump_le {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {U : Window} {P : Measure Ω} {h M : Ω → Fld U} {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    (hP : GFF P h m) (hC : ConditionalField G P h M) {y : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall y δ ⊆ points U) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp |M ω (bumpTest y hδ hB) / (δ ^ 2 * bumpMass)|) ∂P ≤
      2 * ENNReal.ofReal (Real.exp (|m y| + zeroGFFTestCov U (bumpTest y hδ hB)
        (bumpTest y hδ hB) / (δ ^ 2 * bumpMass) ^ 2 / 2)) := by
  haveI := hP.1
  set ρ : Test U := bumpTest y hδ hB with hρ
  set a := δ ^ 2 * bumpMass with ha
  have ha0 : 0 < a := by have := bumpMass_pos; positivity
  have hX := hP.2.2.gaussian.hasGaussianLaw_eval ρ
  have hX0 := hP.2.2.centered ρ
  have hV : Var[fun ω => h ω ρ - ∫ z, m z * ρ z; P] = zeroGFFTestCov U ρ ρ := by
    rw [← covariance_self hX.aemeasurable]; exact hP.2.2.covariance_eq ρ ρ
  have hc : ∫ z, m z * ρ z = m y * a := by
    rw [hρ]
    show ∫ z, m z * bumpFun y δ z = m y * a
    exact integral_mul_bumpFun_of_harmonic (V := points U) U.isOpen hm hδ hB
  have hY : condExp G P (fun ω => (h ω ρ - ∫ z, m z * ρ z) + ∫ z, m z * ρ z) =ᵐ[P]
      fun ω => M ω ρ := by
    simp only [sub_add_cancel]; exact hC.2.2 ρ
  have key := lintegral_exp_abs_condExp_le (mΩ := mΩ) hC.1 hX hX0 (∫ z, m z * ρ z) a⁻¹ hY
  rw [hV, hc] at key
  have e1 : ∀ ω, |M ω ρ / a| = |a⁻¹ * M ω ρ| := fun ω => by rw [div_eq_inv_mul]
  have e2 : |a⁻¹ * (m y * a)| + a⁻¹ ^ 2 * zeroGFFTestCov U ρ ρ / 2 =
      |m y| + zeroGFFTestCov U ρ ρ / a ^ 2 / 2 := by
    rw [show a⁻¹ * (m y * a) = m y by field_simp]
    congr 1; field_simp
  simp_rw [e1]; rw [← e2]; exact key

/-- **The scale bound.** Under the hypotheses of 26.2 and a variance bound for the bumps of radius
`δₙ = δ₀ 2⁻ⁿ` centred near the compact `L`, almost surely, for all large `n`, `|hvalue (M x)|` is
at most `α + β n` on the points of `L` at distance more than `2 δₙ` from `K x`. -/
theorem ae_scale_bound {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {U : Window}
    {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ} {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    (hP : GFF P h m) (hC : ConditionalField G P h M)
    (hK : ∀ᵐ x ∂P, IsCompact (K x) ∧ K x ⊆ points U ∧ HarmonicDist (M x) (points U \ K x))
    {L : Set ℂ} (hL : IsCompact L) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hLU : cthickening (2 * δ₀) L ⊆ points U) {V₀ V₁ : ℝ}
    (hvar : ∀ n : ℕ, ∀ y ∈ cthickening δ₀ L, ∀ (hδ : 0 < δ₀ * (1 / 2) ^ n)
      (hB : closedBall y (δ₀ * (1 / 2) ^ n) ⊆ points U),
      zeroGFFTestCov U (bumpTest y hδ hB) (bumpTest y hδ hB) /
        ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass) ^ 2 ≤ V₀ + V₁ * n) :
    ∀ᵐ x ∂P, ∃ α β : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ L,
      (∀ w ∈ K x, 2 * (δ₀ * (1 / 2) ^ n) < dist z w) → |hvalue (M x) z| ≤ α + β * n := by
  haveI := hP.1
  have hQc : IsCompact (cthickening δ₀ L) := hL.cthickening
  have hδ : ∀ n : ℕ, 0 < δ₀ * (1 / 2 : ℝ) ^ n := fun n => by positivity
  have hδle : ∀ n : ℕ, δ₀ * (1 / 2 : ℝ) ^ n ≤ δ₀ := fun n =>
    mul_le_of_le_one_right hδ₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hQn : ∀ n : ℕ, cthickening (δ₀ * (1 / 2) ^ n) (cthickening δ₀ L) ⊆ points U := fun n =>
    (cthickening_cthickening_subset (hδ n).le hδ₀.le L).trans
      ((cthickening_mono (by linarith [hδle n]) L).trans hLU)
  have hQU : cthickening δ₀ L ⊆ points U := (cthickening_mono (by linarith) L).trans hLU
  obtain ⟨Bm, hBm⟩ := hQc.exists_bound_of_continuousOn
    ((fun y hy => (hm y (hQU hy)).1.continuousAt.continuousWithinAt) :
      ContinuousOn m (cthickening δ₀ L))
  have hMa : AEMeasurable M P := hC.2.1.1
  set F : ℕ → Ω × ℂ → ℝ := fun n p =>
    bumpField (cthickening δ₀ L) (hδ n) (hQn n) (hMa.mk M p.1) p.2 with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    measurable_bumpField hQc (hδ n) (hQn n) hMa.measurable_mk
  have hmom : ∀ n : ℕ, ∀ y ∈ cthickening δ₀ L,
      ∫⁻ ω, ENNReal.ofReal (Real.exp |F n (ω, y)|) ∂P ≤
        ENNReal.ofReal (Real.exp (V₁ / 2 * n + (Real.log 2 + Bm + V₀ / 2))) := by
    intro n y hy
    have hB : closedBall y (δ₀ * (1 / 2) ^ n) ⊆ points U :=
      (closedBall_subset_cthickening hy _).trans (hQn n)
    have e : (fun ω => ENNReal.ofReal (Real.exp |F n (ω, y)|)) =ᵐ[P]
        fun ω => ENNReal.ofReal (Real.exp |M ω (bumpTest y (hδ n) hB) /
          ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass)|) := by
      filter_upwards [hMa.ae_eq_mk] with ω hω
      simp only [hF, bumpField, dif_pos hy, hω]
    rw [lintegral_congr_ae e]
    refine (lintegral_exp_bump_le G hm hP hC (hδ n) hB).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show V₁ / 2 * n + (Real.log 2 + Bm + V₀ / 2) = Real.log 2 + (Bm + (V₀ + V₁ * n) / 2) by
      ring, Real.exp_add (Real.log 2), Real.exp_log (by norm_num)]
    have h1 : |m y| ≤ Bm := by simpa [Real.norm_eq_abs] using hBm y hy
    have h2 := hvar n y hy (hδ n) hB
    have h3 := Real.exp_le_exp.2 (show |m y| + zeroGFFTestCov U (bumpTest y (hδ n) hB)
      (bumpTest y (hδ n) hB) / ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass) ^ 2 / 2 ≤
        Bm + (V₀ + V₁ * n) / 2 by linarith)
    linarith
  have hBC := ae_eventually_lintegral_lt hFm (S := fun _ => cthickening δ₀ L)
    (hQc.measure_lt_top.ne) (fun _ => le_rfl) hmom
  filter_upwards [hBC, hK, hMa.ae_eq_mk] with x hx hKx hMx
  obtain ⟨hKc, -, g, hg, hrep⟩ := hKx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  have hV : IsOpen (points U \ K x) := U.isOpen.sdiff hKc.isClosed
  refine ⟨(Real.log 2 + Bm + V₀ / 2) + Real.log (expNegInvGlue 1) - 2 * Real.log δ₀ -
    Real.log bumpMass, V₁ / 2 + 1 - 2 * Real.log (1 / 2), N, fun n hn z hz hzK => ?_⟩
  have hball : ∀ y ∈ closedBall z (2 * (δ₀ * (1 / 2) ^ n)), y ∈ points U \ K x := by
    intro y hy
    refine ⟨hLU ((closedBall_subset_cthickening hz _ |>.trans
      (cthickening_mono (by linarith [hδle n]) L)) hy), fun hyK => ?_⟩
    have := hzK y hyK
    rw [mem_closedBall, dist_comm] at hy
    linarith
  have hBV : closedBall z (δ₀ * (1 / 2) ^ n) ⊆ points U \ K x := fun y hy =>
    hball y (closedBall_subset_closedBall (by linarith [hδ n]) hy)
  have hBQ : closedBall z (δ₀ * (1 / 2) ^ n) ⊆ cthickening δ₀ L :=
    (closedBall_subset_cthickening hz _).trans (cthickening_mono (hδle n) L)
  have hFg : ∀ y ∈ closedBall z (δ₀ * (1 / 2) ^ n), F n (x, y) = g y := by
    intro y hy
    simp only [hF]
    rw [← hMx]
    refine bumpField_eq (hδ n) (hQn n) hV hg hrep (hBQ hy) fun w hw => hball w ?_
    rw [mem_closedBall] at hy hw ⊢
    linarith [dist_triangle w y z]
  have hb := abs_le_of_lintegral hV hg (hδ n) hBV hBQ (F := fun y => F n (x, y)) hFg
    (hN n hn).le
  have hlog : Real.log ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass) =
      2 * Real.log δ₀ + 2 * n * Real.log (1 / 2) + Real.log bumpMass := by
    rw [Real.log_mul (by positivity) bumpMass_pos.ne', Real.log_pow,
      Real.log_mul hδ₀.ne' (by positivity), Real.log_pow]
    push_cast; ring
  rw [hvalue_eq hV diff_subset hg hrep (hball z (mem_closedBall_self (by linarith [hδ n])))]
  linarith

end IGBlueprint.Lib.N26_2
