import MoT.S03F3F

/-!
# F3, part H: tests which read off one mode

`Sys.probe`: for a mode `j` (or `none`, the radial part) and a bump `g` there are tests `f k` which tend
boundedly to a function whose pairing with `X(log |z|) e_i(arg z)` is `J X g` for `i = j`, zero otherwise.
`exists_bumps`: countably many `g` suffice to determine a path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S03F3
open S03F1

theorem mul_le1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (one_mul 1).le

/-! ## Radial bumps -/

/-- Smooth functions of the radius with compact support in `(0, ∞)`. -/
structure Gb (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  bd : ∀ r, |g r| ≤ 1
  supp : ∃ α β : ℝ, 0 < α ∧ ∀ r, r ∉ Icc α β → g r = 0

/-- `∫ X(log r) g(r) r dr`. -/
def J (X : C(ℝ, ℝ)) (g : ℝ → ℝ) : ℝ := ∫ r, r * (X (Real.log r) * g r) ∂radM

theorem J_int (X : C(ℝ, ℝ)) {g : ℝ → ℝ} (hg : Gb g) :
    Integrable (fun r => r * (X (Real.log r) * g r)) radM := by
  obtain ⟨α, β, hα, h0⟩ := hg.supp
  have h1 : IntegrableOn (fun r => r * (X (Real.log r) * g r)) (Icc α β) := by
    refine ContinuousOn.integrableOn_Icc (continuousOn_id.mul (ContinuousOn.mul
      (X.continuous.comp_continuousOn (Real.continuousOn_log.mono fun r hr => ?_)) hg.smooth.continuous.continuousOn))
    exact (hα.trans_le hr.1).ne'
  have h2 : Integrable fun r => r * (X (Real.log r) * g r) := by
    refine (integrableOn_iff_integrable_of_support_subset fun r hr => ?_).1 h1
    by_contra h
    exact hr (by simp [h0 r h])
  exact h2.integrableOn

theorem J_sub (X Y : C(ℝ, ℝ)) {g : ℝ → ℝ} (hg : Gb g) : J (X - Y) g = J X g - J Y g := by
  unfold J
  rw [← integral_sub (J_int X hg) (J_int Y hg)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [ContinuousMap.sub_apply]; ring

/-- The bump at `q` of radius `1/(n+1)`. -/
def bmp (q : ℝ) (n : ℕ) : ContDiffBump q :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

theorem bmp_gb {q : ℝ} {n : ℕ} (h : 1 / ((n : ℝ) + 1) < q) : Gb (bmp q n) where
  smooth := (bmp q n).contDiff
  bd r := by rw [abs_of_nonneg (bmp q n).nonneg]; exact (bmp q n).le_one
  supp := by
    refine ⟨q - 1 / ((n : ℝ) + 1), q + 1 / ((n : ℝ) + 1), by linarith, fun r hr => ?_⟩
    refine (bmp q n).zero_of_le_dist ?_
    show 1 / ((n : ℝ) + 1) ≤ dist r q
    rw [Real.dist_eq]
    by_contra h'
    have := abs_lt.1 (not_le.1 h')
    exact hr ⟨by linarith [this.1], by linarith [this.2]⟩

theorem exists_bumps : ∃ (I : Type) (_ : Countable I) (G : I → ℝ → ℝ), (∀ i, Gb (G i)) ∧
    ∀ X Y : C(ℝ, ℝ), (∀ i, J X (G i) = J Y (G i)) → X = Y := by
  refine ⟨{p : ℚ × ℕ // 1 / ((p.2 : ℝ) + 1) < p.1}, inferInstance, fun p => bmp p.1.1 p.1.2, fun p => bmp_gb p.2, ?_⟩
  intro X Y h
  set D := X - Y with hD
  suffices hz : D = 0 by rwa [hD, sub_eq_zero] at hz
  ext t
  by_contra hne
  have hne : D t ≠ 0 := hne
  have hc : ContinuousAt (fun r => D (Real.log r) * D t) (Real.exp t) :=
    (D.continuous.continuousAt.comp (Real.continuousAt_log (Real.exp_pos t).ne')).mul continuousAt_const
  have hp : ∀ᶠ r in 𝓝 (Real.exp t), 0 < r ∧ 0 < D (Real.log r) * D t := by
    refine (eventually_gt_nhds (Real.exp_pos t)).and (hc.eventually_const_lt ?_)
    show 0 < D (Real.log (Real.exp t)) * D t
    rw [Real.log_exp]; exact mul_self_pos.2 hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 4 by positivity)
  have hn0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hhalf : 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) / 2 := by field_simp
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Real.exp t - 1 / ((n : ℝ) + 1) / 2 < Real.exp t by linarith)
  have hin : ∀ r : ℝ, |r - q| ≤ 1 / ((n : ℝ) + 1) → 0 < r ∧ 0 < D (Real.log r) * D t := fun r hr => by
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    have := abs_le.1 hr
    constructor <;> linarith [this.1, this.2]
  have hq : 1 / ((n : ℝ) + 1) < q := by
    have := (hin (q - 1 / ((n : ℝ) + 1)) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hn0])).1
    linarith
  have hg := bmp_gb hq
  have h0 : J D (bmp q n) = 0 := by
    rw [hD, J_sub _ _ hg, sub_eq_zero]; exact h ⟨(q, n), hq⟩
  have hI := (J_int D hg).mul_const (D t)
  have h1 : ∫ r, r * (D (Real.log r) * bmp q n r) * D t ∂radM = 0 := by
    rw [integral_mul_const]; show J D (bmp q n) * D t = 0; rw [h0, zero_mul]
  have hnn : ∀ r, 0 ≤ r * (D (Real.log r) * bmp q n r) * D t := by
    intro r
    by_cases hr : |r - q| ≤ 1 / ((n : ℝ) + 1)
    · have := hin r hr
      have e : r * (D (Real.log r) * bmp q n r) * D t = r * (D (Real.log r) * D t) * bmp q n r := by ring
      rw [e]; exact mul_nonneg (mul_nonneg this.1.le this.2.le) (bmp (q : ℝ) n).nonneg
    · have : bmp (q : ℝ) n r = 0 := (bmp (q : ℝ) n).zero_of_le_dist (by rw [Real.dist_eq]; exact (not_le.1 hr).le)
      rw [this]; simp
  have h2 := (integral_pos_iff_support_of_nonneg hnn hI).2 ?_
  · exact h2.ne' h1
  · have hs : Metric.ball (q : ℝ) (1 / (2 * ((n : ℝ) + 1))) ⊆
        (Function.support fun r => r * (D (Real.log r) * bmp q n r) * D t) ∩ Ioi 0 := by
      intro r hr
      rw [mem_ball_iff_norm, Real.norm_eq_abs] at hr
      have h3 := hin r (by rw [hhalf] at hr; linarith)
      have h4 : bmp (q : ℝ) n r = 1 := (bmp (q : ℝ) n).one_of_mem_closedBall
        (by rw [mem_closedBall_iff_norm, Real.norm_eq_abs]; exact hr.le)
      refine ⟨?_, h3.1⟩
      show r * (D (Real.log r) * bmp q n r) * D t ≠ 0
      rw [h4, mul_one, mul_assoc]; exact (mul_pos h3.1 h3.2).ne'
    refine lt_of_lt_of_le ?_ (Measure.le_restrict_apply _ _)
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [Real.volume_ball]; exact ENNReal.ofReal_pos.2 (by positivity)

/-! ## The angular part -/

/-- `ang (e i)` for a mode, `1` for the radial part. -/
def eo {ι : Type} (e : ι → ℕ × Bool) (j : Option ι) (y : ℝ) : ℝ := j.elim 1 fun i => ang (e i) y

section
variable {ι : Type} {e : ι → ℕ × Bool}

theorem measurable_eo (j : Option ι) : Measurable (eo e j) := by
  cases j
  · exact measurable_const
  · exact measurable_ang _

theorem abs_eo_le (j : Option ι) (y : ℝ) : |eo e j y| ≤ 1 := by
  cases j
  · simp [eo]
  · exact abs_ang_le _ _

theorem ang_eq {z : ℂ} (hz : z ≠ 0) (i : ℕ × Bool) : ang i z.arg =
    if i.2 then ((z * ((‖z‖⁻¹ : ℝ) : ℂ)) ^ (i.1 + 1)).re else ((z * ((‖z‖⁻¹ : ℝ) : ℂ)) ^ (i.1 + 1)).im := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have h : (z * ((‖z‖⁻¹ : ℝ) : ℂ)) ^ (i.1 + 1) = Complex.exp ((((i.1 : ℝ) + 1) * z.arg : ℝ) * Complex.I) := by
    have h1 : z * ((‖z‖⁻¹ : ℝ) : ℂ) = Complex.exp (z.arg * Complex.I) := by
      conv_lhs => enter [1]; rw [polar_eq z]
      push_cast; field_simp
    rw [h1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; rfl

theorem contDiffAt_ang {z : ℂ} (hz : z ≠ 0) (i : ℕ × Bool) : ContDiffAt ℝ ∞ (fun z : ℂ => ang i z.arg) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (z * ((‖z‖⁻¹ : ℝ) : ℂ)) ^ (i.1 + 1)) z :=
    (contDiffAt_id.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)))).pow _
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => if i.2 then ((z * ((‖z‖⁻¹ : ℝ) : ℂ)) ^ (i.1 + 1)).re
      else ((z * ((‖z‖⁻¹ : ℝ) : ℂ)) ^ (i.1 + 1)).im) z := by
    split_ifs
    · exact Complex.reCLM.contDiff.contDiffAt.comp z h1
    · exact Complex.imCLM.contDiff.contDiffAt.comp z h1
  exact h2.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_ne.mem_nhds hz) fun w hw => ang_eq hw i)

theorem contDiff_probe {g : ℝ → ℝ} (hg : Gb g) (j : Option ι) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ fun z : ℂ => g ‖z‖ * eo e j z.arg * χ z := by
  obtain ⟨α, β, hα, h0⟩ := hg.supp
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : ‖z‖ < α
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    rw [h0 _ fun h => absurd h.1 (not_le.2 hw), zero_mul, zero_mul]
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (hα.trans_le (not_lt.1 hz))
    refine ((hg.smooth.contDiffAt.comp z (contDiffAt_norm ℝ hz0)).mul ?_).mul hχ.contDiffAt
    cases j
    · exact contDiffAt_const
    · exact contDiffAt_ang hz0 _

end

theorem mk_test {U : Window} {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hF : ∃ F ⊆ points U, IsClosed F ∧ ∀ z ∉ F, f z = 0) {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → f z = 0) :
    ∃ φ : Test U, ∀ z, φ z = f z := by
  obtain ⟨F, hFU, hFc, hF0⟩ := hF
  have h1 : tsupport f ⊆ F := closure_minimal (fun z hz => by_contra fun h => hz (hF0 z h)) hFc
  have h2 : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz =>
    hR z (by simpa using hz : R < ‖z‖).le
  exact ⟨⟨f, hf, h2, h1.trans hFU⟩, fun z => rfl⟩

/-! ## The probes -/

theorem polar_prod {U : Window} {A : Set ℝ} (mA : MeasurableSet A) (hA : A ⊆ Ioo (-π) π)
    (hU : ∀ r y, 0 < r → y ∈ Ioo (-π) π → (pt r y ∈ points U ↔ y ∈ A)) {X : C(ℝ, ℝ)} {R : ℝ}
    (hX : IntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (Metric.ball 0 R)) {g u : ℝ → ℝ} (_mu : Measurable u)
    (hb : Bdf U 1 R fun z => g ‖z‖ * u z.arg * (points U).indicator 1 z) :
    ∫ z, X (Real.log ‖z‖) * (g ‖z‖ * u z.arg * (points U).indicator 1 z) = J X g * ∫ y in A, u y := by
  have mF : Measurable fun z : ℂ => X (Real.log ‖z‖) * (g ‖z‖ * u z.arg * (points U).indicator 1 z) :=
    (measurable_path X).mul hb.meas
  rw [polar_int mF (hb.integrable_mul hX)]
  unfold J
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_rad] with r hr
  have e1 : ∫ y, X (Real.log ‖pt r y‖) * (g ‖pt r y‖ * u (pt r y).arg * (points U).indicator 1 (pt r y)) ∂angM =
      ∫ y, X (Real.log r) * g r * A.indicator u y ∂angM := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ang] with y hy
    rw [norm_pt hr.le, arg_pt hr hy]
    by_cases h : y ∈ A
    · rw [indicator_of_mem h, indicator_of_mem ((hU r y hr hy).2 h)]; simp; ring
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hU r y hr hy).1 h')]; ring
  rw [e1, integral_const_mul, integral_indicator mA, Measure.restrict_restrict mA, inter_eq_left.2 hA]
  ring

variable {ι : Type} {e : ι → ℕ × Bool} {v : ℝ} {U : Window} {K : ℂ → ℂ → ℝ}

theorem Sys.probe (S : Sys e v U K) (j : Option ι) {g : ℝ → ℝ} (hg : Gb g) :
    ∃ (κ : ℝ) (R : ℕ) (f0 : ℂ → ℝ) (f : ℕ → Test U), κ ≠ 0 ∧ Bdf U 1 R f0 ∧ (∀ k, Bdf U 1 R (f k)) ∧
      (∀ z, Tendsto (fun k => f k z) atTop (𝓝 (f0 z))) ∧
      ∀ X : C(ℝ, ℝ), IntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (Metric.ball 0 R) →
        (∀ i, cf e f0 i X = if j = some i then κ * J X g else 0) ∧
        ∫ z, X (Real.log ‖z‖) * f0 z = if j = none then κ * J X g else 0 := by
  obtain ⟨A, κ, mA, hA, hA0, hκ, hU, ho, ho0⟩ := S.arc
  obtain ⟨χ, hχs, hχ1, hχ0, hχl⟩ := S.cut
  obtain ⟨α, β, hα, h0⟩ := hg.supp
  obtain ⟨R, hR⟩ := exists_nat_gt (max β 0)
  have hR0 : (0 : ℝ) < R := (le_max_right _ _).trans_lt hR
  have hgR : ∀ z : ℂ, (R : ℝ) ≤ ‖z‖ → g ‖z‖ = 0 := fun z hz =>
    h0 _ fun h => absurd h.2 (not_le.2 (((le_max_left β 0).trans_lt hR).trans_le hz))
  have mU : MeasurableSet (points U) := U.isOpen.measurableSet
  have m1 : Measurable fun z : ℂ => g ‖z‖ := hg.smooth.continuous.measurable.comp measurable_norm
  have bd : ∀ (u : ℝ → ℝ), Measurable u → (∀ y, |u y| ≤ 1) →
      Bdf U 1 R fun z => g ‖z‖ * u z.arg * (points U).indicator 1 z := fun u mu hu => by
    refine ⟨(m1.mul (mu.comp Complex.measurable_arg)).mul (measurable_one.indicator mU), hR0, fun z => ?_,
      fun z hz => by rw [hgR z hz, zero_mul, zero_mul], fun z hz => by rw [indicator_of_notMem hz, mul_zero]⟩
    have h2 : |(points U).indicator (1 : ℂ → ℝ) z| ≤ 1 := by
      by_cases h : z ∈ points U
      · rw [indicator_of_mem h]; simp
      · rw [indicator_of_notMem h]; simp
    exact mul_le1 (mul_le1 (hg.bd _) (hu _)) h2
  have hz : ∀ k (z : ℂ), z ∉ points U → χ k z = 0 := fun k z hz => by
    obtain ⟨F, hF, -, hF0⟩ := hχ0 k
    exact hF0 z fun h => hz (hF h)
  have ht : ∀ k, ∃ φ : Test U, ∀ z, φ z = g ‖z‖ * eo e j z.arg * χ k z := fun k => by
    refine mk_test (contDiff_probe hg j (hχs k)) ?_ (R := R) fun z hz => by rw [hgR z hz, zero_mul, zero_mul]
    obtain ⟨F, hF, hFc, hF0⟩ := hχ0 k
    exact ⟨F, hF, hFc, fun z hz => by rw [hF0 z hz, mul_zero]⟩
  choose f hf using ht
  refine ⟨if j = none then (volume A).toReal else κ, R,
    fun z => g ‖z‖ * eo e j z.arg * (points U).indicator 1 z, f, ?_, bd _ (measurable_eo j) (abs_eo_le j), fun k => ?_,
    fun z => ?_, fun X hX => ⟨fun i => ?_, ?_⟩⟩
  · split_ifs
    · exact (ENNReal.toReal_pos hA0 (measure_ne_top_of_subset hA (by simp))).ne'
    · exact hκ.ne'
  · refine ⟨(f k).continuous.measurable, hR0, fun z => ?_, fun z hz => by rw [hf, hgR z hz, zero_mul, zero_mul],
      fun z h => by rw [hf, hz k z h, mul_zero]⟩
    rw [hf]
    exact mul_le1 (mul_le1 (hg.bd _) (abs_eo_le j _)) (hχ1 k z)
  · simp only [hf]
    refine tendsto_const_nhds.mul ?_
    by_cases h : z ∈ points U
    · rw [indicator_of_mem h]; exact hχl z h
    · rw [indicator_of_notMem h]; simp only [hz _ z h]; exact tendsto_const_nhds
  · have mu : Measurable fun y => ang (e i) y * eo e j y := (measurable_ang _).mul (measurable_eo j)
    have hu : ∀ y, |ang (e i) y * eo e j y| ≤ 1 := fun y =>
      mul_le1 (abs_ang_le _ _) (abs_eo_le j _)
    have h := polar_prod mA hA hU hX mu (bd _ mu hu)
    have e1 : cf e (fun z => g ‖z‖ * eo e j z.arg * (points U).indicator 1 z) i X =
        ∫ z, X (Real.log ‖z‖) * (g ‖z‖ * (ang (e i) z.arg * eo e j z.arg) * (points U).indicator 1 z) := by
      unfold cf; congr 1; funext z; ring
    rw [e1, h]
    cases j with
    | none =>
      have : ∫ y in A, ang (e i) y * eo e none y = 0 := by simpa [eo] using ho0 i
      rw [this]; simp
    | some j =>
      have : ∫ y in A, ang (e i) y * eo e (some j) y = if i = j then κ else 0 := ho i j
      rw [this]
      by_cases hij : i = j
      · subst hij; simp [mul_comm]
      · have : ¬ j = i := fun h => hij h.symm
        simp [hij, this]
  · have h := polar_prod mA hA hU hX (measurable_eo (e := e) j) (bd _ (measurable_eo j) (abs_eo_le j))
    rw [h]
    cases j with
    | none => simp [eo, Measure.real, mul_comm]
    | some j =>
      have : ∫ y in A, eo e (some j) y = 0 := ho0 j
      rw [this]; simp

end MoT.S03F3
