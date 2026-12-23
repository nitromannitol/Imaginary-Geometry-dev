import IGBlueprint.Lib.N46_1SampleMeas
import IGBlueprint.Lib.N46_1SlitMeas
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.BankTest
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N15_6R

/-!
# The regular mark of a random arm is measurable

`measurable_bankMark`: the real bank reading of a random curve in a random plane field.
`aemeasurable_mark`: the whole regular mark (clock samples and bank readings) of a random arm with
a.s. continuous path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (slit_spec contAt_value pt_mem_closure)
open QuantumZipper (H)

local notation "I" => unitInterval

/-- A function which is `deriv`able on an open set, measurably in a parameter, has a measurable
derivative there. -/
private theorem measurable_deriv_on {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hd : ∀ ω, ∀ z ∈ U, DifferentiableAt ℂ (F ω) z)
    (hm : ∀ z ∈ U, Measurable fun ω => F ω z) :
    ∀ z ∈ U, Measurable fun ω => deriv (F ω) z := by
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
  set t : ℕ → ℂ := fun n => ((ε / (n + 2) : ℝ) : ℂ) with ht
  have htpos : ∀ n : ℕ, 0 < ε / (n + 2) := fun n => by positivity
  have htn : ∀ n, ‖t n‖ < ε := by
    intro n
    rw [ht, Complex.norm_real, Real.norm_of_nonneg (htpos n).le, div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  have hmem : ∀ n, z + t n ∈ U := fun n => hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact htn n)
  have ht0 : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => ε / (n + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      exact h2
    · exact Complex.ofReal_ne_zero.2 (htpos n).ne'
  refine measurable_of_tendsto_metrizable (f := fun n ω => (t n)⁻¹ • (F ω (z + t n) - F ω z))
    (fun n => by simpa only [smul_eq_mul, Pi.sub_apply] using
      ((hm _ (hmem n)).sub (hm z hz)).const_mul ((t n)⁻¹)) (tendsto_pi_nhds.2 fun ω => ?_)
  exact (hasDerivAt_iff_tendsto_slope_zero.1 (hd ω z hz).hasDerivAt).comp ht0

private theorem isOpen_halfDisk' (r : ℝ) : IsOpen (halfDisk r) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

/-- A random field pulled back along a random chart is measurable. -/
private theorem measurable_pull_sample {Ω : Type} [MeasurableSpace Ω] {V : Window}
    (f : Ω → ℂ → ℂ) (g : Ω → ℂ → ℝ) {h : Ω → PlaneField} (hh : Measurable h)
    (hf : ∀ ω, DifferentiableOn ℂ (f ω) (points V)) (hi : ∀ ω, InjOn (f ω) (points V))
    (hfm : ∀ z ∈ points V, Measurable fun ω => f ω z)
    (hg : ∀ ω, ContinuousOn (g ω) (points V)) (hgm : ∀ z ∈ points V, Measurable fun ω => g ω z) :
    Measurable fun ω => pullAdd V (f ω) (g ω) (h ω) :=
  (N21_2Fin.measurable_pullAdd_chartFamily (U := (⊤ : Window)) (V := V) f g hf hi
    (fun _ _ _ => trivial) hfm hg hgm).comp (hh.prodMk measurable_id)

set_option maxHeartbeats 3200000 in
/-- The bank reading of a curve all of whose side conditions hold. -/
private theorem measurable_bankMark_good {Ω : Type} [MeasurableSpace Ω] {c : Ω → Curve}
    (hc : Measurable c) {h : Ω → PlaneField} (hh : Measurable h) (p : Seed) (x r : ℚ)
    (hs : ∀ ω, (c ω).Simple) (hp : ∀ ω, pole ∉ (c ω).trace) (hr : 0 < r ∧ r < |x|)
    (hK : ∀ ω, ∀ z ∈ closure (halfDisk r), (c ω).slitChart (pt (z + ((x : ℝ) : ℂ))) ≠ pole)
    (hinj : ∀ ω, InjOn (Complex.exp ∘ fun z => localCoord (c ω).slitChart (z + ((x : ℝ) : ℂ)))
      (closure (halfDisk r))) :
    Measurable fun ω => (c ω).bankMark p (h ω) x r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
  set f : Ω → ℂ → ℂ := fun ω z => localCoord (c ω).slitChart (z + ((x : ℝ) : ℂ)) with hf
  set U : Set ℂ := halfDisk r with hU
  have hUo : IsOpen U := isOpen_halfDisk' _
  have hUc : Convex ℝ U := (convex_halfSpace_im_gt (0 : ℝ)).inter (convex_ball _ _)
  have hUK : U ⊆ closure U := subset_closure
  set a : ℂ := (r : ℝ) / 2 * Complex.I with ha
  have haU : a ∈ U := by
    have e : a = (((r : ℝ) / 2 : ℝ) : ℂ) * Complex.I := by rw [ha]; push_cast; ring
    refine ⟨?_, ?_⟩
    · show 0 < a.im
      rw [e, Complex.mul_I_im, Complex.ofReal_re]
      linarith
    · rw [mem_ball_zero_iff, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
  have hext := fun ω => (slit_spec (hs ω) (hp ω)).1
  have hfm : ∀ w : ℂ, 0 ≤ w.im → Measurable fun ω => f ω w := by
    intro w hw
    have h1 : Measurable fun ω => (c ω).slitChart (pt (w + ((x : ℝ) : ℂ))) :=
      measurable_slitChart hc hs hp (by simpa using hw)
    exact N1_1.measurable_value.comp h1
  have hfd : ∀ ω, ∀ z ∈ U, DifferentiableAt ℂ (f ω) z := by
    intro ω z hz
    have hw : z + ((x : ℝ) : ℂ) ∈ H := by
      show 0 < (z + ((x : ℝ) : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hz.1
    have h1 : DifferentiableAt ℂ (localCoord (c ω).slitChart) (z + ((x : ℝ) : ℂ)) :=
      (hext ω).1.2.2.2.2 _ (mem_image_of_mem pt hw) (hK ω z (hUK hz))
    have h2 : DifferentiableAt ℂ (fun w : ℂ => localCoord (c ω).slitChart (w + ((x : ℝ) : ℂ))) z :=
      DifferentiableAt.comp (f := fun w : ℂ => w + ((x : ℝ) : ℂ)) z h1
        (differentiableAt_id.add_const _)
    exact h2
  have hfinj : ∀ ω, InjOn (f ω) U := by
    intro ω z hz w hw e
    exact hinj ω (hUK hz) (hUK hw) (congrArg Complex.exp e)
  have hF1 : ∀ ω, DifferentiableOn ℂ (f ω) U := fun ω z hz =>
    (hfd ω z hz).differentiableWithinAt
  have hF2 : ∀ ω, DifferentiableOn ℂ (deriv (f ω)) U := fun ω => (hF1 ω).deriv hUo
  have hd2 : ∀ ω, ∀ z ∈ U, DifferentiableAt ℂ (deriv (f ω)) z := fun ω z hz =>
    (hF2 ω).differentiableAt (hUo.mem_nhds hz)
  have hF3 : ∀ ω, DifferentiableOn ℂ (deriv (deriv (f ω))) U := fun ω => (hF2 ω).deriv hUo
  have hne : ∀ ω, ∀ z ∈ U, deriv (f ω) z ≠ 0 := by
    intro ω z hz h0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo z hz
    have hmaps : ∀ w ∈ ball (0 : ℂ) 1, z + (ε : ℂ) * w ∈ U := by
      intro w hw
      refine hball ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε.le]
      exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hw)
    have hD : ∀ w ∈ ball (0 : ℂ) 1,
        HasDerivAt (fun w => f ω (z + (ε : ℂ) * w)) (deriv (f ω) (z + (ε : ℂ) * w) * ε) w := by
      intro w hw
      have h1 : HasDerivAt (fun w : ℂ => z + (ε : ℂ) * w) (ε : ℂ) w := by
        simpa using ((hasDerivAt_id w).const_mul (ε : ℂ)).const_add z
      exact HasDerivAt.comp w (hfd ω _ (hmaps w hw)).hasDerivAt h1
    have h0m : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    refine Koebe.deriv_ne_zero (g := fun w => f ω (z + (ε : ℂ) * w))
      (fun w hw => (hD w hw).differentiableAt.differentiableWithinAt) ?_ h0m ?_
    · intro v hv w hw e
      have := hfinj ω (hmaps v hv) (hmaps w hw) e
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') (add_left_cancel this)
    · rw [(hD 0 h0m).deriv, mul_zero, add_zero, h0, zero_mul]
  -- the lifted argument by integration along segments
  set q : Ω → ℂ → ℂ := fun ω w => deriv (deriv (f ω)) w / deriv (f ω) w with hq
  have hqc : ∀ ω, ContinuousOn (q ω) U := fun ω =>
    (hF3 ω).continuousOn.div (hF2 ω).continuousOn (hne ω)
  set line : ℂ → ℝ → ℂ := fun z t => a + (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) * (z - a)
    with hline
  have hlineU : ∀ z ∈ U, ∀ t, line z t ∈ U := by
    intro z hz t
    have h1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
    have := hUc.add_smul_sub_mem haU hz h1
    rwa [Complex.real_smul] at this
  have hlineeq : ∀ z : ℂ, ∀ t ∈ Icc (0 : ℝ) 1, line z t = a + (t : ℂ) * (z - a) := by
    intro z t ht
    simp only [hline, projIcc_of_mem zero_le_one ht]
  have hlinec : ∀ z : ℂ, Continuous (line z) := fun z =>
    continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_projIcc)).mul continuous_const)
  set G : Ω → ℂ → ℝ → ℂ := fun ω z t => q ω (line z t) * (z - a) with hG
  have hGc : ∀ ω, ∀ z ∈ U, Continuous (G ω z) := fun ω z hz =>
    ((hqc ω).comp_continuous (hlinec z) (hlineU z hz)).mul continuous_const
  set α' : Ω → ℂ → ℝ := fun ω z => (deriv (f ω) a).arg + (∫ t in (0 : ℝ)..1, G ω z t).im with hα'
  have hα'a : ∀ ω, α' ω a = (deriv (f ω) a).arg := by
    intro ω
    have : G ω a = fun _ => 0 := by
      funext t
      simp only [hG, sub_self, mul_zero]
    simp only [hα', this, intervalIntegral.integral_zero, Complex.zero_im, add_zero]
  have hα'c : ∀ ω, ContinuousOn (α' ω) U := by
    intro ω
    rw [continuousOn_iff_continuous_domRestrict]
    have hGu : Continuous (Function.uncurry fun (z : U) (t : ℝ) => G ω z t) := by
      have h1 : Continuous fun y : U × ℝ => line y.1 y.2 :=
        continuous_const.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
          (continuous_projIcc.comp continuous_snd))).mul
          ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
      exact ((hqc ω).comp_continuous h1 fun y => hlineU _ y.1.2 _).mul
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const)
    exact continuous_const.add (Complex.continuous_im.comp
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGu 0 1))
  have hlift : ∀ ω, Lift U (f ω) (α' ω) := by
    intro ω
    refine ⟨hα'c ω, fun z hz => ?_⟩
    set L : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, G ω z s with hL
    set g : ℝ → ℂ := fun t => deriv (f ω) (a + (t : ℂ) * (z - a)) * Complex.exp (-L t) with hg
    have hg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have hw : a + (t : ℂ) * (z - a) ∈ U := hlineeq z t ht ▸ hlineU z hz t
      have h1 : HasDerivAt (fun s : ℝ => a + (s : ℂ) * (z - a)) (z - a) t := by
        simpa using (((hasDerivAt_id t).ofReal_comp).mul_const (z - a)).const_add a
      have h2 : HasDerivAt (fun s : ℝ => deriv (f ω) (a + (s : ℂ) * (z - a)))
          (deriv (deriv (f ω)) (a + (t : ℂ) * (z - a)) * (z - a)) t :=
        HasDerivAt.comp (h₂ := deriv (f ω)) t (hd2 ω _ hw).hasDerivAt h1
      have h3 : HasDerivAt L (G ω z t) t :=
        ((hGc ω z hz).integral_hasStrictDerivAt 0 t).hasDerivAt
      have h4 := h2.mul h3.neg.cexp
      refine h4.congr_deriv ?_
      have e : G ω z t = q ω (a + (t : ℂ) * (z - a)) * (z - a) := by
        simp only [hG, hlineeq z t ht]
      simp only [Pi.neg_apply]
      rw [e, hq]
      field_simp [hne ω _ hw]
      ring
    have hconst : g 1 = g 0 := by
      refine constant_of_has_deriv_right_zero (a := 0) (b := 1)
        (fun t ht => (hg' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
    have h0 : L 0 = 0 := intervalIntegral.integral_same
    have hz1 : deriv (f ω) z = deriv (f ω) a * Complex.exp (L 1) := by
      have e : deriv (f ω) z * Complex.exp (-L 1) = deriv (f ω) a := by
        have := hconst
        simp only [hg, h0, neg_zero, Complex.exp_zero, mul_one, Complex.ofReal_one, one_mul,
          Complex.ofReal_zero, zero_mul, add_zero] at this
        rwa [add_sub_cancel] at this
      rw [← e, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    refine ⟨hne ω z hz, ?_⟩
    have hA : deriv (f ω) a = (‖deriv (f ω) a‖ : ℂ) * Complex.exp ((deriv (f ω) a).arg * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    have hE : Complex.exp (L 1) = (Real.exp (L 1).re : ℂ) * Complex.exp ((L 1).im * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have hn : ‖deriv (f ω) z‖ = ‖deriv (f ω) a‖ * Real.exp (L 1).re := by
      rw [hz1, norm_mul, Complex.norm_exp]
    show deriv (f ω) z = (‖deriv (f ω) z‖ : ℂ) * cis (α' ω z)
    have hcis : cis (α' ω z) = Complex.exp ((deriv (f ω) a).arg * Complex.I)
        * Complex.exp ((L 1).im * Complex.I) := by
      unfold cis
      rw [← Complex.exp_add, ← add_mul]
      congr 2
      simp only [hα', hL, Complex.ofReal_add]
    rw [hcis, hn]
    conv_lhs => rw [hz1, hA, hE]
    rw [Complex.ofReal_mul]
    ring
  set α : Ω → ℂ → ℝ := fun ω => Classical.epsilon fun g => Lift U (f ω) g ∧ g a = (deriv (f ω) a).arg
    with hα
  have hαeq : ∀ ω, EqOn (α ω) (α' ω) U := by
    intro ω z hz
    have h1 : Lift U (f ω) (α ω) ∧ α ω a = (deriv (f ω) a).arg :=
      Classical.epsilon_spec (p := fun g => Lift U (f ω) g ∧ g a = (deriv (f ω) a).arg)
        ⟨α' ω, hlift ω, hα'a ω⟩
    exact N27_1Fin.lift_unique hUc.isPreconnected h1.1.1 (hlift ω).1 h1.1.2 (hlift ω).2 haU
      (h1.2.trans (hα'a ω).symm) z hz
  have hα'm : ∀ z ∈ U, Measurable fun ω => α' ω z := by
    intro z hz
    have hdm : ∀ w ∈ U, Measurable fun ω => deriv (f ω) w :=
      measurable_deriv_on hUo hfd fun w hw => hfm w hw.1.le
    have hddm : ∀ w ∈ U, Measurable fun ω => deriv (deriv (f ω)) w :=
      measurable_deriv_on hUo hd2 hdm
    have hu : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) => G ω z t) := by
      refine measurable_uncurry_of_continuous_of_measurable (fun ω => hGc ω z hz)
        fun t => ?_
      have hw := hlineU z hz t
      exact ((hddm _ hw).div (hdm _ hw)).mul_const _
    have hI : Measurable fun ω => ∫ t in (0 : ℝ)..1, G ω z t := by
      have e : (fun ω => ∫ t in (0 : ℝ)..1, G ω z t)
          = fun ω => ∫ t in Ioc (0 : ℝ) 1, G ω z t := by
        funext ω
        exact intervalIntegral.integral_of_le zero_le_one
      rw [e]
      exact (StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0 : ℝ) 1))
        hu.stronglyMeasurable).measurable
    exact (Complex.measurable_arg.comp (hdm a haU)).add (Complex.measurable_im.comp hI)
  set g : Ω → ℂ → ℝ := fun ω z => -(p.A + p.σ) * (f ω z).im - p.b * (f ω z).re - p.σ * α' ω z
    with hgdef
  set b : Ω → Fld (hCap r) := fun ω => pullAdd (hCap r) (Complex.exp ∘ f ω) (g ω) (h ω) with hb
  have hpts : points (hCap r) = U := BankTest.points_hCap _
  have hbm : Measurable b := by
    have h2 := measurable_pull_sample (V := hCap r)
      (fun ω => Complex.exp ∘ f ω) g hh
      (fun ω => by
        rw [hpts]
        exact Complex.differentiable_exp.comp_differentiableOn (hF1 ω))
      (fun ω => by
        rw [hpts]
        exact (hinj ω).mono hUK)
      (fun z hz => by
        rw [hpts] at hz
        exact Complex.measurable_exp.comp (hfm z hz.1.le))
      (fun ω => by
        rw [hpts]
        have hfc := (hF1 ω).continuousOn
        exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hfc)).sub
          (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hfc))).sub
          (continuousOn_const.mul (hα'c ω)))
      (fun z hz => by
        rw [hpts] at hz
        exact ((measurable_const.mul (Complex.measurable_im.comp (hfm z hz.1.le))).sub
          (measurable_const.mul (Complex.measurable_re.comp (hfm z hz.1.le)))).sub
          (measurable_const.mul (hα'm z hz)))
    exact h2
  set y : Ω → ℕ → ℝ := fun ω n =>
    b ω (bankTest (hCap r) (bumpIn (Ioo (-(r : ℝ) / 2) (r / 2))) n) with hy
  have hym : ∀ n, Measurable fun ω => y ω n := fun n => (LQGMetric.measurable_distOn_apply _).comp hbm
  set E : Set Ω := {ω | ∃ m, Tendsto (y ω) atTop (𝓝 m)} with hE
  have hEm : MeasurableSet E := measurableSet_exists_tendsto hym
  have hlim : Measurable fun ω => limUnder atTop (y ω) :=
    (StronglyMeasurable.limUnder (l := atTop) fun n => (hym n).stronglyMeasurable).measurable
  have e : (fun ω => (c ω).bankMark p (h ω) x r)
      = fun ω => if ω ∈ E then some (limUnder atTop (y ω)) else none := by
    funext ω
    have hcond : (c ω).Simple ∧ pole ∉ (c ω).trace ∧ 0 < r ∧ r < |x| ∧
        (∀ z ∈ closure (halfDisk r), (c ω).slitChart (pt (z + ((x : ℝ) : ℂ))) ≠ pole) ∧
        InjOn (Complex.exp ∘ f ω) (closure (halfDisk r)) :=
      ⟨hs ω, hp ω, hr.1, hr.2, hK ω, hinj ω⟩
    have hbb : pullAdd (hCap r) (Complex.exp ∘ f ω)
        (fun z => -(p.A + p.σ) * (f ω z).im - p.b * (f ω z).re - p.σ * α ω z) (h ω) = b ω := by
      show Classical.epsilon (PullAdd _ _ _) = Classical.epsilon (PullAdd _ _ _)
      congr 1
      funext k
      apply propext
      have hint : ∀ φ : Test (hCap r),
          (∫ z, (-(p.A + p.σ) * (f ω z).im - p.b * (f ω z).re - p.σ * α ω z) * φ z)
            = ∫ z, g ω z * φ z := by
        intro φ
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ points (hCap r)
        · rw [hpts] at hz
          simp only [hgdef, hαeq ω hz]
        · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hh => hz (φ.tsupport_subset hh)
          simp only [h0, mul_zero]
      unfold PullAdd
      simp only [hint]
    have hdef : (c ω).bankMark p (h ω) x r =
        if ∃ m, Tendsto (fun n => (pullAdd (hCap r) (Complex.exp ∘ f ω)
            (fun z => -(p.A + p.σ) * (f ω z).im - p.b * (f ω z).re - p.σ * α ω z) (h ω))
              (bankTest (hCap r) (bumpIn (Ioo (-(r : ℝ) / 2) (r / 2))) n)) atTop (𝓝 m)
        then some (limUnder atTop fun n => (pullAdd (hCap r) (Complex.exp ∘ f ω)
            (fun z => -(p.A + p.σ) * (f ω z).im - p.b * (f ω z).re - p.σ * α ω z) (h ω))
              (bankTest (hCap r) (bumpIn (Ioo (-(r : ℝ) / 2) (r / 2))) n))
        else none := by
      unfold Curve.bankMark
      exact if_pos hcond
    rw [hdef, hbb]
    rfl
  rw [e]
  exact measurable_ite_some hEm hlim

/-- **The real bank reading of a random curve is measurable.** -/
theorem measurable_bankMark {Ω : Type} [MeasurableSpace Ω] {c : Ω → Curve} (hc : Measurable c)
    {h : Ω → PlaneField} (hh : Measurable h) (p : Seed) (x r : ℚ) :
    Measurable fun ω => (c ω).bankMark p (h ω) x r := by
  by_cases hr : 0 < r ∧ r < |x|
  swap
  · have e : (fun ω => (c ω).bankMark p (h ω) x r) = fun _ => none := by
      funext ω
      unfold Curve.bankMark
      exact if_neg fun h => hr ⟨h.2.2.1, h.2.2.2.1⟩
    rw [e]
    exact measurable_const
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
  have h0I : ∀ d : Curve, d.trace = range d.rep := by
    intro d
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by unfold Curve.run; rw [dif_pos ht]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, dif_pos t.2⟩
  set D : Set Ω := {ω | (c ω).Simple ∧ pole ∉ (c ω).trace} with hD
  have hDm : MeasurableSet D := by
    have h1 : MeasurableSet {ω | (c ω).Simple} := hc N15_6P.measurableSet_simple
    have h2 : MeasurableSet {ω | pole ∈ (c ω).trace} := by
      let _ : MeasurableSpace RawCurve := borel _
      have : BorelSpace RawCurve := ⟨rfl⟩
      have hcl : IsClosed {g : RawCurve | ∃ u : I, g u = pole} := by
        have hC : IsClosed {y : RawCurve × I | y.1 y.2 = pole} :=
          isClosed_eq continuous_eval continuous_const
        have e : {g : RawCurve | ∃ u : I, g u = pole}
            = Prod.fst '' {y : RawCurve × I | y.1 y.2 = pole} := by
          ext g
          constructor
          · rintro ⟨u, hu⟩
            exact ⟨(g, u), hu, rfl⟩
          · rintro ⟨⟨g', u⟩, hu, rfl⟩
            exact ⟨u, hu⟩
        rw [e]
        exact isClosedMap_fst_of_compactSpace _ hC
      have e : {ω | pole ∈ (c ω).trace}
          = (fun ω => (c ω).rep) ⁻¹' {g : RawCurve | ∃ u : I, g u = pole} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, h0I, mem_range]
      rw [e]
      exact (CurveRepMeasurable.measurable_rep.comp hc) hcl.measurableSet
    exact h1.inter h2.compl
  have hmain : Measurable fun ω : D => (c ω).bankMark p (h ω) x r := by
    set c₁ : D → Curve := fun ω => c ω with hc₁
    have hc₁m : Measurable c₁ := hc.comp measurable_subtype_coe
    have hh₁ : Measurable fun ω : D => h ω := hh.comp measurable_subtype_coe
    have hs : ∀ ω : D, (c₁ ω).Simple := fun ω => ω.2.1
    have hp : ∀ ω : D, pole ∉ (c₁ ω).trace := fun ω => ω.2.2
    set K : Set ℂ := closure (halfDisk r) with hKdef
    have hKim : ∀ z ∈ K, 0 ≤ z.im := fun z hz =>
      closure_minimal (s := halfDisk r) (t := {z : ℂ | 0 ≤ z.im}) (fun w hw => show (0 : ℝ) ≤ w.im from le_of_lt hw.1)
        (isClosed_le continuous_const Complex.continuous_im) hz
    have hKc : IsCompact K := (isBounded_ball.subset inter_subset_right).isCompact_closure
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have hmemK : ∀ z : K, pt ((z : ℂ) + ((x : ℝ) : ℂ)) ∈ closure half := fun z =>
      pt_mem_closure (by simpa using hKim _ z.2)
    have hptc : Continuous fun z : K => pt ((z : ℂ) + ((x : ℝ) : ℂ)) :=
      OnePoint.continuous_coe.comp (continuous_subtype_val.add continuous_const)
    set Φ : D → C(K, Sph) := fun ω => ⟨fun z => (c₁ ω).slitChart (pt ((z : ℂ) + ((x : ℝ) : ℂ))),
      (slit_spec (hs ω) (hp ω)).1.2.comp_continuous hptc hmemK⟩ with hΦ
    let _ : MeasurableSpace C(K, Sph) := borel _
    have : BorelSpace C(K, Sph) := ⟨rfl⟩
    have : BorelSpace Sph := ⟨rfl⟩
    have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
    have hΦm : Measurable Φ := by
      refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
      exact measurable_slitChart hc₁m hs hp (by simpa using hKim _ z.2)
    -- a closed condition on pairs
    have hproj : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (e : C(K, Sph) × Y → Sph × Sph)
        (_ : Continuous e) (W : Set (Sph × Sph)) (_ : IsOpen W) (Q : Set Y) (_ : IsClosed Q),
        MeasurableSet {g : C(K, Sph) | ∀ y ∈ Q, e (g, y) ∈ W} := by
      intro Y _ _ e he W hW Q hQ
      have hC : IsClosed {z : C(K, Sph) × Y | z.2 ∈ Q ∧ e z ∈ Wᶜ} :=
        (hQ.preimage continuous_snd).inter (hW.isClosed_compl.preimage he)
      have h1 := (isClosedMap_fst_of_compactSpace (X := C(K, Sph)) (Y := Y) _ hC).measurableSet
      have e1 : {g : C(K, Sph) | ∀ y ∈ Q, e (g, y) ∈ W}
          = (Prod.fst '' {z : C(K, Sph) × Y | z.2 ∈ Q ∧ e z ∈ Wᶜ})ᶜ := by
        ext g
        constructor
        · rintro hg ⟨⟨g', y⟩, ⟨hy, hn⟩, rfl⟩
          exact hn (hg y hy)
        · intro hg y hy
          by_contra hn
          exact hg ⟨(g, y), ⟨hy, hn⟩, rfl⟩
      rw [e1]
      exact h1.compl
    set W : Set (Sph × Sph) := {s | s.1 ≠ pole ∧ s.2 ≠ pole ∧
      Complex.exp (value s.1) ≠ Complex.exp (value s.2)} with hW
    have hWo : IsOpen W := by
      set O : Set (Sph × Sph) := {s | s.1 ≠ pole} ∩ {s | s.2 ≠ pole} with hO
      have hOo : IsOpen O := (isOpen_ne.preimage continuous_fst).inter
        (isOpen_ne.preimage continuous_snd)
      have hcont : ContinuousOn
          (fun s : Sph × Sph => Complex.exp (value s.1) - Complex.exp (value s.2)) O := by
        intro s hs'
        refine ContinuousAt.continuousWithinAt ?_
        have h1 : ContinuousAt (fun s : Sph × Sph => value s.1) s :=
          (contAt_value hs'.1).comp continuousAt_fst
        have h2 : ContinuousAt (fun s : Sph × Sph => value s.2) s :=
          (contAt_value hs'.2).comp continuousAt_snd
        exact h1.cexp.sub h2.cexp
      have e1 : W = O ∩ (fun s : Sph × Sph => Complex.exp (value s.1) - Complex.exp (value s.2))
          ⁻¹' {0}ᶜ := by
        ext s
        simp only [hW, hO, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
          mem_singleton_iff, sub_eq_zero, and_assoc]
      rw [e1]
      exact hcont.isOpen_inter_preimage hOo isOpen_compl_singleton
    set G1 : Set D := {ω | ∀ z : K, Φ ω z ≠ pole} with hG1
    have hG1m : MeasurableSet G1 := by
      have h1 := hproj (Y := K) (fun y => (y.1 y.2, y.1 y.2))
        (continuous_eval.prodMk continuous_eval) {s | s.1 ≠ pole}
        (isOpen_ne.preimage continuous_fst) univ isClosed_univ
      have e1 : G1 = Φ ⁻¹' {g | ∀ y ∈ (univ : Set K), (g y, g y) ∈ {s : Sph × Sph | s.1 ≠ pole}} := by
        ext ω
        simp [hG1]
      rw [e1]
      exact hΦm h1
    set Q : ℕ → Set (K × K) := fun n => {q | (1 : ℝ) / (n + 1) ≤ dist q.1 q.2} with hQ
    set S : ℕ → Set D := fun n => {ω | ∀ q ∈ Q n, (Φ ω q.1, Φ ω q.2) ∈ W} with hS
    have hSm : ∀ n, MeasurableSet (S n) := by
      intro n
      have h1 := hproj (Y := K × K) (fun y => (y.1 y.2.1, y.1 y.2.2))
        ((continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
        W hWo (Q n) (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
      exact hΦm h1
    set G2 : Set D := G1 ∩ ⋂ n, S n with hG2
    have hG2m : MeasurableSet G2 := hG1m.inter (MeasurableSet.iInter hSm)
    have hiff : ∀ ω : D, ω ∈ G2 ↔
        (∀ z ∈ K, (c₁ ω).slitChart (pt (z + ((x : ℝ) : ℂ))) ≠ pole) ∧
          InjOn (Complex.exp ∘ fun z => localCoord (c₁ ω).slitChart (z + ((x : ℝ) : ℂ))) K := by
      intro ω
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun z hz => h1 ⟨z, hz⟩, fun z hz w hw e1 => ?_⟩
        by_contra hzw
        have hd : 0 < dist (⟨z, hz⟩ : K) ⟨w, hw⟩ := dist_pos.2 fun h => hzw (congrArg Subtype.val h)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
        have h3 := mem_iInter.1 h2 n (⟨z, hz⟩, ⟨w, hw⟩) hn.le
        exact h3.2.2 e1
      · rintro ⟨h1, h2⟩
        refine ⟨fun z => h1 z z.2, mem_iInter.2 fun n q hq => ?_⟩
        refine ⟨h1 _ q.1.2, h1 _ q.2.2, fun e1 => ?_⟩
        have h3 : (q.1 : ℂ) = q.2 := h2 q.1.2 q.2.2 e1
        have h4 : q.1 = q.2 := Subtype.ext h3
        have h5 : (1 : ℝ) / (n + 1) ≤ dist q.1 q.2 := hq
        rw [h4, dist_self] at h5
        exact absurd h5 (not_le.2 (by positivity))
    refine measurable_of_restrict_of_restrict_compl hG2m ?_ ?_
    · have hgood := measurable_bankMark_good (Ω := G2) (c := fun ω => c₁ ω)
        (hc₁m.comp measurable_subtype_coe) (h := fun ω => h ω.1.1)
        (hh₁.comp measurable_subtype_coe) p x r (fun ω => hs _) (fun ω => hp _) hr
        (fun ω => ((hiff _).1 ω.2).1) (fun ω => ((hiff _).1 ω.2).2)
      exact hgood
    · have e1 : (G2ᶜ : Set D).domRestrict (fun ω : D => (c ω).bankMark p (h ω) x r)
          = fun _ => none := by
        funext ω
        show (c₁ ω.1).bankMark p (h ω.1) x r = none
        unfold Curve.bankMark
        exact if_neg fun hh => ω.2 ((hiff _).2 ⟨hh.2.2.2.2.1, hh.2.2.2.2.2⟩)
      rw [e1]
      exact measurable_const
  refine measurable_of_restrict_of_restrict_compl hDm hmain ?_
  have e1 : (Dᶜ : Set Ω).domRestrict (fun ω => (c ω).bankMark p (h ω) x r) = fun _ => none := by
    funext ω
    show (c ω.1).bankMark p (h ω.1) x r = none
    unfold Curve.bankMark
    exact if_neg fun hh => ω.2 ⟨hh.1, hh.2.1⟩
  rw [e1]
  exact measurable_const

/-- **The regular mark of a random arm with a.s. continuous path is measurable.** -/
theorem aemeasurable_mark {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → OffRay}
    (hA : Measurable A) (hc : ∀ᵐ ω ∂μ, Continuous (A ω).u) {h : Ω → PlaneField}
    (hh : Measurable h) (p : Seed) :
    AEMeasurable (fun ω => (A ω).mark p (h ω)) μ := by
  have hpair : Measurable fun ω => ((A ω).u, decide (Continuous (A ω).u)) :=
    (comap_measurable fun a : OffRay => (a.u, decide (Continuous a.u))).comp hA
  have hC : MeasurableSet {ω | Continuous (A ω).u} := by
    have e : {ω | Continuous (A ω).u}
        = (fun ω => decide (Continuous (A ω).u)) ⁻¹' {true} := by
      ext ω
      simp
    rw [e]
    exact hpair.snd (measurableSet_singleton true)
  set u : Ω → ℝ → ℂ := fun ω => if Continuous (A ω).u then (A ω).u else fun _ => 0 with hu
  have hcu : ∀ ω, Continuous (u ω) := by
    intro ω
    simp only [hu]
    split_ifs with h
    exacts [h, continuous_const]
  have hum : ∀ t, Measurable fun ω => u ω t := by
    intro t
    have e : (fun ω => u ω t) = fun ω => if Continuous (A ω).u then (A ω).u t else 0 := by
      funext ω
      simp only [hu]
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hC ((measurable_pi_apply t).comp hpair.fst) measurable_const
  have hform := sample_form hcu hum
  choose E L hE hL hs using hform
  have hsm : ∀ q, Measurable fun ω => (⟨u ω⟩ : OffRay).sample q := by
    intro q
    have e : (fun ω => (⟨u ω⟩ : OffRay).sample q)
        = fun ω => if ω ∈ E q then some (L q ω) else none := by
      funext ω
      exact hs q ω
    rw [e]
    exact measurable_ite_some (hE q) (hL q)
  have hm : Measurable fun ω => (⟨u ω⟩ : OffRay).mark p (h ω) := by
    refine Measurable.prodMk (Measurable.of_eval hsm) ?_
    refine Measurable.of_eval fun q => Measurable.of_eval fun v =>
      Measurable.of_eval fun x => Measurable.of_eval fun r => ?_
    by_cases hqv : q < v
    swap
    · simp only [if_neg hqv]
      exact measurable_const
    simp only [if_pos hqv]
    have hpart : Measurable fun ω => (L v ω).part ((q : ℝ) / v) 1 :=
      CurveMeas.measurable_part.comp ((hL v).prodMk (measurable_const.prodMk measurable_const))
    have e : (fun ω => ((⟨u ω⟩ : OffRay).sample q).bind fun c =>
          ((⟨u ω⟩ : OffRay).sample v).bind fun d => (d.after c).bankMark p (h ω) x r)
        = fun ω => if ω ∈ E q ∩ E v then
            ((L v ω).part ((q : ℝ) / v) 1).bankMark p (h ω) x r else none := by
      funext ω
      by_cases h1 : ω ∈ E q
      · by_cases h2 : ω ∈ E v
        · have s1 : (⟨u ω⟩ : OffRay).sample q = some (L q ω) := (hs q ω).trans (if_pos h1)
          have s2 : (⟨u ω⟩ : OffRay).sample v = some (L v ω) := (hs v ω).trans (if_pos h2)
          rw [if_pos (show ω ∈ E q ∩ E v from ⟨h1, h2⟩), s1, s2]
          show ((L v ω).after (L q ω)).bankMark p (h ω) x r = _
          rw [after_sample _ (hcu ω) hqv s1 s2]
        · have s2 : (⟨u ω⟩ : OffRay).sample v = none := (hs v ω).trans (if_neg h2)
          rw [if_neg (show ω ∉ E q ∩ E v from fun h => h2 h.2), s2]
          cases (⟨u ω⟩ : OffRay).sample q <;> rfl
      · have s1 : (⟨u ω⟩ : OffRay).sample q = none := (hs q ω).trans (if_neg h1)
        rw [if_neg (show ω ∉ E q ∩ E v from fun h => h1 h.1), s1]
        rfl
    show Measurable fun ω => ((⟨u ω⟩ : OffRay).sample q).bind fun c =>
          ((⟨u ω⟩ : OffRay).sample v).bind fun d => (d.after c).bankMark p (h ω) x r
    rw [e]
    exact Measurable.ite ((hE q).inter (hE v)) (measurable_bankMark hpart hh p x r)
      measurable_const
  refine ⟨_, hm, ?_⟩
  filter_upwards [hc] with ω hω
  have e : A ω = ⟨u ω⟩ := by
    simp only [hu, if_pos hω]
  exact congrArg (fun a : OffRay => a.mark p (h ω)) e

end IGBlueprint.Lib.N46_1
