import IGBlueprint.Lib.PrintedR4AGoTilt
import IGBlueprint.Lib.PrintedR4AGoLim

/-!
# The tilt at a stopping time, through a limit

Conditional characteristic functions of Gaussian form determine the conditional mean and variance
measurably.  They pass to limits, and then the tilt by the exponential of one of the two variables
shifts the conditional mean of the other.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {G m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- The mean and the variance of a conditionally Gaussian characteristic function have versions
measurable for the conditioning σ-algebra. -/
theorem exists_measurable_of_cexp {a b : Ω → ℝ}
    (h : ∀ θ : ℝ, ∃ f : Ω → ℂ, Measurable[G] f ∧
      f =ᵐ[P] fun o => cexp (I * (θ * a o) - ((θ ^ 2 * b o : ℝ) : ℂ) / 2)) :
    ∃ a' b' : Ω → ℝ, Measurable[G] a' ∧ Measurable[G] b' ∧ a =ᵐ[P] a' ∧ b =ᵐ[P] b' := by
  choose f hfm hf using h
  set b' : Ω → ℝ := fun o => -2 * Real.log ‖f 1 o‖ with hb'
  set θ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hθ
  set g : ℕ → Ω → ℝ := fun n o =>
    (f (θ n) o * (Real.exp (θ n ^ 2 * b' o / 2) : ℂ)).im / θ n with hg
  set a' : Ω → ℝ := fun o => limsup (fun n => g n o) atTop with ha'
  have hb'm : Measurable[G] b' := (Real.measurable_log.comp (measurable_norm.comp (hfm 1))).const_mul _
  have hgm : ∀ n, Measurable[G] (g n) := fun n => by
    refine Measurable.div_const ?_ _
    refine Complex.measurable_im.comp ((hfm _).mul (Complex.measurable_ofReal.comp ?_))
    exact Real.measurable_exp.comp ((hb'm.const_mul _).div_const _)
  have ha'm : Measurable[G] a' := Measurable.limsup hgm
  have hb : b =ᵐ[P] b' := by
    filter_upwards [hf 1] with o ho
    have hn : ‖f 1 o‖ = Real.exp (-(b o) / 2) := by
      rw [ho, Complex.norm_exp]
      congr 1
      simp [neg_div]
    simp only [hb', hn, Real.log_exp]
    ring
  refine ⟨a', b', ha'm, hb'm, ?_, hb⟩
  filter_upwards [hb, ae_all_iff.2 fun n => hf (θ n)] with o hbo ho
  have hθ0 : ∀ n, θ n ≠ 0 := fun n => by
    simp only [hθ]; positivity
  have hgo : ∀ n, g n o = Real.sin (θ n * a o) / θ n := fun n => by
    have e : f (θ n) o * (Real.exp (θ n ^ 2 * b' o / 2) : ℂ)
        = cexp (((θ n * a o : ℝ) : ℂ) * I) := by
      rw [ho n, ← hbo, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hg, e, Complex.exp_ofReal_mul_I_im]
  have hlim : Tendsto (fun n => g n o) atTop (𝓝 (a o)) := by
    have hd : HasDerivAt (fun x => Real.sin (x * a o)) (a o) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (a o)).sin
      simpa using this
    have h0 : Tendsto θ atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall hθ0⟩
    refine (hd.tendsto_slope_zero.comp h0).congr fun n => ?_
    simp [hgo, div_eq_inv_mul]
  exact (hlim.limsup_eq).symm

/-- The tilt, with the conditional means and variances not assumed measurable. -/
theorem condExp_tilt_of_condCharFun_ae [IsProbabilityMeasure P] (hG : G ≤ m0)
    {X Y M1 M2 V11 V12 V22 : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hcf : ∀ s t : ℝ, P[fun o => cexp (I * (s * X o + t * Y o)) | G] =ᵐ[P]
      fun o => cexp (I * (s * M1 o + t * M2 o)
        - ((s ^ 2 * V11 o + 2 * s * t * V12 o + t ^ 2 * V22 o : ℝ) : ℂ) / 2))
    (hV : ∀ᵐ o ∂P, 0 ≤ V11 o) (hint : Integrable (fun o => Real.exp (Y o)) P) (c : ℝ)
    [IsFiniteMeasure (P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - c)))] :
    (P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - c)))[fun o => cexp (I * X o) | G]
      =ᵐ[P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - c))]
        fun o => cexp (I * (M1 o + V12 o) - (V11 o : ℂ) / 2) := by
  have key : ∀ (s t : ℝ), ∃ a b : Ω → ℝ, Measurable[G] a ∧ Measurable[G] b ∧
      (fun o => s * M1 o + t * M2 o) =ᵐ[P] a ∧
      (fun o => s ^ 2 * V11 o + 2 * s * t * V12 o + t ^ 2 * V22 o) =ᵐ[P] b := fun s t => by
    refine exists_measurable_of_cexp fun θ => ?_
    refine ⟨_, stronglyMeasurable_condExp.measurable, (hcf (θ * s) (θ * t)).trans
      (Eventually.of_forall fun o => ?_)⟩
    show cexp _ = cexp _
    congr 1
    push_cast
    ring
  obtain ⟨M1', V11', mM1, mV11, eM1, eV11⟩ := key 1 0
  obtain ⟨M2', V22', mM2, mV22, eM2, eV22⟩ := key 0 1
  obtain ⟨-, q, -, mq, -, eq⟩ := key 1 1
  set V12' : Ω → ℝ := fun o => (q o - V11' o - V22' o) / 2 with hV12'
  have mV12 : Measurable[G] V12' := ((mq.sub mV11).sub mV22).div_const _
  have hae : ∀ᵐ o ∂P, M1 o = M1' o ∧ M2 o = M2' o ∧ V11 o = V11' o ∧ V22 o = V22' o ∧
      V12 o = V12' o := by
    filter_upwards [eM1, eM2, eV11, eV22, eq] with o h1 h2 h3 h4 h5
    norm_num at h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, h4, ?_⟩
    simp only [hV12', ← h5, ← h3, ← h4]
    ring
  have hid : Measurable[m0, G] (id : Ω → Ω) := fun s hs => hG s hs
  have hcm : MeasurableSpace.comap (id : Ω → Ω) G = G := MeasurableSpace.comap_id
  have h := condExp_tilt_of_condCharFun (mβ := G) P (D := id) hid hX hY (M1 := M1') (M2 := M2')
    (V11 := V11') (V12 := V12') (V22 := V22') (by rwa [hcm]) (by rwa [hcm]) (by rwa [hcm])
    (fun s t => by
      rw [hcm]
      refine (hcf s t).trans ?_
      filter_upwards [hae] with o ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5])
    (by filter_upwards [hV, hae] with o h0 h1 using h1.2.2.1 ▸ h0) hint c
  rw [hcm] at h
  refine h.trans ?_
  filter_upwards [(withDensity_absolutelyContinuous P _).ae_le hae] with o h
  rw [h.1, h.2.2.1, h.2.2.2.2]

/-- The tilt by the limit of a sequence, from the joint conditional characteristic functions with
the members of the sequence. -/
theorem condExp_tilt_of_limit [IsProbabilityMeasure P] (hG : G ≤ m0)
    {X Y M1 M2 V11 V12 V22 : Ω → ℝ} {Yn M2n V12n V22n : ℕ → Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hYn : ∀ n, Measurable (Yn n))
    (hcf : ∀ n, ∀ s t : ℝ, P[fun o => cexp (I * (s * X o + t * Yn n o)) | G] =ᵐ[P]
      fun o => cexp (I * (s * M1 o + t * M2n n o)
        - ((s ^ 2 * V11 o + 2 * s * t * V12n n o + t ^ 2 * V22n n o : ℝ) : ℂ) / 2))
    (hlim : ∀ᵐ o ∂P, Tendsto (fun n => Yn n o) atTop (𝓝 (Y o)) ∧
      Tendsto (fun n => M2n n o) atTop (𝓝 (M2 o)) ∧
      Tendsto (fun n => V12n n o) atTop (𝓝 (V12 o)) ∧
      Tendsto (fun n => V22n n o) atTop (𝓝 (V22 o)))
    (hV : ∀ᵐ o ∂P, 0 ≤ V11 o) (hint : Integrable (fun o => Real.exp (Y o)) P) (c : ℝ)
    [IsFiniteMeasure (P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - c)))] :
    (P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - c)))[fun o => cexp (I * X o) | G]
      =ᵐ[P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - c))]
        fun o => cexp (I * (M1 o + V12 o) - (V11 o : ℂ) / 2) := by
  refine condExp_tilt_of_condCharFun_ae hG hX hY (M2 := M2) (V22 := V22) (fun s t => ?_) hV hint c
  have hm : ∀ Z : Ω → ℝ, Measurable Z →
      Measurable fun o => cexp (I * (s * X o + t * Z o)) := fun Z hZ =>
    Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp hX).const_mul _ |>.add
      ((Complex.measurable_ofReal.comp hZ).const_mul _)).const_mul _)
  refine condExp_eq_of_tendsto_bounded (fun n => (hm _ (hYn n)).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun o => ?_) ?_ (fun n => hcf n s t) ?_
  · rw [Complex.norm_exp]
    simp
  · filter_upwards [hlim] with o h
    have h1 := h.1
    exact (((Complex.continuous_ofReal.tendsto _).comp h1).const_mul _ |>.const_add _
      |>.const_mul _).cexp
  · filter_upwards [hlim] with o h
    obtain ⟨_, h2, h3, h4⟩ := h
    have c2 := (Complex.continuous_ofReal.tendsto _).comp h2
    refine (((c2.const_mul (t : ℂ)).const_add _ |>.const_mul I).sub ?_).cexp
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (((h3.const_mul _).const_add _).add (h4.const_mul _))).div_const _

end IGBlueprint.PrintedIV.R4A
