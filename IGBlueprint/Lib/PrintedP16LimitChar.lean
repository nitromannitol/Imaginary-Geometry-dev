import IGBlueprint.Fields
import IGBlueprint.Lib.N4_5L
import IGBlueprint.Lib.N29_7FinLevy

/-! # Gaussian conditional laws along an increasing sequence of sigma algebras

`X` is a real random variable.  Its conditional characteristic function given `G n` is that of the
normal law with mean `Z n` and variance `v n`, and the variances converge almost surely to a finite
limit `w`.  Then the means converge almost surely, their limit `z` is measurable for `⨆ n, G n` up
to a null set, and the conditional characteristic function given `⨆ n, G n` is that of the normal
law with mean `z` and variance `w`.

Here `cis u = exp (i u)` and `charGaussian m v = exp (i m - v / 2)`.  The convergence of the means
is a claim and not a hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Limit

namespace CharAux

/-! ### Real sequences whose characters converge -/

theorem cis_re (u : ℝ) : (cis u).re = Real.cos u := by
  unfold cis
  exact Complex.exp_ofReal_mul_I_re u

theorem cis_im (u : ℝ) : (cis u).im = Real.sin u := by
  unfold cis
  exact Complex.exp_ofReal_mul_I_im u

theorem cis_cont : Continuous cis := by
  show Continuous fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem sinc_lt {d : ℝ} (hd : 0 < d) : Real.sinc d < 1 := by
  rw [Real.sinc_of_ne_zero hd.ne', div_lt_one hd]
  exact Real.sin_lt hd

theorem sinc_abs (d : ℝ) : Real.sinc |d| = Real.sinc d := by
  rcases abs_choice d with h | h
  · rw [h]
  · rw [h, Real.sinc_neg]

/-- Away from `0` the function `sinc` stays away from `1`. -/
theorem sinc_gap {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, ε ≤ |d| → Real.sinc d ≤ 1 - δ := by
  have h1 : min ε 2 ≤ 2 := min_le_right _ _
  have h2 : 0 < min ε 2 := lt_min hε two_pos
  obtain ⟨d0, hd0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h1) Real.continuous_sinc.continuousOn
  have h3 : Real.sinc d0 < 1 := sinc_lt (lt_of_lt_of_le h2 hd0.1)
  refine ⟨min (1 - Real.sinc d0) (1 / 2), lt_min (by linarith) (by norm_num), fun d hd => ?_⟩
  have h4 : min (1 - Real.sinc d0) (1 / 2) ≤ 1 - Real.sinc d0 := min_le_left _ _
  have h5 : min (1 - Real.sinc d0) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  rw [← sinc_abs d]
  have h6 : min ε 2 ≤ |d| := (min_le_left _ _).trans hd
  rcases le_or_gt |d| 2 with h7 | h7
  · have h8 : Real.sinc |d| ≤ Real.sinc d0 := isMaxOn_iff.1 hmax _ ⟨h6, h7⟩
    linarith
  · have h8 : 0 < |d| := by linarith
    have h9 : Real.sinc |d| ≤ 1 / 2 := by
      rw [Real.sinc_of_ne_zero h8.ne', div_le_iff₀ h8]
      have h10 := Real.sin_le_one |d|
      linarith
    linarith

theorem int_cos (d : ℝ) : ∫ c in (0:ℝ)..1, Real.cos (c * d) = Real.sinc d := by
  rcases eq_or_ne d 0 with h | h
  · rw [h, Real.sinc_zero]
    simp
  · rw [intervalIntegral.integral_comp_mul_right (f := Real.cos) h, integral_cos, one_mul, zero_mul,
      Real.sin_zero, sub_zero, smul_eq_mul, Real.sinc_of_ne_zero h, div_eq_inv_mul]

/-- If the characters `cis (c * a n)` converge for almost every `c`, then `a n` converges. -/
theorem seq_conv {a : ℕ → ℝ} (h : ∀ᵐ c : ℝ, ∃ l : ℂ, Tendsto (fun n => cis (c * a n)) atTop (𝓝 l)) :
    ∃ z : ℝ, Tendsto a atTop (𝓝 z) := by
  have f1 : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop ((b, 0) : ℕ × ℕ)).mono fun p hp => hp.1
  have f2 : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop ((0, b) : ℕ × ℕ)).mono fun p hp => hp.2
  have hI : Tendsto (fun p : ℕ × ℕ => ∫ c in (0:ℝ)..1, Real.cos (c * (a p.1 - a p.2))) atTop
      (𝓝 (∫ _c in (0:ℝ)..1, (1:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun p => ?_
      have hc : Continuous fun c : ℝ => Real.cos (c * (a p.1 - a p.2)) :=
        Real.continuous_cos.comp (continuous_id.mul continuous_const)
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun p => Eventually.of_forall fun c _ => ?_
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    · exact intervalIntegrable_const
    · filter_upwards [h] with c hc _
      obtain ⟨l, hl⟩ := hc
      have h1 : Tendsto (fun n => Real.cos (c * a n)) atTop (𝓝 l.re) :=
        ((Complex.continuous_re.tendsto l).comp hl).congr fun n => cis_re _
      have h2 : Tendsto (fun n => Real.sin (c * a n)) atTop (𝓝 l.im) :=
        ((Complex.continuous_im.tendsto l).comp hl).congr fun n => cis_im _
      have h3 : l.re * l.re + l.im * l.im = 1 := by
        refine tendsto_nhds_unique ((h1.mul h1).add (h2.mul h2)) (tendsto_const_nhds.congr fun n => ?_)
        have k := Real.sin_sq_add_cos_sq (c * a n)
        show (1:ℝ) = Real.cos (c * a n) * Real.cos (c * a n) + Real.sin (c * a n) * Real.sin (c * a n)
        rw [← k]
        ring
      have h4 := ((h1.comp f1).mul (h1.comp f2)).add ((h2.comp f1).mul (h2.comp f2))
      rw [h3] at h4
      refine h4.congr fun p => ?_
      show Real.cos (c * a p.1) * Real.cos (c * a p.2) + Real.sin (c * a p.1) * Real.sin (c * a p.2) =
        Real.cos (c * (a p.1 - a p.2))
      rw [mul_sub, Real.cos_sub]
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hI
  have hI' : Tendsto (fun p : ℕ × ℕ => Real.sinc (a p.1 - a p.2)) atTop (𝓝 1) := hI.congr fun p => int_cos _
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hg⟩ := sinc_gap hε
  have hlt : 1 - δ < 1 := by linarith
  have h5 : ∀ᶠ p : ℕ × ℕ in atTop, 1 - δ < Real.sinc (a p.1 - a p.2) := hI'.eventually (lt_mem_nhds hlt)
  obtain ⟨p0, hp0⟩ := eventually_atTop.1 h5
  refine ⟨max p0.1 p0.2, fun n hn => ?_⟩
  have h6 : 1 - δ < Real.sinc (a n - a (max p0.1 p0.2)) :=
    hp0 (n, max p0.1 p0.2) ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩
  by_contra hc
  have h7 : ε ≤ |a n - a (max p0.1 p0.2)| := by
    rw [← Real.dist_eq]
    exact not_lt.1 hc
  have h8 := hg _ h7
  linarith

/-! ### The characters of a normal law -/

theorem char_mul (m v : ℝ) : charGaussian m v * Complex.exp ((v : ℂ) / 2) = cis m := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The mean modulo `2π` is read from the argument of the character. -/
theorem char_sin (m v : ℝ) : (charGaussian m v).im / ‖charGaussian m v‖ = Real.sin m := by
  have hr : 0 < Real.exp (-v / 2) := Real.exp_pos _
  have h1 : charGaussian m v = ((Real.exp (-v / 2) : ℝ) : ℂ) * cis m := by
    unfold charGaussian cis
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : ‖cis m‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I m
  rw [h1, Complex.im_ofReal_mul, norm_mul, h2, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le, cis_im,
    mul_div_cancel_left₀ _ hr.ne']

theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rcases eq_or_ne x 0 with h | h
  · rw [h, zero_mul, Real.sin_zero]
  · rw [Real.sinc_of_ne_zero h, mul_div_assoc', mul_div_cancel_left₀ _ h]

theorem sin_scaled (z : ℝ) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) * Real.sin (1 / ((j : ℝ) + 1) * z)) atTop (𝓝 z) := by
  have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) * z) atTop (𝓝 (0 * z)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const z
  have h2 : Tendsto (fun j : ℕ => z * Real.sinc (1 / ((j : ℝ) + 1) * z)) atTop (𝓝 (z * Real.sinc (0 * z))) :=
    ((Real.continuous_sinc.tendsto _).comp h1).const_mul z
  rw [zero_mul, Real.sinc_zero, mul_one] at h2
  refine h2.congr fun j => ?_
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)) = 1 := mul_one_div_cancel hj
  rw [← mul_sinc (1 / ((j : ℝ) + 1) * z), ← mul_assoc, ← mul_assoc, h3, one_mul]

/-! ### Measurability for a given sigma algebra -/

theorem sm_ratio {Ω : Type} {m : MeasurableSpace Ω} {F : Ω → ℂ} (hF : StronglyMeasurable F) (r : ℝ) :
    StronglyMeasurable fun x => r * ((F x).im / ‖F x‖) := by
  have h1 : StronglyMeasurable fun x => (F x).im := Complex.continuous_im.comp_stronglyMeasurable hF
  have h2 : StronglyMeasurable fun x => ‖F x‖ := hF.norm
  exact (h1.div h2).const_mul r

theorem sm_lim {Ω : Type} {m : MeasurableSpace Ω} {y : ℕ → Ω → ℝ} (hy : ∀ j, StronglyMeasurable (y j)) :
    StronglyMeasurable fun x => limUnder atTop fun j => y j x :=
  MeasureTheory.StronglyMeasurable.limUnder hy

end CharAux

open CharAux

/-- Gaussian conditional laws along increasing information. -/
theorem charLimit :
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
    AEMeasurable X P → ∀ G : ℕ → MeasurableSpace Ω, Monotone G → (∀ n, G n ≤ mΩ) →
  ∀ (Z v : ℕ → Ω → ℝ) (w : Ω → ℝ), (∀ n, AEMeasurable (Z n) P) → (∀ n, AEMeasurable (v n) P) →
    (∀ n x, 0 ≤ v n x) → (∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 (w x))) →
    (∀ (c : ℝ) (n : ℕ), condExp (G n) P (fun x => cis (c * X x)) =ᵐ[P]
      fun x => charGaussian (c * Z n x) (c ^ 2 * v n x)) →
  ∃ z : Ω → ℝ, AEStronglyMeasurable[⨆ n, G n] z P ∧
    (∀ᵐ x ∂P, Tendsto (fun n => Z n x) atTop (𝓝 (z x))) ∧
    ∀ c : ℝ, condExp (⨆ n, G n) P (fun x => cis (c * X x)) =ᵐ[P]
      fun x => charGaussian (c * z x) (c ^ 2 * w x) := by
  intro Ω mΩ P _ X hX G hmono hle Z v w hZ _ _ hlim hchar
  have hint : ∀ c : ℝ, Integrable (fun x => cis (c * X x)) P := fun c =>
    Integrable.of_bound (cis_cont.measurable.comp_aemeasurable (hX.const_mul c)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => IGBlueprint.Lib.N4_5L.norm_cis_le _)
  -- the upward theorem
  have hup : ∀ c : ℝ, ∀ᵐ x ∂P, Tendsto (fun n => (condExp (G n) P (fun x => cis (c * X x))) x) atTop
      (𝓝 ((condExp (⨆ n, G n) P (fun x => cis (c * X x))) x)) := fun c =>
    IGBlueprint.Lib.N29_7Fin.tendsto_condExp_complex hmono hle (hint c)
  have hall : ∀ c : ℝ, ∀ᵐ x ∂P, ∀ n, (condExp (G n) P (fun x => cis (c * X x))) x =
      charGaussian (c * Z n x) (c ^ 2 * v n x) := fun c => ae_all_iff.2 fun n => hchar c n
  -- for each `c` the characters of the means converge
  have h2 : ∀ c : ℝ, ∀ᵐ x ∂P, ∃ l : ℂ, Tendsto (fun n => cis (c * Z n x)) atTop (𝓝 l) := by
    intro c
    filter_upwards [hup c, hall c, hlim] with x a1 a2 a3
    have k : Continuous fun t : ℝ => Complex.exp (((c ^ 2 * t : ℝ) : ℂ) / 2) := by fun_prop
    have b1 : Tendsto (fun n => Complex.exp (((c ^ 2 * v n x : ℝ) : ℂ) / 2)) atTop
        (𝓝 (Complex.exp (((c ^ 2 * w x : ℝ) : ℂ) / 2))) := (k.tendsto (w x)).comp a3
    refine ⟨_, (a1.mul b1).congr fun n => ?_⟩
    show (condExp (G n) P (fun x => cis (c * X x))) x * Complex.exp (((c ^ 2 * v n x : ℝ) : ℂ) / 2) =
      cis (c * Z n x)
    rw [a2 n]
    exact char_mul _ _
  -- measurable versions of the means
  have hZe : ∀ᵐ x ∂P, ∀ n, Z n x = (hZ n).mk (Z n) x := ae_all_iff.2 fun n => (hZ n).ae_eq_mk
  have hS : MeasurableSet {p : Ω × ℝ | ∃ l : ℂ,
      Tendsto (fun n => cis (p.2 * (hZ n).mk (Z n) p.1)) atTop (𝓝 l)} :=
    MeasureTheory.measurableSet_exists_tendsto (f := fun (n : ℕ) (p : Ω × ℝ) => cis (p.2 * (hZ n).mk (Z n) p.1))
      fun n => cis_cont.measurable.comp (measurable_snd.mul ((hZ n).measurable_mk.comp measurable_fst))
  have h3 : ∀ᵐ c : ℝ, ∀ᵐ x ∂P, ∃ l : ℂ, Tendsto (fun n => cis (c * (hZ n).mk (Z n) x)) atTop (𝓝 l) := by
    refine Eventually.of_forall fun c => ?_
    filter_upwards [h2 c, hZe] with x hx e
    obtain ⟨l, hl⟩ := hx
    exact ⟨l, hl.congr fun n => by rw [e n]⟩
  -- for almost every point the characters of the means converge for almost every `c`
  have h4 : ∀ᵐ x ∂P, ∀ᵐ c : ℝ, ∃ l : ℂ, Tendsto (fun n => cis (c * (hZ n).mk (Z n) x)) atTop (𝓝 l) :=
    (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure ℝ)) (p := fun (x : Ω) (c : ℝ) =>
      ∃ l : ℂ, Tendsto (fun n => cis (c * (hZ n).mk (Z n) x)) atTop (𝓝 l)) hS).2 h3
  have h5 : ∀ᵐ x ∂P, ∃ z : ℝ, Tendsto (fun n => Z n x) atTop (𝓝 z) := by
    filter_upwards [h4, hZe] with x a e
    obtain ⟨z, hz⟩ := seq_conv (a := fun n => (hZ n).mk (Z n) x) a
    exact ⟨z, hz.congr fun n => (e n).symm⟩
  -- the limit of the means
  obtain ⟨z, hz⟩ : ∃ z : Ω → ℝ, ∀ᵐ x ∂P, Tendsto (fun n => Z n x) atTop (𝓝 (z x)) := by
    refine ⟨fun x => limUnder atTop fun n => Z n x, ?_⟩
    filter_upwards [h5] with x hx
    exact tendsto_nhds_limUnder hx
  have hlast : ∀ c : ℝ, condExp (⨆ n, G n) P (fun x => cis (c * X x)) =ᵐ[P]
      fun x => charGaussian (c * z x) (c ^ 2 * w x) := by
    intro c
    filter_upwards [hup c, hall c, hlim, hz] with x a1 a2 a3 a4
    have k1 : Tendsto (fun n => (c * Z n x, c ^ 2 * v n x)) atTop (𝓝 (c * z x, c ^ 2 * w x)) :=
      (a4.const_mul c).prodMk_nhds (a3.const_mul _)
    have k2 : Tendsto (fun p : ℝ × ℝ => charGaussian p.1 p.2) (𝓝 (c * z x, c ^ 2 * w x))
        (𝓝 (charGaussian (c * z x) (c ^ 2 * w x))) :=
      IGBlueprint.Lib.N4_5L.continuous_charGaussian.continuousAt
    have k3 : Tendsto (fun n => charGaussian (c * Z n x) (c ^ 2 * v n x)) atTop
        (𝓝 (charGaussian (c * z x) (c ^ 2 * w x))) :=
      Tendsto.comp (f := fun n => (c * Z n x, c ^ 2 * v n x)) k2 k1
    exact tendsto_nhds_unique (a1.congr fun n => a2 n) k3
  refine ⟨z, ?_, hz, hlast⟩
  -- the limit is read from the characters at `c = 1 / (j + 1)`
  have hj : ∀ᵐ x ∂P, ∀ j : ℕ, (condExp (⨆ n, G n) P (fun x => cis (1 / ((j : ℝ) + 1) * X x))) x =
      charGaussian (1 / ((j : ℝ) + 1) * z x) ((1 / ((j : ℝ) + 1)) ^ 2 * w x) :=
    ae_all_iff.2 fun j => hlast (1 / ((j : ℝ) + 1))
  have hy : ∀ j : ℕ, StronglyMeasurable[⨆ n, G n] fun x => ((j : ℝ) + 1) *
      (((condExp (⨆ n, G n) P (fun x => cis (1 / ((j : ℝ) + 1) * X x))) x).im /
        ‖(condExp (⨆ n, G n) P (fun x => cis (1 / ((j : ℝ) + 1) * X x))) x‖) :=
    fun j => sm_ratio stronglyMeasurable_condExp _
  refine ⟨_, sm_lim hy, ?_⟩
  filter_upwards [hj] with x a
  have k : Tendsto (fun j : ℕ => ((j : ℝ) + 1) *
      (((condExp (⨆ n, G n) P (fun x => cis (1 / ((j : ℝ) + 1) * X x))) x).im /
        ‖(condExp (⨆ n, G n) P (fun x => cis (1 / ((j : ℝ) + 1) * X x))) x‖)) atTop (𝓝 (z x)) := by
    refine (sin_scaled (z x)).congr fun j => ?_
    show ((j : ℝ) + 1) * Real.sin (1 / ((j : ℝ) + 1) * z x) = ((j : ℝ) + 1) *
      (((condExp (⨆ n, G n) P (fun x => cis (1 / ((j : ℝ) + 1) * X x))) x).im /
        ‖(condExp (⨆ n, G n) P (fun x => cis (1 / ((j : ℝ) + 1) * X x))) x‖)
    rw [a j, char_sin]
  exact k.limUnder_eq.symm

end IGBlueprint.PrintedIV.Limit
