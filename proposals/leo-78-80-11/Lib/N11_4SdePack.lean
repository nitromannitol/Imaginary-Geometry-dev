import IGBlueprint.Lib.N11_4SdeDefs
import IGBlueprint.Lib.N11_4SdeLaw

/-!
# Node 11.4, the walk side: the references of the four pieces put together

`Quad`: the data of the four parts for one strand. `Quad.B` is the reference law of the record, `Quad.L` the kernel of the missing
ends, `Quad.T` the good set.
* `mass_le`, `le_mass`: the mass of `L`; the lower bound where the masses of the two references are bounded below;
* `near`: at two good points which match the two values of `L` are close.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N11_4Sde

open IGBlueprint

/-- The data of the four parts; `d` is the log factor of the departure or a version of it. -/
structure Quad where
  Q₁ : DepData
  Q₂ : MidData
  Q₃ : ArrData
  Q₄ : JoinData
  d : View × (Curve × Curve) → ℝ
  en : Curve × Curve → Ends
  K : ℝ
  md : Measurable d
  me : Measurable en
  b₁ : ∀ z, |d z| ≤ K
  b₂ : ∀ z, |Q₂.g z| ≤ K
  b₃ : ∀ z, |Q₃.g z| ≤ K
  one₁ : ∀ z, Q₁.E z univ ≤ 1
  one₃ : ∀ z, Q₃.E z univ ≤ 1

namespace Quad

variable (X : Quad)

/-- The pair which a record is read as. -/
abbrev q (r : Curve) : Curve := (X.Q₄.ps r).1
abbrev m (r : Curve) : Curve := (X.Q₄.ps r).2

/-- The log factor of the missing ends. -/
def f (z : View × Curve) (ω : Curve × Curve) : ℝ :=
  X.d (z.1, (X.q z.2, ω.1)) + X.Q₂.g ((z.1, (X.q z.2, ω.1)), X.m z.2) +
    X.Q₃.g (((z.1, (X.q z.2, ω.1)), X.m z.2), ω.2)

theorem meas_f : Measurable fun t : (View × Curve) × (Curve × Curve) => X.f t.1 t.2 := by
  have h1 := X.md; have h2 := X.Q₂.meas; have h3 := X.Q₃.meas; have h4 := X.Q₄.meas
  unfold f
  fun_prop

theorem meas_f' (z : View × Curve) : Measurable (X.f z) := X.meas_f.comp measurable_prodMk_left

theorem f_le (z : View × Curve) (ω : Curve × Curve) : |X.f z ω| ≤ 3 * X.K := by
  have h1 := abs_add_le (X.d (z.1, (X.q z.2, ω.1)) + X.Q₂.g ((z.1, (X.q z.2, ω.1)), X.m z.2))
    (X.Q₃.g (((z.1, (X.q z.2, ω.1)), X.m z.2), ω.2))
  have h2 := abs_add_le (X.d (z.1, (X.q z.2, ω.1))) (X.Q₂.g ((z.1, (X.q z.2, ω.1)), X.m z.2))
  have := X.b₁ (z.1, (X.q z.2, ω.1)); have := X.b₂ ((z.1, (X.q z.2, ω.1)), X.m z.2)
  have := X.b₃ (((z.1, (X.q z.2, ω.1)), X.m z.2), ω.2)
  unfold f
  linarith

theorem at₁ : Measurable fun z : View × Curve => (z.1, X.q z.2) := by have := X.Q₄.meas; fun_prop
theorem at₃ : Measurable fun z : View × Curve => (z.1, X.Q₄.ps z.2) := by have := X.Q₄.meas; fun_prop

/-- The reference of the two missing pieces. -/
def Eo : Kernel (View × Curve) (Curve × Curve) := (X.Q₁.E.comap _ X.at₁) ×ₖ (X.Q₃.E.comap _ X.at₃)

theorem Eo_apply (z : View × Curve) : X.Eo z = (X.Q₁.E (z.1, X.q z.2)).prod (X.Q₃.E (z.1, X.Q₄.ps z.2)) := by
  unfold Eo; rw [Kernel.prod_apply]; rfl

instance : IsFiniteKernel X.Eo := by unfold Eo; infer_instance

def dens (z : View × Curve) (ω : Curve × Curve) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (X.f z ω))

theorem meas_dens : Measurable (Function.uncurry X.dens) := (Real.measurable_exp.comp X.meas_f).ennreal_ofReal

instance : IsFiniteKernel (X.Eo.withDensity X.dens) :=
  Kernel.isFiniteKernel_withDensity_of_bounded X.Eo (B := ENNReal.ofReal (Real.exp (3 * X.K))) ENNReal.ofReal_ne_top
    fun z ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (X.f_le z ω)))

/-- **The kernel of the missing ends.** -/
def L : Kernel (View × Curve) Ends := (X.Eo.withDensity X.dens).map X.en

instance : IsFiniteKernel X.L := Kernel.IsFiniteKernel.map _ _

theorem L_apply (z : View × Curve) :
    X.L z = ((X.Eo z).withDensity fun ω => ENNReal.ofReal (Real.exp (X.f z ω))).map X.en := by
  unfold L
  rw [Kernel.map_apply _ X.me, Kernel.withDensity_apply _ X.meas_dens]
  rfl

theorem L_lintegral (z : View × Curve) (F : Ends → ℝ≥0∞) (hF : Measurable F) : ∫⁻ e, F e ∂X.L z =
    ∫⁻ o, ∫⁻ c, ENNReal.ofReal (Real.exp (X.d (z.1, (X.q z.2, o)))) *
      ENNReal.ofReal (Real.exp (X.Q₂.g ((z.1, (X.q z.2, o)), X.m z.2))) *
      ENNReal.ofReal (Real.exp (X.Q₃.g (((z.1, (X.q z.2, o)), X.m z.2), c))) * F (X.en (o, c))
        ∂X.Q₃.E (z.1, X.Q₄.ps z.2) ∂X.Q₁.E (z.1, X.q z.2) := by
  have md : Measurable fun ω => ENNReal.ofReal (Real.exp (X.f z ω)) := X.meas_dens.comp measurable_prodMk_left
  have mg : Measurable fun ω => F (X.en ω) := hF.comp X.me
  rw [L_apply, lintegral_map hF X.me, lintegral_withDensity_eq_lintegral_mul _ md mg, Eo_apply,
    lintegral_prod _ (md.mul mg).aemeasurable]
  refine lintegral_congr fun o => lintegral_congr fun c => ?_
  show ENNReal.ofReal (Real.exp (X.f z (o, c))) * F (X.en (o, c)) = _
  unfold f
  rw [Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- **The reference law of the record.** It sees the records of the environment only. -/
def B : Kernel (Curve × Curve) Curve :=
  ((Kernel.id ×ₖ (X.Q₁.β ⊗ₖ X.Q₂.R)).restrict X.Q₄.measCh).map fun t => t.2.1.join t.2.2

theorem meas_gl : Measurable fun t : (Curve × Curve) × (Curve × Curve) => t.2.1.join t.2.2 :=
  CurveMeas.measurable_join.comp measurable_snd

instance : IsFiniteKernel X.B := by unfold B; exact Kernel.IsFiniteKernel.map _ _

theorem B_apply (w : Curve × Curve) : X.B w =
    ((X.Q₁.β w ⊗ₘ (X.Q₂.R.comap (Prod.mk w) measurable_prodMk_left)).restrict {t | (w, t) ∈ X.Q₄.Ch}).map
      fun t => t.1.join t.2 := by
  unfold B
  rw [Kernel.map_apply _ meas_gl, Kernel.restrict_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.restrict_map measurable_prodMk_left X.Q₄.measCh, Measure.map_map meas_gl measurable_prodMk_left,
    Kernel.compProd_apply_eq_compProd_sectR]
  rfl

/-- **The good pairs.** -/
def T : Set (View × Curve) :=
  {z | (z.1.1, X.Q₄.ps z.2) ∈ X.Q₄.Ch ∧ (X.q z.2).join (X.m z.2) = z.2 ∧ z.1 ∈ X.Q₁.T ∧
    ∀ᵐ o ∂X.Q₁.E (z.1, X.q z.2), ((z.1, (X.q z.2, o)), X.m z.2) ∈ X.Q₂.T ∩ X.Q₃.T}

theorem meas_T : MeasurableSet X.T := by
  have h4 := X.Q₄.meas
  have h5 : Measurable fun z : View × Curve => (X.q z.2).join (X.m z.2) :=
    CurveMeas.measurable_join.comp (h4.comp measurable_snd)
  have mm : MeasurableSet {t : (View × Curve) × Curve |
      ((t.1.1, (X.q t.1.2, t.2)), X.m t.1.2) ∈ X.Q₂.T ∩ X.Q₃.T}ᶜ :=
    ((X.Q₂.measT.inter X.Q₃.measT).preimage (by fun_prop)).compl
  exact (X.Q₄.measCh.preimage (by fun_prop)).inter ((measurableSet_eq_fun h5 measurable_snd).inter
    ((X.Q₁.measT.preimage measurable_fst).inter
      ((Kernel.measurable_kernel_prodMk_left (κ := X.Q₁.E.comap _ X.at₁) mm) (measurableSet_singleton 0))))

/-! ### The mass -/

theorem Eo_real (z : View × Curve) :
    (X.Eo z).real univ = (X.Q₁.E (z.1, X.q z.2)).real univ * (X.Q₃.E (z.1, X.Q₄.ps z.2)).real univ := by
  rw [Eo_apply, measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]; rfl

theorem Eo_one (z : View × Curve) : X.Eo z univ ≤ 1 := by
  rw [Eo_apply, ← univ_prod_univ, Measure.prod_prod]
  exact mul_le_one' (X.one₁ _) (X.one₃ _)

theorem L_real (z : View × Curve) : (X.L z).real univ = ∫ ω, Real.exp (X.f z ω) ∂X.Eo z := by
  rw [L_apply, measureReal_def, Measure.map_apply X.me MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Real.measurable_exp.comp (X.meas_f' z)).aestronglyMeasurable]

theorem int_f (z : View × Curve) : Integrable (fun ω => Real.exp (X.f z ω)) (X.Eo z) := by
  refine Integrable.of_bound (Real.measurable_exp.comp (X.meas_f' z)).aestronglyMeasurable (Real.exp (3 * X.K))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (X.f_le z x))

theorem mass_le (z : View × Curve) : (X.L z).real univ ≤ Real.exp (3 * X.K) := by
  rw [L_real]
  refine (integral_mono (X.int_f z) (integrable_const (Real.exp (3 * X.K))) fun ω =>
    Real.exp_le_exp.2 ((le_abs_self _).trans (X.f_le z ω))).trans ?_
  rw [integral_const, smul_eq_mul]
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using X.Eo_one z)

theorem le_mass {z : View × Curve} {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ (X.Q₁.E (z.1, X.q z.2)).real univ)
    (h3 : a ≤ (X.Q₃.E (z.1, X.Q₄.ps z.2)).real univ) : a * a * Real.exp (-(3 * X.K)) ≤ (X.L z).real univ := by
  rw [L_real]
  refine le_trans ?_ (integral_mono (integrable_const (Real.exp (-(3 * X.K)))) (X.int_f z) fun ω =>
    Real.exp_le_exp.2 (neg_le_of_abs_le (X.f_le z ω)))
  rw [integral_const, smul_eq_mul, X.Eo_real]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 ha measureReal_nonneg) (Real.exp_pos _).le

/-! ### Two good points -/

/-- **Two good points which match.** -/
theorem near {A : Scheme} {Φ : Strand A} {R ε : ℝ} (hd : ∀ v ∈ X.Q₁.T, ∀ v' ∈ X.Q₁.T, v.2 = v'.2 →
      (∃ r r', Φ.Match R v.1 v'.1 r r') → (∀ q, X.Q₁.E (v, q) = X.Q₁.E (v', q)) ∧ ∀ u, |X.d (v, u) - X.d (v', u)| ≤ ε)
    (h2 : MidNear X.Q₂ Φ R ε) (h3 : ArrNear X.Q₃ Φ R ε) (h4 : JoinNear X.Q₄ Φ R)
    {z t : View × Curve} (hz : z ∈ X.T) (ht : t ∈ X.T) (he : z.1.2 = t.1.2) (hm : Φ.Match R z.1.1 t.1.1 z.2 t.2) :
    tv (X.L z) (X.L t) ≤ Real.exp (3 * X.K) * |3 * ε| := by
  obtain ⟨z1, z2, z3, z4⟩ := hz
  obtain ⟨t1, t2, t3, t4⟩ := ht
  have hq : X.q z.2 = X.q t.2 := h4 _ _ _ _ z1 t1 hm
  obtain ⟨d1, d2⟩ := hd _ z3 _ t3 he ⟨_, _, hm⟩
  have hm' : Φ.Match R z.1.1 t.1.1 ((X.q z.2).join (X.m z.2)) ((X.q z.2).join (X.m t.2)) := by
    have e2 : (X.q z.2).join (X.m t.2) = t.2 := by rw [hq]; exact t2
    rw [z2, e2]; exact hm
  have hall : ∀ᵐ o ∂X.Q₁.E (z.1, X.q z.2), ((z.1, (X.q z.2, o)), X.m z.2) ∈ X.Q₂.T ∩ X.Q₃.T ∧
      ((t.1, (X.q z.2, o)), X.m t.2) ∈ X.Q₂.T ∩ X.Q₃.T := by
    have b := t4
    rw [← hq, ← d1] at b
    exact z4.and b
  have hE1 : X.Q₁.E (t.1, X.q t.2) = X.Q₁.E (z.1, X.q z.2) := by rw [← hq, ← d1]
  have hEo : X.Eo t = X.Eo z := by
    rw [Eo_apply, Eo_apply, hE1]
    rcases eq_or_ne (X.Q₁.E (z.1, X.q z.2)) 0 with h0 | h0
    · rw [h0, Measure.zero_prod, Measure.zero_prod]
    · have : (ae (X.Q₁.E (z.1, X.q z.2))).NeBot := ae_neBot.2 h0
      obtain ⟨o, o1, o2⟩ := hall.exists
      have h := (h3 _ _ (X.q z.2, o) _ _ o1.2 o2.2 he hm').1
      have e2 : ((X.q z.2, X.m t.2) : Curve × Curve) = X.Q₄.ps t.2 := by rw [hq]
      rw [← e2]
      exact congrArg _ h.symm
  rw [L_apply, L_apply, hEo]
  refine N11_4Rdd2.tv_le (X.Eo z) (X.Eo_one z) (X.meas_f' z) (X.meas_f' t) (X.f_le z) (X.f_le t) ?_ X.me
  have mm : MeasurableSet {ω : Curve × Curve | |X.f z ω - X.f t ω| ≤ 3 * ε} :=
    measurableSet_le (continuous_abs.measurable.comp ((X.meas_f' z).sub (X.meas_f' t))) measurable_const
  rw [Eo_apply]
  refine (Measure.ae_prod_iff_ae_ae mm).2 ?_
  filter_upwards [hall] with o ⟨x1, x2⟩
  filter_upwards [(h3 _ _ (X.q z.2, o) _ _ x1.2 x2.2 he hm').2] with c hc
  have k1 := d2 (X.q z.2, o)
  have k2 := h2 _ _ (X.q z.2, o) _ _ x1.1 x2.1 he hm'
  show |X.f z (o, c) - X.f t (o, c)| ≤ 3 * ε
  unfold f
  simp only [← hq]
  rw [abs_le] at *
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, hc.1, hc.2]

end Quad

end IGBlueprint.Lib.N11_4Sde
