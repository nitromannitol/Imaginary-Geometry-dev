import IGBlueprint.Laws
import IGBlueprint.Lib.N11_4Rdd2Law
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Node 11.4: the data of the three pieces put together

`Pack`: the references, the three log factors, the two good sets and the way a label is read back, for one copy. `Pack.B` is
the law of the record, `Pack.L` the kernel of the missing ends, `Pack.T` the good set of pairs (walks, label).
* `mass_le`, `le_mass`: the bounds of the mass of `L`;
* `near`: at two points of `T` with the same references and close factors the two values of `L` are close. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdd2

/-- Two weights of one measure of mass at most one, pushed by one map. -/
theorem tv_le {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω) (h1 : μ univ ≤ 1) {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) {K δ : ℝ} (fK : ∀ x, |f x| ≤ K) (gK : ∀ x, |g x| ≤ K)
    (hδ : ∀ᵐ x ∂μ, |f x - g x| ≤ δ) {F : Ω → E} (hF : Measurable F) :
    tv ((μ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))).map F)
      ((μ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))).map F) ≤ Real.exp K * |δ| := by
  have : IsFiniteMeasure μ := ⟨h1.trans_lt ENNReal.one_lt_top⟩
  have ex : ∀ a b : ℝ, a ≤ K → b ≤ K → |Real.exp a - Real.exp b| ≤ Real.exp K * |a - b| := by
    have key : ∀ x y : ℝ, x ≤ K → y ≤ x → |Real.exp x - Real.exp y| ≤ Real.exp K * |x - y| := by
      intro x y hx hy
      rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hy)), abs_of_nonneg (sub_nonneg.2 hy)]
      have h1 : Real.exp x * ((y - x) + 1) ≤ Real.exp y := by
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le
        rwa [← Real.exp_add, add_sub_cancel] at h
      have h2 : Real.exp x * (x - y) ≤ Real.exp K * (x - y) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (sub_nonneg.2 hy)
      nlinarith
    intro a b ha hb
    rcases le_total b a with h | h
    · exact key a b ha h
    · rw [abs_sub_comm, abs_sub_comm a]; exact key b a hb h
  have int : ∀ {f : Ω → ℝ}, Measurable f → (∀ x, |f x| ≤ K) → Integrable (fun x => Real.exp (f x)) μ := by
    intro f hf fK
    refine Integrable.of_bound (Real.measurable_exp.comp hf).aestronglyMeasurable (Real.exp K)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (fK x))
  have val : ∀ {f : Ω → ℝ}, Measurable f → ∀ S : Set E, MeasurableSet S →
      (((μ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))).map F) S).toReal =
        ∫ x in F ⁻¹' S, Real.exp (f x) ∂μ := by
    intro f hf S hS
    rw [Measure.map_apply hF hS, withDensity_apply _ (hF hS), integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Real.measurable_exp.comp hf).aestronglyMeasurable]
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨S, hS, rfl⟩
  show |(((μ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))).map F) S).toReal -
    (((μ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))).map F) S).toReal| ≤ _
  rw [val hf S hS, val hg S hS, ← integral_sub (int hf fK).integrableOn (int hg gK).integrableOn, ← Real.norm_eq_abs]
  have hb : ∀ᵐ x ∂μ.restrict (F ⁻¹' S), ‖Real.exp (f x) - Real.exp (g x)‖ ≤ Real.exp K * |δ| := by
    refine ae_restrict_of_ae (hδ.mono fun x hx => ?_)
    rw [Real.norm_eq_abs]
    exact (ex _ _ ((le_abs_self _).trans (fK x)) ((le_abs_self _).trans (gK x))).trans
      (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _)) (Real.exp_pos _).le)
  refine (norm_integral_le_of_norm_le_const hb).trans ?_
  rw [measureReal_restrict_apply_univ]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (measureReal_mono (subset_univ _)).trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1))

/-- The references, the factors, the good sets and the reading, for one copy. -/
structure Pack (U B Q O P M C Y E : Type) [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace Q] [MeasurableSpace O]
    [MeasurableSpace P] [MeasurableSpace M] [MeasurableSpace C] [MeasurableSpace Y] [MeasurableSpace E] where
  β : Measure Q
  finβ : IsFiniteMeasure β
  E₁ : Kernel ((U × B) × Q) O
  fin₁ : IsFiniteKernel E₁
  g₁ : (U × B) × (Q × O) → ℝ
  R : Kernel (U × Q) M
  finR : IsFiniteKernel R
  g₂ : ((U × B) × P) × M → ℝ
  T₂ : Set (((U × B) × P) × M)
  E₃ : Kernel ((U × B) × (Q × M)) C
  fin₃ : IsFiniteKernel E₃
  g₃ : (((U × B) × P) × M) × C → ℝ
  T₃ : Set (((U × B) × P) × M)
  fO : Q × O → P
  cr : P → Q
  gl : Q × M → Y
  ps : Y → Q × M
  en : P × C → E
  Ch : Set (Q × M)
  Y₀ : Set Y
  Sg : Set (U × B)
  V : Set U
  K : ℝ
  a : ℝ
  m₁ : Measurable g₁
  m₂ : Measurable g₂
  m₃ : Measurable g₃
  mT₂ : MeasurableSet T₂
  mT₃ : MeasurableSet T₃
  mO : Measurable fO
  mcr : Measurable cr
  mgl : Measurable gl
  mps : Measurable ps
  men : Measurable en
  mCh : MeasurableSet Ch
  mY : MeasurableSet Y₀
  mS : MeasurableSet Sg
  mV : MeasurableSet V
  b₁ : ∀ z, |g₁ z| ≤ K
  b₂ : ∀ z, |g₂ z| ≤ K
  b₃ : ∀ z, |g₃ z| ≤ K
  one₁ : ∀ z, E₁ z univ ≤ 1
  one₃ : ∀ z, E₃ z univ ≤ 1

namespace Pack

variable {U B Q O P M C Y E : Type} [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace Q] [MeasurableSpace O]
  [MeasurableSpace P] [MeasurableSpace M] [MeasurableSpace C] [MeasurableSpace Y] [MeasurableSpace E]
  (X : Pack U B Q O P M C Y E)

instance : IsFiniteMeasure X.β := X.finβ
instance : IsFiniteKernel X.E₁ := X.fin₁
instance : IsFiniteKernel X.R := X.finR
instance : IsFiniteKernel X.E₃ := X.fin₃

/-- The path which belongs to a label and an outside. -/
def path (z : (U × B) × Y) (o : O) : P := X.fO ((X.ps z.2).1, o)

/-- The log factor of the missing ends. -/
def h (z : (U × B) × Y) (ω : O × C) : ℝ :=
  X.g₁ (z.1, ((X.ps z.2).1, ω.1)) + X.g₂ ((z.1, X.path z ω.1), (X.ps z.2).2) +
    X.g₃ (((z.1, X.path z ω.1), (X.ps z.2).2), ω.2)

theorem meas_path : Measurable fun t : ((U × B) × Y) × O => X.path t.1 t.2 := by
  have := X.mO; have := X.mps
  unfold path
  fun_prop

theorem meas_h : Measurable fun t : ((U × B) × Y) × (O × C) => X.h t.1 t.2 := by
  have h1 := X.m₁; have h2 := X.m₂; have h3 := X.m₃; have h4 := X.mps
  have h5 : Measurable fun t : ((U × B) × Y) × (O × C) => X.path t.1 t.2.1 :=
    X.meas_path.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold h
  fun_prop

theorem h_le (z : (U × B) × Y) (ω : O × C) : |X.h z ω| ≤ 3 * X.K := by
  have h1 := abs_add_le (X.g₁ (z.1, ((X.ps z.2).1, ω.1)) + X.g₂ ((z.1, X.path z ω.1), (X.ps z.2).2))
    (X.g₃ (((z.1, X.path z ω.1), (X.ps z.2).2), ω.2))
  have h2 := abs_add_le (X.g₁ (z.1, ((X.ps z.2).1, ω.1))) (X.g₂ ((z.1, X.path z ω.1), (X.ps z.2).2))
  have := X.b₁ (z.1, ((X.ps z.2).1, ω.1)); have := X.b₂ ((z.1, X.path z ω.1), (X.ps z.2).2)
  have := X.b₃ (((z.1, X.path z ω.1), (X.ps z.2).2), ω.2)
  unfold h
  linarith

theorem at₁ : Measurable fun z : (U × B) × Y => (z.1, (X.ps z.2).1) := by have := X.mps; fun_prop
theorem at₃ : Measurable fun z : (U × B) × Y => (z.1, X.ps z.2) := by have := X.mps; fun_prop

/-- The reference of the outside and of the arrival. -/
def Eo : Kernel ((U × B) × Y) (O × C) := (X.E₁.comap _ X.at₁) ×ₖ (X.E₃.comap _ X.at₃)

theorem Eo_apply (z : (U × B) × Y) : X.Eo z = (X.E₁ (z.1, (X.ps z.2).1)).prod (X.E₃ (z.1, X.ps z.2)) := by
  unfold Eo; rw [Kernel.prod_apply]; rfl

instance : IsFiniteKernel X.Eo := by unfold Eo; infer_instance

def dens (z : (U × B) × Y) (ω : O × C) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (X.h z ω))

theorem meas_dens : Measurable (Function.uncurry X.dens) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp X.meas_h)

instance : IsFiniteKernel (X.Eo.withDensity X.dens) :=
  Kernel.isFiniteKernel_withDensity_of_bounded _ (B := ENNReal.ofReal (Real.exp (3 * X.K))) ENNReal.ofReal_ne_top
    fun z ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (X.h_le z ω)))

/-- The missing ends given the label. -/
def ed (z : (U × B) × Y) (ω : O × C) : E := X.en (X.path z ω.1, ω.2)

theorem meas_ed : Measurable fun t : ((U × B) × Y) × (O × C) => X.ed t.1 t.2 :=
  X.men.comp ((X.meas_path.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd))

/-- **The kernel of the missing ends of the redrawn middle.** -/
def L : Kernel ((U × B) × Y) E := (Kernel.id ×ₖ (X.Eo.withDensity X.dens)).map fun t => X.ed t.1 t.2

instance : IsFiniteKernel X.L := Kernel.IsFiniteKernel.map _ _

theorem L_apply (z : (U × B) × Y) : X.L z =
    ((X.Eo z).withDensity fun ω => ENNReal.ofReal (Real.exp (X.h z ω))).map (X.ed z) := by
  unfold L
  rw [Kernel.map_apply _ X.meas_ed, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map X.meas_ed measurable_prodMk_left, Kernel.withDensity_apply _ X.meas_dens]
  rfl

theorem L_lintegral (z : (U × B) × Y) (f : E → ℝ≥0∞) (hf : Measurable f) : ∫⁻ e, f e ∂X.L z =
    ∫⁻ o, ∫⁻ c, ENNReal.ofReal (Real.exp (X.g₁ (z.1, ((X.ps z.2).1, o)))) *
      ENNReal.ofReal (Real.exp (X.g₂ ((z.1, X.path z o), (X.ps z.2).2))) *
      ENNReal.ofReal (Real.exp (X.g₃ (((z.1, X.path z o), (X.ps z.2).2), c))) * f (X.en (X.path z o, c))
        ∂X.E₃ (z.1, X.ps z.2) ∂X.E₁ (z.1, (X.ps z.2).1) := by
  have me : Measurable (X.ed z) := X.meas_ed.comp measurable_prodMk_left
  have md : Measurable fun ω => ENNReal.ofReal (Real.exp (X.h z ω)) := X.meas_dens.comp measurable_prodMk_left
  rw [L_apply, lintegral_map hf me, lintegral_withDensity_eq_lintegral_mul _ md
    (show Measurable fun ω => f (X.ed z ω) from hf.comp me), Eo_apply,
    lintegral_prod _ (md.mul (show Measurable fun ω => f (X.ed z ω) from hf.comp me)).aemeasurable]
  refine lintegral_congr fun o => lintegral_congr fun c => ?_
  show ENNReal.ofReal (Real.exp (X.h z (o, c))) * f (X.ed z (o, c)) = _
  unfold h
  rw [Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  rfl

/-- The law of the label under the references; it sees the record of the walks alone. -/
def BV : Kernel U Y := (((Kernel.const U X.β) ⊗ₖ X.R).restrict X.mCh).map X.gl

instance : IsFiniteKernel X.BV := by unfold BV; exact Kernel.IsFiniteKernel.map _ _

theorem BV_apply (S : U) : X.BV S =
    ((X.β ⊗ₘ (X.R.comap (Prod.mk S) measurable_prodMk_left)).restrict X.Ch).map X.gl := by
  unfold BV
  rw [Kernel.map_apply _ X.mgl, Kernel.restrict_apply, Kernel.compProd_apply_eq_compProd_sectR]
  rfl

open Classical in
/-- **The reference law of the label.** It vanishes at the records where the redrawn chord does not charge the test. -/
def BB : Kernel U Y := Kernel.piecewise X.mV X.BV 0

instance : IsFiniteKernel X.BB := by unfold BB; infer_instance

theorem BB_in {S : U} (h : S ∈ X.V) : X.BB S = X.BV S := by
  classical
  unfold BB; rw [Kernel.piecewise_apply]; simp [h]
theorem BB_out {S : U} (h : S ∉ X.V) : X.BB S = 0 := by
  classical
  unfold BB; rw [Kernel.piecewise_apply]; simp [h]

/-- **The good pairs.** -/
def T : Set ((U × B) × Y) :=
  {z | z.1 ∈ X.Sg ∧ z.2 ∈ X.Y₀ ∧ X.gl (X.ps z.2) = z.2 ∧ X.a ≤ (X.E₁ (z.1, (X.ps z.2).1)).real univ ∧
    X.a ≤ (X.E₃ (z.1, X.ps z.2)).real univ ∧
    ∀ᵐ o ∂X.E₁ (z.1, (X.ps z.2).1), ((z.1, X.path z o), (X.ps z.2).2) ∈ X.T₂ ∩ X.T₃ ∧
      X.cr (X.path z o) = (X.ps z.2).1}

theorem meas_T [StandardBorelSpace Y] [StandardBorelSpace Q] : MeasurableSet X.T := by
  have hp := X.meas_path; have h4 := X.mps; have h5 := X.mgl
  have e1 : MeasurableSet {z : (U × B) × Y | X.gl (X.ps z.2) = z.2} :=
    measurableSet_eq_fun (by fun_prop) measurable_snd
  have e2 : Measurable fun z : (U × B) × Y => (X.E₁ (z.1, (X.ps z.2).1)).real univ :=
    ((X.E₁.measurable_coe MeasurableSet.univ).comp X.at₁).ennreal_toReal
  have e3 : Measurable fun z : (U × B) × Y => (X.E₃ (z.1, X.ps z.2)).real univ :=
    ((X.E₃.measurable_coe MeasurableSet.univ).comp X.at₃).ennreal_toReal
  have h6 := X.mcr
  have m : MeasurableSet {t : ((U × B) × Y) × O | ((t.1.1, X.path t.1 t.2), (X.ps t.1.2).2) ∈ X.T₂ ∩ X.T₃ ∧
      X.cr (X.path t.1 t.2) = (X.ps t.1.2).1}ᶜ :=
    (((X.mT₂.inter X.mT₃).preimage (by fun_prop)).inter
      (measurableSet_eq_fun (h6.comp hp) (by fun_prop))).compl
  have e4 : MeasurableSet {z : (U × B) × Y | ∀ᵐ o ∂X.E₁ (z.1, (X.ps z.2).1),
      ((z.1, X.path z o), (X.ps z.2).2) ∈ X.T₂ ∩ X.T₃ ∧ X.cr (X.path z o) = (X.ps z.2).1} :=
    (Kernel.measurable_kernel_prodMk_left (κ := X.E₁.comap _ X.at₁) m) (measurableSet_singleton 0)
  exact (X.mS.preimage measurable_fst).inter ((X.mY.preimage measurable_snd).inter (e1.inter
    ((measurableSet_le measurable_const e2).inter ((measurableSet_le measurable_const e3).inter e4))))

theorem Eo_real (z : (U × B) × Y) :
    (X.Eo z).real univ = (X.E₁ (z.1, (X.ps z.2).1)).real univ * (X.E₃ (z.1, X.ps z.2)).real univ := by
  rw [Eo_apply, measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]; rfl

theorem Eo_one (z : (U × B) × Y) : X.Eo z univ ≤ 1 := by
  rw [Eo_apply, ← univ_prod_univ, Measure.prod_prod]
  exact mul_le_one' (X.one₁ _) (X.one₃ _)

theorem L_real (z : (U × B) × Y) : (X.L z).real univ = ∫ ω, Real.exp (X.h z ω) ∂X.Eo z := by
  have mh : Measurable (X.h z) := X.meas_h.comp measurable_prodMk_left
  rw [L_apply, measureReal_def, Measure.map_apply
      (show Measurable (X.ed z) from X.meas_ed.comp measurable_prodMk_left) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Real.measurable_exp.comp mh).aestronglyMeasurable]

theorem int_h (z : (U × B) × Y) : Integrable (fun ω => Real.exp (X.h z ω)) (X.Eo z) := by
  have mh : Measurable (X.h z) := X.meas_h.comp measurable_prodMk_left
  refine Integrable.of_bound (Real.measurable_exp.comp mh).aestronglyMeasurable (Real.exp (3 * X.K))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (X.h_le z x))

theorem mass_le (z : (U × B) × Y) : (X.L z).real univ ≤ Real.exp (3 * X.K) := by
  rw [L_real]
  refine (integral_mono (X.int_h z) (integrable_const (Real.exp (3 * X.K))) fun ω =>
    Real.exp_le_exp.2 ((le_abs_self _).trans (X.h_le z ω))).trans ?_
  rw [integral_const, smul_eq_mul]
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using X.Eo_one z)

theorem le_mass (ha : 0 ≤ X.a) {z : (U × B) × Y} (hz : z ∈ X.T) :
    X.a * X.a * Real.exp (-(3 * X.K)) ≤ (X.L z).real univ := by
  rw [L_real]
  refine le_trans ?_ (integral_mono (integrable_const (Real.exp (-(3 * X.K)))) (X.int_h z) fun ω =>
    Real.exp_le_exp.2 (neg_le_of_abs_le (X.h_le z ω)))
  rw [integral_const, smul_eq_mul, X.Eo_real]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hz.2.2.2.1 hz.2.2.2.2.1 ha measureReal_nonneg) (Real.exp_pos _).le

/-- **Two good points with the same references and close factors.** -/
theorem near {z t : (U × B) × Y} (hz : z ∈ X.T) (ht : t ∈ X.T) {δ : ℝ} (hq : (X.ps z.2).1 = (X.ps t.2).1)
    (h1 : ∀ q, X.E₁ (z.1, q) = X.E₁ (t.1, q)) (h1' : ∀ x, |X.g₁ (z.1, x) - X.g₁ (t.1, x)| ≤ δ)
    (h2 : ∀ u, X.cr u = (X.ps z.2).1 → ((z.1, u), (X.ps z.2).2) ∈ X.T₂ → ((t.1, u), (X.ps t.2).2) ∈ X.T₂ →
      |X.g₂ ((z.1, u), (X.ps z.2).2) - X.g₂ ((t.1, u), (X.ps t.2).2)| ≤ δ)
    (ha : 0 < X.a)
    (h3 : ∀ u, X.cr u = (X.ps z.2).1 → ((z.1, u), (X.ps z.2).2) ∈ X.T₃ → ((t.1, u), (X.ps t.2).2) ∈ X.T₃ →
      X.E₃ (z.1, X.ps z.2) = X.E₃ (t.1, X.ps t.2) ∧ ∀ᵐ c ∂X.E₃ (z.1, X.ps z.2),
        |X.g₃ (((z.1, u), (X.ps z.2).2), c) - X.g₃ (((t.1, u), (X.ps t.2).2), c)| ≤ δ) :
    tv (X.L z) (X.L t) ≤ Real.exp (3 * X.K) * |3 * δ| := by
  have hp : ∀ o, X.path t o = X.path z o := fun o => by unfold path; rw [hq]
  have hall : ∀ᵐ o ∂X.E₁ (z.1, (X.ps z.2).1), ((z.1, X.path z o), (X.ps z.2).2) ∈ X.T₂ ∩ X.T₃ ∧
      ((t.1, X.path z o), (X.ps t.2).2) ∈ X.T₂ ∩ X.T₃ ∧ X.cr (X.path z o) = (X.ps z.2).1 := by
    have b := ht.2.2.2.2.2
    rw [← hq, ← h1] at b
    simp only [hp] at b
    filter_upwards [hz.2.2.2.2.2, b] with o x1 x2 using ⟨x1.1, x2.1, x1.2⟩
  have hne : X.E₁ (z.1, (X.ps z.2).1) ≠ 0 := by
    intro h0
    have := hz.2.2.2.1
    rw [h0, measureReal_def] at this
    simp at this
    linarith
  have : (ae (X.E₁ (z.1, (X.ps z.2).1))).NeBot := ae_neBot.2 hne
  obtain ⟨o₀, o1, o2, o3⟩ := hall.exists
  have hE3 := (h3 _ o3 o1.2 o2.2).1
  have hEo : X.Eo t = X.Eo z := by rw [Eo_apply, Eo_apply, hE3, h1, hq]
  have hed : X.ed t = X.ed z := by funext ω; unfold ed; rw [hp]
  rw [L_apply, L_apply, hEo, hed]
  refine tv_le (X.Eo z) (X.Eo_one z) (X.meas_h.comp measurable_prodMk_left) (X.meas_h.comp measurable_prodMk_left)
    (X.h_le z) (X.h_le t) ?_ (X.meas_ed.comp measurable_prodMk_left)
  have mm : MeasurableSet {ω : O × C | |X.h z ω - X.h t ω| ≤ 3 * δ} :=
    by
    have m1 : Measurable (X.h z) := X.meas_h.comp measurable_prodMk_left
    have m2 : Measurable (X.h t) := X.meas_h.comp measurable_prodMk_left
    exact measurableSet_le (continuous_abs.measurable.comp (m1.sub m2)) measurable_const
  rw [Eo_apply]
  refine (Measure.ae_prod_iff_ae_ae mm).2 ?_
  filter_upwards [hall] with o ⟨x1, x2, x3⟩
  filter_upwards [(h3 _ x3 x1.2 x2.2).2] with c hc
  have k1 := h1' ((X.ps z.2).1, o)
  have k2 := h2 _ x3 x1.1 x2.1
  show |X.h z (o, c) - X.h t (o, c)| ≤ 3 * δ
  unfold h
  simp only [hp, ← hq]
  rw [abs_le] at *
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, hc.1, hc.2]

end Pack

end IGBlueprint.Lib.N11_4Rdd2
