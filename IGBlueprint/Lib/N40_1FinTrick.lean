import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N40_1FinCont

/-!
# Node 40.1: strands of converging words and fields

`Inp`: a random word (marks `x`), a field `g` with the law of this word given `(κ, x)` on `0 < κ`.
`trick`: if the weights, the marks and the fields converge almost surely, then the localized indicators
of a history event of the strands converge in `L²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N30_2Rec

/-! ### The cutoff -/

/-- One factor of the cutoff. -/
def cf (U : Set ℂ) (r : ℝ) : ℝ := min 1 (Metric.infDist (r : ℂ) Uᶜ)

theorem cf_nonneg (U : Set ℂ) (r : ℝ) : 0 ≤ cf U r := le_min zero_le_one Metric.infDist_nonneg

theorem cf_le (U : Set ℂ) (r : ℝ) : cf U r ≤ 1 := min_le_left _ _

theorem continuous_cf (U : Set ℂ) : Continuous (cf U) :=
  continuous_const.min ((Metric.continuous_infDist_pt _).comp Complex.continuous_ofReal)

theorem cf_pos_iff {U : Set ℂ} (hU : IsOpen U) (hne : Uᶜ.Nonempty) (r : ℝ) :
    0 < cf U r ↔ (r : ℂ) ∈ U := by
  unfold cf
  rw [lt_min_iff, and_iff_right zero_lt_one, ← hU.isClosed_compl.notMem_iff_infDist_pos hne,
    notMem_compl_iff]

/-- A continuous function of the marks which is positive only if they are all in `U`. -/
def cU (U : Set ℂ) (ρ : Side → List ℝ) (x : Mks) : ℝ :=
  (∏ i : Fin (ρ .left).length, cf U (x .left i)) * ∏ i : Fin (ρ .right).length, cf U (x .right i)

variable {U : Set ℂ} {ρ : Side → List ℝ} {δ : ℝ}

theorem cU_nonneg (x : Mks) : 0 ≤ cU U ρ x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => cf_nonneg _ _) (Finset.prod_nonneg fun _ _ => cf_nonneg _ _)

theorem prod_cf_le {n : ℕ} (y : Fin n → ℝ) : ∏ i, cf U (y i) ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => cf_nonneg U (y i)) fun i _ => cf_le U (y i)

theorem cU_le (x : Mks) : cU U ρ x ≤ 1 :=
  mul_le_one_of (prod_cf_le _) (Finset.prod_nonneg fun _ _ => cf_nonneg _ _) (prod_cf_le _)

theorem continuous_cU : Continuous (cU U ρ) := by
  have h : ∀ s (n : ℕ), Continuous fun x : Mks => ∏ i : Fin n, cf U (x s i) := fun s n =>
    continuous_finsetProd _ fun i _ => (continuous_cf U).comp
      ((continuous_apply (i : ℕ)).comp (continuous_apply s))
  exact (h _ _).mul (h _ _)

theorem cU_pos (hU : IsOpen U) (hne : Uᶜ.Nonempty) {x : Mks}
    (h : ∀ s, ∀ i : Fin (ρ s).length, ((x s i : ℝ) : ℂ) ∈ U) : 0 < cU U ρ x :=
  mul_pos (Finset.prod_pos fun i _ => (cf_pos_iff hU hne _).2 (h _ i))
    (Finset.prod_pos fun i _ => (cf_pos_iff hU hne _).2 (h _ i))

theorem cU_zero_of (hU : IsOpen U) (hne : Uᶜ.Nonempty) {x : Mks}
    (h : ¬ ∀ s, ∀ i : Fin (ρ s).length, ((x s i : ℝ) : ℂ) ∈ U) : cU U ρ x = 0 := by
  push Not at h
  obtain ⟨s, i, hi⟩ := h
  have h1 : cf U (x s i) = 0 :=
    le_antisymm (not_lt.1 fun h1 => hi ((cf_pos_iff hU hne _).1 h1)) (cf_nonneg _ _)
  unfold cU
  cases s
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) h1, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) h1, mul_zero]

/-! ### The inputs -/

theorem measurable_wd (δ : ℝ) (ρ : Side → List ℝ) : Measurable fun x : Mks => wd δ ρ x := by
  have h : ∀ s : Side, Measurable fun x : Mks => mk1 (ρ s) (x s) := fun s => by
    refine measurable_list_of fun j => ?_
    by_cases hj : j < (ρ s).length
    · have e : (fun x : Mks => (mk1 (ρ s) (x s))[j]?) = fun x => some (x s j, (ρ s).get ⟨j, hj⟩) := by
        funext x
        unfold mk1
        rw [List.getElem?_ofFn]
        simp [hj]
      rw [e]
      exact measurable_some₁ (((measurable_pi_apply j).comp (measurable_pi_apply s)).prodMk
        measurable_const)
    · have e : (fun x : Mks => (mk1 (ρ s) (x s))[j]?) = fun _ => none := by
        funext x
        unfold mk1
        rw [List.getElem?_ofFn]
        simp [hj]
      rw [e]
      exact measurable_const
  exact measurable_word (measurable_cons measurable_const (h .left))
    (measurable_cons measurable_const (h .right))

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- A weight, random marks, and a field with the law of the word given both, where the weight is
positive. -/
structure Inp (P : Measure Ω) (k δ : ℝ) (ρ : Side → List ℝ) (κ : Ω → ℝ) (x : Ω → Mks)
    (g : Ω → HField) : Prop where
  mκ : AEMeasurable κ P
  mx : AEMeasurable x P
  mg : AEMeasurable g P
  k0 : ∀ ω, 0 ≤ κ ω
  k1 : ∀ ω, κ ω ≤ 1
  fr : Fresh (P.restrict {ω | 0 < κ ω}) k (fun ω => (κ ω, x ω)) (fun p => wd δ ρ p.2) g
  ord : ∀ᵐ ω ∂P, 0 < κ ω → (wd δ ρ (x ω)).ordered ∧ ∀ s, ∀ i : Fin (ρ s).length, x ω s i ≠ 0

/-- The strand. -/
def str (k δ : ℝ) (ρ : Side → List ℝ) (p : Mks × HField) : Stage := sampleStage (k, wd δ ρ p.1, p.2)

theorem measurable_str (k δ : ℝ) (ρ : Side → List ℝ) : Measurable (str k δ ρ) :=
  sampler.1.comp (measurable_const.prodMk (((measurable_wd δ ρ).comp measurable_fst).prodMk
    measurable_snd))

variable {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} {κ : Ω → ℝ} {x : Ω → Mks} {g : Ω → HField}

/-- The indicator of a history event. -/
def ia (t : ℝ≥0) (E : Set Hst) (a : Stage) : ℝ := (Alv t E).indicator (fun _ => 1) a

theorem measurable_ia {t : ℝ≥0} {E : Set Hst} (hE : MeasurableSet E) : Measurable (ia t E) :=
  measurable_const.indicator (measurableSet_Alv t hE)

theorem ia_sq (t : ℝ≥0) (E : Set Hst) (a : Stage) : ia t E a ^ 2 = ia t E a := by
  unfold ia; by_cases h : a ∈ Alv t E <;> simp [h]

theorem ia_mem (t : ℝ≥0) (E : Set Hst) (a : Stage) : 0 ≤ ia t E a ∧ ia t E a ≤ 1 := by
  unfold ia; by_cases h : a ∈ Alv t E <;> simp [h]

theorem lam_field (hk : flowing k) {w : Word} (hw : w.ready) {t : ℝ≥0} {E : Set Hst}
    (hE : MeasurableSet E) (φ : HTest) :
    ∫ y, ((ia t E (sampleStage (k, w, y)) : ℝ) : ℂ) * cexp (I * ((y φ : ℝ) : ℂ)) ∂w.field k =
      Lam k w t E φ := by
  have hG : Measurable fun g : HField => (sampleStage (k, w, g), g) :=
    (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk
      measurable_id
  have hA : MeasurableSet {p : Stage × HField | p.1 ∈ Alv t E} := measurable_fst (measurableSet_Alv t hE)
  unfold Lam
  rw [← sample_law hk hw, ← integral_indicator hA]
  have h1 : AEStronglyMeasurable ({p : Stage × HField | p.1 ∈ Alv t E}.indicator
      fun p => cexp (I * ((p.2 φ : ℝ) : ℂ))) ((w.field k).map fun y => (sampleStage (k, w, y), y)) :=
    ((Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)).const_mul I)).indicator
          hA).aestronglyMeasurable
  rw [integral_map hG.aemeasurable h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases h : sampleStage (k, w, y) ∈ Alv t E <;> simp [ia, h]

theorem norm_term_le (t : ℝ≥0) (E : Set Hst) (a : Stage) (r : ℝ) :
    ‖((ia t E a : ℝ) : ℂ) * cexp (I * ((r : ℝ) : ℂ))‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ia_mem t E a).1]
  exact mul_le_one_of (ia_mem t E a).2 (norm_nonneg _) (N37_3.norm_exp_I_mul_le _)

theorem measurable_term {t : ℝ≥0} {E : Set Hst} (hE : MeasurableSet E) (φ : HTest) :
    Measurable fun p : Mks × HField => ((ia t E (str k δ ρ p) : ℝ) : ℂ) * cexp (I * ((p.2 φ : ℝ) : ℂ)) :=
  (Complex.measurable_ofReal.comp ((measurable_ia hE).comp (measurable_str k δ ρ))).mul
    (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)).const_mul I))

/-- The tested law of a history event, for all marks. -/
def Lf (k δ : ℝ) (ρ : Side → List ℝ) (t : ℝ≥0) (E : Set Hst) (φ : HTest) (y : Mks) : ℂ :=
  ∫ T, ((ia t E (str k δ ρ (y, T)) : ℝ) : ℂ) * cexp (I * ((T φ : ℝ) : ℂ)) ∂(wd δ ρ y).field k

theorem Lf_eq (hk : flowing k) {y : Mks} (hw : (wd δ ρ y).ready) {t : ℝ≥0} {E : Set Hst}
    (hE : MeasurableSet E) (φ : HTest) : Lf k δ ρ t E φ y = Lam k (wd δ ρ y) t E φ :=
  lam_field hk hw hE φ

theorem measurable_Lf {t : ℝ≥0} {E : Set Hst} (hE : MeasurableSet E) (φ : HTest) :
    Measurable (Lf k δ ρ t E φ) :=
  ((measurable_term hE φ).stronglyMeasurable.integral_kernel_prod_right'
    (κ := fk k (wd δ ρ) (measurable_wd δ ρ))).measurable

theorem norm_Lf_le (t : ℝ≥0) (E : Set Hst) (φ : HTest) (y : Mks) : ‖Lf k δ ρ t E φ y‖ ≤ 1 := by
  have := N7_1F.isProb_word k (wd δ ρ y)
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y => norm_term_le _ _ _ _)).trans ?_
  simp

instance countable_side : Countable Side :=
  ⟨⟨fun s => match s with | .left => 0 | .right => 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩

/-- The weight in the unit interval. -/
def clamp (r : ℝ) : ℝ := max 0 (min r 1)

theorem clamp_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clamp r = r := by
  unfold clamp; rw [min_eq_left h1, max_eq_right h0]

theorem clamp_mem (r : ℝ) : 0 ≤ clamp r ∧ clamp r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The integral of a localized term through the conditional law. -/
theorem Inp.ker (h : Inp P k δ ρ κ x g) {f : Mks → ℂ}
    (hf : Measurable f) (hfb : ∀ y, ‖f y‖ ≤ 1) {t : ℝ≥0} {E : Set Hst} (hE : MeasurableSet E)
    (φ : HTest) :
    ∫ ω, ((κ ω ^ 2 : ℝ) : ℂ) * f (x ω) * (((ia t E (str k δ ρ (x ω, g ω)) : ℝ) : ℂ) *
        cexp (I * ((g ω φ : ℝ) : ℂ))) ∂P =
      ∫ ω, ((κ ω ^ 2 : ℝ) : ℂ) * f (x ω) * Lf k δ ρ t E φ (x ω) ∂P := by
  have hz : ∀ {F : Ω → ℂ}, (∀ ω, κ ω = 0 → F ω = 0) → ∫ ω in {ω | 0 < κ ω}, F ω ∂P = ∫ ω, F ω ∂P :=
    fun hF => setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω =>
      hF ω (le_antisymm (not_lt.1 hω) (h.k0 ω))
  rw [← hz (fun ω hω => by simp [hω]), ← hz (fun ω hω => by simp [hω])]
  set F : (ℝ × Mks) × HField → ℂ := fun p => ((clamp p.1.1 ^ 2 : ℝ) : ℂ) * f p.1.2 *
    (((ia t E (str k δ ρ (p.1.2, p.2)) : ℝ) : ℂ) * cexp (I * ((p.2 φ : ℝ) : ℂ))) with hFdef
  have hc : Measurable clamp := measurable_const.max (measurable_id.min measurable_const)
  have hFm : Measurable F :=
    ((Complex.measurable_ofReal.comp ((hc.comp (measurable_fst.comp measurable_fst)).pow_const 2)).mul
      (hf.comp (measurable_snd.comp measurable_fst))).mul
        ((measurable_term hE φ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hb : ∀ p, ‖F p‖ ≤ 1 := fun p => by
    simp only [hFdef]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_one_of (mul_le_one_of (pow_le_one₀ (clamp_mem _).1 (clamp_mem _).2) (norm_nonneg _)
      (hfb _)) (norm_nonneg _) (norm_term_le _ _ _ _)
  have h1 := h.fr.int hFm hb
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h1.trans (integral_congr_ae ?_))
  · simp only [hFdef, clamp_eq (h.k0 ω) (h.k1 ω)]
  · refine ae_of_all _ fun ω => ?_
    simp only [hFdef, clamp_eq (h.k0 ω) (h.k1 ω)]
    rw [integral_const_mul]
    rfl

/-! ### Converging inputs -/

/-- Weights, marks and fields which converge almost surely where the limit weight is positive. -/
structure Dat (P : Measure Ω) (k δ : ℝ) (ρ : Side → List ℝ) (κ : Ω → ℝ) (x : Ω → Mks) (g : Ω → HField)
    (κn : ℕ → Ω → ℝ) (xn : ℕ → Ω → Mks) (gn : ℕ → Ω → HField) : Prop where
  h0 : Inp P k δ ρ κ x g
  hn : ∀ n, Inp P k δ ρ (κn n) (xn n) (gn n)
  ck : ∀ᵐ ω ∂P, Tendsto (fun n => κn n ω) atTop (𝓝 (κ ω))
  cx : ∀ᵐ ω ∂P, 0 < κ ω → ∀ s i, Tendsto (fun n => xn n ω s i) atTop (𝓝 (x ω s i))
  cg : ∀ᵐ ω ∂P, 0 < κ ω → ∀ φ : HTest, Tendsto (fun n => gn n ω φ) atTop (𝓝 (g ω φ))

variable {κn : ℕ → Ω → ℝ} {xn : ℕ → Ω → Mks} {gn : ℕ → Ω → HField}

/-- **The localized integrals converge.** -/
theorem Dat.ker_tendsto (h : Dat P k δ ρ κ x g κn xn gn) (hk : flowing k) (hδ : |δ| < 2)
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) {f : Mks → ℂ} (hf : Continuous f) (hfb : ∀ y, ‖f y‖ ≤ 1)
    {t : ℝ≥0} {E : Set Hst} (hE : MeasurableSet E) (hEU : E ⊆ Avd U) (φ : HTest) :
    Tendsto (fun n => ∫ ω, ((κn n ω ^ 2 : ℝ) : ℂ) * (((cU U ρ (xn n ω) : ℝ) : ℂ) * f (xn n ω)) *
        (((ia t E (str k δ ρ (xn n ω, gn n ω)) : ℝ) : ℂ) * cexp (I * ((gn n ω φ : ℝ) : ℂ))) ∂P) atTop
      (𝓝 (∫ ω, ((κ ω ^ 2 : ℝ) : ℂ) * (((cU U ρ (x ω) : ℝ) : ℂ) * f (x ω)) *
        (((ia t E (str k δ ρ (x ω, g ω)) : ℝ) : ℂ) * cexp (I * ((g ω φ : ℝ) : ℂ))) ∂P)) := by
  have hf' : Continuous fun y : Mks => ((cU U ρ y : ℝ) : ℂ) * f y :=
    (Complex.continuous_ofReal.comp continuous_cU).mul hf
  have hfb' : ∀ y : Mks, ‖((cU U ρ y : ℝ) : ℂ) * f y‖ ≤ 1 := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cU_nonneg y)]
    exact mul_le_one_of (cU_le y) (norm_nonneg _) (hfb y)
  have e := fun n => (h.hn n).ker (t := t) hf'.measurable hfb' hE φ
  simp_rw [e]
  rw [h.h0.ker hf'.measurable hfb' hE φ]
  have hb : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ y, ‖((r ^ 2 : ℝ) : ℂ) * (((cU U ρ y : ℝ) : ℂ) * f y) *
      Lf k δ ρ t E φ y‖ ≤ r ^ 2 := fun {r} h0 h1 y => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_assoc]
    exact mul_le_of_le_one_right (sq_nonneg _) (mul_le_one_of (hfb' y) (norm_nonneg _) (norm_Lf_le _ _ _ _))
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
    (fun n => ae_of_all _ fun ω => (hb ((h.hn n).k0 ω) ((h.hn n).k1 ω) _).trans
      (pow_le_one₀ ((h.hn n).k0 ω) ((h.hn n).k1 ω))) ?_
  · exact (((Complex.measurable_ofReal.comp_aemeasurable ((h.hn n).mκ.pow_const 2)).mul
      (hf'.measurable.comp_aemeasurable (h.hn n).mx)).mul
        ((measurable_Lf hE φ).comp_aemeasurable (h.hn n).mx)).aestronglyMeasurable
  have ho : ∀ᵐ ω ∂P, ∀ n, 0 < κn n ω → (wd δ ρ (xn n ω)).ordered ∧
      ∀ s, ∀ i : Fin (ρ s).length, xn n ω s i ≠ 0 := ae_all_iff.2 fun n => (h.hn n).ord
  filter_upwards [h.ck, h.cx, h.h0.ord, ho] with ω c1 c2 c3 c4
  by_cases hκ : κ ω = 0
  · rw [hκ] at c1 ⊢
    have h2 : Tendsto (fun n => κn n ω ^ 2) atTop (𝓝 0) := by simpa using c1.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, zero_mul]
    exact squeeze_zero_norm (fun n => hb ((h.hn n).k0 ω) ((h.hn n).k1 ω) _) h2
  have hpos : 0 < κ ω := lt_of_le_of_ne (h.h0.k0 ω) (Ne.symm hκ)
  have c2' : Tendsto (fun n => xn n ω) atTop (𝓝 (x ω)) :=
    tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun i => c2 hpos s i
  have h3 : Tendsto (fun n => ((κn n ω ^ 2 : ℝ) : ℂ) * (((cU U ρ (xn n ω) : ℝ) : ℂ) * f (xn n ω))) atTop
      (𝓝 (((κ ω ^ 2 : ℝ) : ℂ) * (((cU U ρ (x ω) : ℝ) : ℂ) * f (x ω)))) :=
    ((Complex.continuous_ofReal.tendsto _).comp (c1.pow 2)).mul ((hf'.tendsto _).comp c2')
  by_cases hxU : ∀ s, ∀ i : Fin (ρ s).length, ((x ω s i : ℝ) : ℂ) ∈ U
  · refine h3.mul ?_
    obtain ⟨c5, c6⟩ := c3 hpos
    rw [Lf_eq hk (ready_wd hδ c5 c6) hE φ]
    -- the marks are ordered eventually
    set y : ℕ → Mks := fun n => if 0 < κn n ω then xn n ω else x ω with hy
    have hev : ∀ᶠ n in atTop, 0 < κn n ω := c1.eventually (lt_mem_nhds hpos)
    have hyt : ∀ s, ∀ i : Fin (ρ s).length, Tendsto (fun n => y n s i) atTop (𝓝 (x ω s i)) := fun s i =>
      (c2 hpos s i).congr' (hev.mono fun n hn => by simp only [hy, hn, ↓reduceIte])
    have hyo : ∀ n, (wd δ ρ (y n)).ordered := fun n => by
      by_cases hn : 0 < κn n ω
      · simp only [hy, hn, ↓reduceIte]; exact (c4 n hn).1
      · simp only [hy, hn, ↓reduceIte]; exact c5
    refine (lam_tendsto hk.1 hδ c6 c5 hyo hyt hU hxU hE hEU φ).congr' (hev.mono fun n hn => ?_)
    simp only [hy, hn, ↓reduceIte]
    exact (Lf_eq hk (ready_wd hδ (c4 n hn).1 (c4 n hn).2) hE φ).symm
  · have h4 : cU U ρ (x ω) = 0 := cU_zero_of hU hne hxU
    rw [h4] at h3 ⊢
    simp only [Complex.ofReal_zero, zero_mul, mul_zero] at h3 ⊢
    refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h3)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_Lf_le _ _ _ _)

/-- The localized indicator. -/
def loc (k δ : ℝ) (ρ : Side → List ℝ) (U : Set ℂ) (t : ℝ≥0) (E : Set Hst) (p : Mks × HField) : ℝ :=
  cU U ρ p.1 * ia t E (str k δ ρ p)

theorem measurable_loc {t : ℝ≥0} {E : Set Hst} (hE : MeasurableSet E) : Measurable (loc k δ ρ U t E) :=
  (continuous_cU.measurable.comp measurable_fst).mul ((measurable_ia hE).comp (measurable_str k δ ρ))

theorem loc_mem (t : ℝ≥0) (E : Set Hst) (p : Mks × HField) : 0 ≤ loc k δ ρ U t E p ∧ loc k δ ρ U t E p ≤ 1 :=
  ⟨mul_nonneg (cU_nonneg _) (ia_mem _ _ _).1, mul_le_one_of (cU_le _) (ia_mem _ _ _).1 (ia_mem _ _ _).2⟩

/-- **The localized indicators converge in `L²`.** -/
theorem Dat.trick (h : Dat P k δ ρ κ x g κn xn gn) (hk : flowing k) (hδ : |δ| < 2)
    (hU : IsOpen U) (hne : Uᶜ.Nonempty) {t : ℝ≥0} {E : Set Hst} (hE : MeasurableSet E) (hEU : E ⊆ Avd U) :
    Tendsto (fun n => ∫ ω, (κn n ω * loc k δ ρ U t E (xn n ω, gn n ω) -
      κ ω * loc k δ ρ U t E (x ω, g ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  have hl := measurable_loc (k := k) (δ := δ) (ρ := ρ) (U := U) (t := t) hE
  have hXm : AEMeasurable (fun ω => (x ω, g ω)) P := h.h0.mx.prodMk h.h0.mg
  have hXn : ∀ n, AEMeasurable (fun ω => (xn n ω, gn n ω)) P := fun n => (h.hn n).mx.prodMk (h.hn n).mg
  have hb1 : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ p, |r * loc k δ ρ U t E p| ≤ 1 := fun h0 h1 p => by
    rw [abs_of_nonneg (mul_nonneg h0 (loc_mem _ _ _).1)]
    exact mul_le_one_of h1 (loc_mem _ _ _).1 (loc_mem _ _ _).2
  refine l2_limit (X := fun ω => (x ω, g ω)) hXm h.h0.mκ h.h0.k0 h.h0.k1 hl
    (fun p => by rw [abs_of_nonneg (loc_mem _ _ _).1]; exact (loc_mem _ _ _).2)
    (fun n => (h.hn n).mκ.mul (hl.comp_aemeasurable (hXn n)))
    (fun n ω => hb1 ((h.hn n).k0 ω) ((h.hn n).k1 ω) _) ?_ fun J b φ => ?_
  · have h1 := h.ker_tendsto (t := t) hk hδ hU hne (f := fun y => ((cU U ρ y : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp continuous_cU) (fun y => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cU_nonneg y)]; exact cU_le y) hE hEU 0
    have e : ∀ (r : ℝ) (y : Mks) (T : HField), ((r ^ 2 : ℝ) : ℂ) *
        (((cU U ρ y : ℝ) : ℂ) * ((cU U ρ y : ℝ) : ℂ)) * (((ia t E (str k δ ρ (y, T)) : ℝ) : ℂ) *
          cexp (I * ((T 0 : ℝ) : ℂ))) = (((r * loc k δ ρ U t E (y, T)) ^ 2 : ℝ) : ℂ) := fun r y T => by
      have e1 : T 0 = 0 := map_zero T
      rw [e1, loc, mul_pow, mul_pow, ia_sq]
      push_cast
      rw [mul_zero, Complex.exp_zero]
      ring
    simp only [e, integral_complex_ofReal] at h1
    exact (Complex.continuous_re.tendsto _).comp h1
  · set f : Mks → ℂ := fun y => cexp (I * ((∑ j ∈ J, b j * y j.1 j.2 : ℝ) : ℂ)) with hf
    have hfc : Continuous f := by
      refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)))
      exact (continuous_apply j.2).comp (continuous_apply j.1)
    have h1 := h.ker_tendsto (t := t) hk hδ hU hne hfc (fun y => N37_3.norm_exp_I_mul_le _) hE hEU φ
    have e : ∀ (r : ℝ) (y : Mks) (T : HField), ((r ^ 2 : ℝ) : ℂ) *
        (((cU U ρ y : ℝ) : ℂ) * f y) * (((ia t E (str k δ ρ (y, T)) : ℝ) : ℂ) *
          cexp (I * ((T φ : ℝ) : ℂ))) = ((r * loc k δ ρ U t E (y, T) * r : ℝ) : ℂ) *
            cexp (I * ((chr J b φ (y, T) : ℝ) : ℂ)) := fun r y T => by
      have e1 : cexp (I * ((chr J b φ (y, T) : ℝ) : ℂ)) = f y * cexp (I * ((T φ : ℝ) : ℂ)) := by
        rw [hf, ← Complex.exp_add, chr]
        push_cast
        ring_nf
      rw [e1, loc]
      push_cast
      ring
    simp only [e] at h1
    -- replace the weight and the character of the limit by those of the index
    refine tendsto_of_tendsto_of_dist h1 ?_
    set c : ℝ → Mks × HField → ℂ := fun r p => (r : ℂ) * cexp (I * ((chr J b φ p : ℝ) : ℂ)) with hc
    have hcm : ∀ {r : Ω → ℝ} {X : Ω → Mks × HField}, AEMeasurable r P → AEMeasurable X P →
        AEStronglyMeasurable (fun ω => c (r ω) (X ω)) P := fun hr hX =>
      ((Complex.measurable_ofReal.comp_aemeasurable hr).mul (Complex.measurable_exp.comp_aemeasurable
        ((Complex.measurable_ofReal.comp_aemeasurable
          ((measurable_chr J b φ).comp_aemeasurable hX)).const_mul I))).aestronglyMeasurable
    have hcb : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → ∀ p, ‖c r p‖ ≤ r := fun h0 h1 p => by
      rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_right h0 (N37_3.norm_exp_I_mul_le _)
    have hd : Tendsto (fun n => ∫ ω, ‖c (κn n ω) (xn n ω, gn n ω) - c (κ ω) (x ω, g ω)‖ ∂P) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ∫ ω, ‖c (κn n ω) (xn n ω, gn n ω) - c (κ ω) (x ω, g ω)‖ ∂P) atTop
          (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => 2) (fun n =>
          ((hcm (h.hn n).mκ (hXn n)).sub (hcm h.h0.mκ hXm)).norm) (integrable_const _)
          (fun n => ae_of_all _ fun ω => ?_) ?_
        · rw [norm_norm]
          refine (norm_sub_le _ _).trans ?_
          have a1 := (hcb ((h.hn n).k0 ω) ((h.hn n).k1 ω) (xn n ω, gn n ω)).trans ((h.hn n).k1 ω)
          have a2 := (hcb (h.h0.k0 ω) (h.h0.k1 ω) (x ω, g ω)).trans (h.h0.k1 ω)
          linarith
        · filter_upwards [h.ck, h.cx, h.cg] with ω c1 c2 c3
          rw [← tendsto_zero_iff_norm_tendsto_zero, ← sub_self (c (κ ω) (x ω, g ω))]
          refine Tendsto.sub_const ?_ _
          by_cases hκ : κ ω = 0
          · have e0 : c (κ ω) (x ω, g ω) = 0 := by rw [hc, hκ]; simp
            rw [e0]
            rw [hκ] at c1
            exact squeeze_zero_norm (fun n => hcb ((h.hn n).k0 ω) ((h.hn n).k1 ω) _) c1
          · have hpos : 0 < κ ω := lt_of_le_of_ne (h.h0.k0 ω) (Ne.symm hκ)
            refine ((Complex.continuous_ofReal.tendsto _).comp c1).mul ((Complex.continuous_exp.tendsto _).comp
              (((Complex.continuous_ofReal.tendsto _).comp ?_).const_mul I))
            exact (c3 hpos φ).add (tendsto_finsetSum _ fun j _ => (c2 hpos j.1 j.2).const_mul _)
      simpa using h2
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hd
    have hZm : AEStronglyMeasurable (fun ω => ((κn n ω * loc k δ ρ U t E (xn n ω, gn n ω) : ℝ) : ℂ)) P :=
      (Complex.measurable_ofReal.comp_aemeasurable ((h.hn n).mκ.mul
        (hl.comp_aemeasurable (hXn n)))).aestronglyMeasurable
    have hZb : ∀ ω, ‖((κn n ω * loc k δ ρ U t E (xn n ω, gn n ω) : ℝ) : ℂ)‖ ≤ 1 := fun ω => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hb1 ((h.hn n).k0 ω) ((h.hn n).k1 ω) _
    have hi : ∀ {r : Ω → ℝ} {X : Ω → Mks × HField}, AEMeasurable r P → AEMeasurable X P →
        (∀ ω, 0 ≤ r ω) → (∀ ω, r ω ≤ 1) → Integrable (fun ω =>
          ((κn n ω * loc k δ ρ U t E (xn n ω, gn n ω) : ℝ) : ℂ) * c (r ω) (X ω)) P := fun hr hX h0 h1 => by
      refine (integrable_const (1 : ℝ)).mono' (hZm.mul (hcm hr hX)) (ae_of_all _ fun ω => ?_)
      rw [norm_mul]
      exact mul_le_one_of (hZb ω) (norm_nonneg _) ((hcb (h0 ω) (h1 ω) _).trans (h1 ω))
    have e2 : ∀ (r : ℝ) (ω : Ω) (p : Mks × HField),
        ((κn n ω * loc k δ ρ U t E (xn n ω, gn n ω) * r : ℝ) : ℂ) * cexp (I * ((chr J b φ p : ℝ) : ℂ)) =
          ((κn n ω * loc k δ ρ U t E (xn n ω, gn n ω) : ℝ) : ℂ) * c r p := fun r ω p => by
      rw [hc]; push_cast; ring
    simp only [e2]
    rw [dist_eq_norm, ← integral_sub (hi (h.hn n).mκ (hXn n) (h.hn n).k0 (h.hn n).k1)
      (hi h.h0.mκ hXm h.h0.k0 h.h0.k1)]
    refine norm_integral_le_of_norm_le ((integrable_const (2 : ℝ)).mono'
      ((hcm (h.hn n).mκ (hXn n)).sub (hcm h.h0.mκ hXm)).norm (ae_of_all _ fun ω => ?_))
      (ae_of_all _ fun ω => ?_)
    · rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      have a1 := (hcb ((h.hn n).k0 ω) ((h.hn n).k1 ω) (xn n ω, gn n ω)).trans ((h.hn n).k1 ω)
      have a2 := (hcb (h.h0.k0 ω) (h.h0.k1 ω) (x ω, g ω)).trans (h.h0.k1 ω)
      linarith
    · rw [← mul_sub, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hZb ω)

end IGBlueprint.Lib.N40_1Fin
