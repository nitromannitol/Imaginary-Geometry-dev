import IGBlueprint.Lib.N39_3FinCm
import IGBlueprint.Lib.N39_3FinLimX
import IGBlueprint.Lib.N39_3FinUni

/-!
# Node 39.3: the field as a mixture of shifted fields

`cv y` is the field of the function of a vector `y` of the energy space. `mix_law`: the pair of the field in `U` and the limit
vector `X` has the law of a free field in `W` with an independent random shift `cv (R h + ∑ x l • y l)`, together with `x`.
`mix_le`: a shift changes a probability by at most twice the norm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {D W U : Window}

/-- The value of the test of a larger window. -/
theorem up_val (hU : U ≤ W) (φ : Test U) (z : ℂ) : asTest W φ z = φ z :=
  congrFun (N2_3.coe_asTest φ (φ.tsupport_subset.trans hU)) z

/-- The field of a vector. -/
def cv (hW : Bornology.IsBounded (points W)) (hn : (points W).Nonempty) (y : EH W) : Fld W := regular W (exists_fn hW hn y).choose

theorem cv_spec (hW : Bornology.IsBounded (points W)) (hn : (points W).Nonempty) (y : EH W) : FnOf W (exists_fn hW hn y).choose y :=
  (exists_fn hW hn y).choose_spec

theorem cv_apply (hW : Bornology.IsBounded (points W)) (hn : (points W).Nonempty) (y : EH W) (φ : Test W) :
    cv hW hn y φ = ⟪rz φ, y⟫ := fn_apply (cv_spec hW hn y) φ

/-- The shift of the mixture. -/
def sh {m : ℕ} (y : Fin m → EH W) (R : Lp (EH W) 2 (gffLaw D 0)) (h : Fld D) (x : EuclideanSpace ℝ (Fin m)) : EH W :=
  R h + ∑ l, x l • y l

/-- The field of the mixture. -/
def mx (hW : Bornology.IsBounded (points W)) (hn : (points W).Nonempty) (U : Window) {m : ℕ} (y : Fin m → EH W)
    (R : Lp (EH W) 2 (gffLaw D 0)) (p : (Fld W × Fld D) × EuclideanSpace ℝ (Fin m)) : Fld U :=
  restrictField U (p.1.1 + cv hW hn (sh y R p.1.2 p.2))

theorem mx_apply (hW : Bornology.IsBounded (points W)) (hn : (points W).Nonempty) (hU : U ≤ W) {m : ℕ} (y : Fin m → EH W)
    (R : Lp (EH W) 2 (gffLaw D 0)) (p : (Fld W × Fld D) × EuclideanSpace ℝ (Fin m)) (φ : Test U) :
    mx hW hn U y R p φ = p.1.1 (asTest W φ) + (⟪rz (asTest W φ), R p.1.2⟫ + ∑ l, p.2 l * ⟪rz (asTest W φ), y l⟫) := by
  unfold mx
  rw [N2_3R.restrictField_apply hU]
  change p.1.1 (asTest W φ) + cv hW hn (sh y R p.1.2 p.2) (asTest W φ) = _
  rw [cv_apply, sh, inner_add_right, inner_sum]
  congr 2
  exact Finset.sum_congr rfl fun l _ => real_inner_smul_right (rz (asTest W φ)) (y l) (p.2 l)

theorem meas_co {m : ℕ} (l : Fin m) : Measurable fun x : EuclideanSpace ℝ (Fin m) => x l :=
  (measurable_pi_apply l).comp (WithLp.measurable_ofLp 2 (Fin m → ℝ))

theorem meas_mx (hW : Bornology.IsBounded (points W)) (hn : (points W).Nonempty) (hU : U ≤ W) {m : ℕ} (y : Fin m → EH W)
    (R : Lp (EH W) 2 (gffLaw D 0)) : Measurable (mx hW hn U y R) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [mx_apply hW hn hU]
  have h1 : Measurable fun h : Fld D => ⟪rz (asTest W φ), R h⟫ :=
    (stronglyMeasurable_const.inner (Lp.stronglyMeasurable R)).measurable
  refine ((N25_2.measurable_eval _).comp (measurable_fst.comp measurable_fst)).add
    ((h1.comp (measurable_snd.comp measurable_fst)).add ?_)
  exact Finset.measurable_sum _ fun l _ => ((meas_co l).comp measurable_snd).mul_const _

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem charG_add (a b : ℝ) : charGaussian 0 a * charGaussian 0 b = charGaussian 0 (a + b) := by
  unfold charGaussian
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **The mixture.** -/
theorem mix_law (hD : Bornology.IsBounded (points D)) (hW : Bornology.IsBounded (points W)) (hn : (points W).Nonempty)
    (hnD : (points D).Nonempty) (hU : U ≤ W) (hWD : W ≤ D) {m : ℕ} {e : Fin m → EH D} (y : Fin m → EH W) (R : Lp (EH W) 2 (gffLaw D 0)) (q : Test U → EH D)
    (h1 : ∀ φ : Test U, ∀ᵐ h ∂gffLaw D 0, ⟪rz (asTest W φ), R h⟫ = Iso (adm_bdd hD) hnD (q φ) h)
    (h2 : ∀ (φ : Test U) (t : Fin m → ℝ), ‖rz (asTest D φ) + ∑ l, t l • e l‖ ^ 2 =
      ‖rz (asTest W φ)‖ ^ 2 + ‖q φ‖ ^ 2 + ∑ l, (t l + ⟪rz (asTest W φ), y l⟫) ^ 2)
    {X : Fld D → EuclideanSpace ℝ (Fin m)} (hX : Measurable X)
    (hXe : ∀ᵐ h ∂gffLaw D 0, ∀ i, X h i = Iso (adm_bdd hD) hnD (e i) h) :
    (gffLaw D 0).map (fun h => (restrictField U h, X h)) =
      (((gffLaw W 0).prod (gffLaw D 0)).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))).map fun p => (mx hW hn U y R p, p.2) := by
  have hA := adm_bdd hD
  have p1 := prob_zero hA
  have p2 := prob_zero (adm_bdd hW)
  have hm1 : Measurable fun h : Fld D => (restrictField U h, X h) := (N2_3R.measurable_restrictField (hU.trans hWD)).prodMk hX
  have hm2 : Measurable fun p : (Fld W × Fld D) × EuclideanSpace ℝ (Fin m) => (mx hW hn U y R p, p.2) :=
    (meas_mx hW hn hU y R).prodMk measurable_snd
  have p3 := (Measure.isProbabilityMeasure_map_iff (μ := gffLaw D 0) hm1.aemeasurable).2 inferInstance
  have p4 := (Measure.isProbabilityMeasure_map_iff
    (μ := ((gffLaw W 0).prod (gffLaw D 0)).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))) hm2.aemeasurable).2 inferInstance
  refine joint_ext fun φ t => ?_
  have hc : Measurable fun p : Fld U × EuclideanSpace ℝ (Fin m) => cis (p.1 φ + ⟪t, p.2⟫) :=
    cont_cis.measurable.comp (((N25_2.measurable_eval φ).comp measurable_fst).add (measurable_snd.const_inner))
  rw [integral_map hm1.aemeasurable hc.aestronglyMeasurable, integral_map hm2.aemeasurable hc.aestronglyMeasurable]
  -- the left side
  have hL : ∫ h, cis (restrictField U h φ + ⟪t, X h⟫) ∂gffLaw D 0 = charGaussian 0 (‖rz (asTest D φ) + ∑ l, t l • e l‖ ^ 2) := by
    rw [← iso_char hA hnD]
    refine integral_congr_ae ?_
    rw [map_add]
    filter_upwards [Lp.coeFn_add (Iso hA hnD (rz (asTest D φ))) (Iso hA hnD (∑ l, t l • e l)), iso_rz hA hnD (asTest D φ),
      iso_sum hA hnD e t Finset.univ, hXe] with h a1 a2 a3 a4
    rw [a1, Pi.add_apply, a2, a3, N2_3R.restrictField_apply (hU.trans hWD)]
    congr 2
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [a4]
    exact mul_comm _ _
  -- the right side
  let t' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun l => t l + ⟪rz (asTest W φ), y l⟫
  have e1 : ∀ p : (Fld W × Fld D) × EuclideanSpace ℝ (Fin m), cis (mx hW hn U y R p φ + ⟪t, p.2⟫) =
      (cis (p.1.1 (asTest W φ)) * cis ⟪rz (asTest W φ), R p.1.2⟫) * cis ⟪p.2, t'⟫ := fun p => by
    rw [mx_apply hW hn hU, ← cis_add, ← cis_add]
    congr 1
    have : ⟪p.2, t'⟫ = ∑ l, p.2 l * ⟪rz (asTest W φ), y l⟫ + ⟪t, p.2⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      change (t l + ⟪rz (asTest W φ), y l⟫) * p.2 l = p.2 l * _ + p.2 l * t l
      ring
    rw [this]; ring
  have g1 : ∫ k : Fld W, cis (k (asTest W φ)) ∂gffLaw W 0 = charGaussian 0 (‖rz (asTest W φ)‖ ^ 2) := by
    rw [← iso_char (adm_bdd hW) hn]
    exact integral_congr_ae ((iso_rz (adm_bdd hW) hn _).mono fun h hh => (congrArg cis hh).symm)
  have g2 : ∫ h, cis ⟪rz (asTest W φ), R h⟫ ∂gffLaw D 0 = charGaussian 0 (‖q φ‖ ^ 2) := by
    rw [← iso_char hA hnD]
    exact integral_congr_ae ((h1 φ).mono fun h hh => congrArg cis hh)
  have g3 : ∫ x, cis ⟪x, t'⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = charGaussian 0 (‖t'‖ ^ 2) := by
    have := charFun_stdGaussian (E := EuclideanSpace ℝ (Fin m)) t'
    rw [charFun_apply] at this
    refine this.trans ?_
    unfold charGaussian
    push_cast
    congr 1
    ring
  refine hL.trans (Eq.trans ?_ (integral_congr_ae (.of_forall fun p => (e1 p).symm)))
  rw [integral_prod_mul (fun q : Fld W × Fld D => cis (q.1 (asTest W φ)) * cis ⟪rz (asTest W φ), R q.2⟫) fun x => cis ⟪x, t'⟫,
    integral_prod_mul (fun k : Fld W => cis (k (asTest W φ))) fun h => cis ⟪rz (asTest W φ), R h⟫, g1, g2, g3, charG_add, charG_add, h2,
    EuclideanSpace.real_norm_sq_eq]

/-- **The price of a shift.** -/
theorem mix_le (hW : Bornology.IsBounded (points W)) (hn : (points W).Nonempty) (y : EH W) {S : Set (Fld W)} (hS : MeasurableSet S) :
    gffLaw W 0 {k | k + cv hW hn y ∈ S} ≤ gffLaw W 0 S + 2 * ‖y‖ₑ := by
  have hA := adm_bdd hW
  have hp := prob_zero hA
  have h1 := tv_vec hW hn (cv_spec hW hn y) hS
  rw [← law_shift hA (cv_spec hW hn y).1, Measure.map_apply (N25_2.measurable_add_fld _) hS] at h1
  have e2 : (2 : ℝ≥0∞) * ‖y‖ₑ = ENNReal.ofReal (2 * ‖y‖) := by
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm]; norm_num
  rw [e2]
  by_cases hy : ‖y‖ ≤ 1 / 2
  · refine le_trans h1 ?_
    gcongr
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : ‖y‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg y]
    have h4 := Real.exp_bound_div_one_sub_of_interval (x := ‖y‖ ^ 2) (sq_nonneg _) (by linarith)
    have h5 : 1 / (1 - ‖y‖ ^ 2) ≤ 1 + 4 * ‖y‖ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg ‖y‖, mul_nonneg (sq_nonneg ‖y‖) (sub_nonneg.2 h3)]
    nlinarith
  · push Not at hy
    refine (prob_le_one).trans (le_add_left ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end IGBlueprint.Lib.N39_3Fin
