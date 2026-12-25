import MoTWeld.Defs
import MoT.S15O3F
import IGBlueprint.S04Path
import IGBlueprint.Lib.N48_4FinInv
import IGBlueprint.Lib.ExtBeffaraRestart

/-!
# The plane without the origin, read in the cylinder

* `exists_unroll`: a field of `H^{-1/8}_loc` off the origin is a Borel function of its reading in the cylinder, which misses a ray.
* `exists_fill`: a field of `H^{-1/8}_loc` of the plane is a Borel function of its restriction off the origin.
* `assemble`: a lateral field and an axis give a field off the origin; `pull_eq`: the lateral part of Section 76 is the reading of the difference.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.ThinCone

theorem mem_del {z : ℂ} : z ∈ points deletedPlane ↔ z ≠ 0 := Lib.N48_4Fin.mem_del

theorem mem_cyl {z : ℂ} : z ∈ points cylinderWindow ↔ 0 < z.im ∧ z.im < 2 * π := by
  have h : IsOpen {z : ℂ | z.im ∈ Ioo 0 fullTurn} := isOpen_Ioo.preimage Complex.continuous_im
  have : points cylinderWindow = {z : ℂ | z.im ∈ Ioo 0 fullTurn} := h.interior_eq
  rw [this]; rfl

/-! ## The chart of the cylinder and its inverse -/

/-- The inverse chart. -/
def unroll (w : ℂ) : ℂ := π * Complex.I - Complex.log (-w)

theorem unroll_chart {z : ℂ} (hz : z ∈ points cylinderWindow) : unroll (cylinderChart z) = z := by
  rw [mem_cyl] at hz
  have e : -cylinderChart z = Complex.exp (π * Complex.I - z) := by
    unfold cylinderChart
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have him : (π * Complex.I - z).im = π - z.im := by simp
  unfold unroll
  rw [e, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
  ring

theorem chart_unroll {w : ℂ} (hw : w ≠ 0) : cylinderChart (unroll w) = w := by
  unfold cylinderChart unroll
  rw [neg_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hw), Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem conf_chart : Conf cylinderChart cylinderWindow deletedPlane where
  diff := by unfold cylinderChart; fun_prop
  inj z hz w hw h := by rw [← unroll_chart hz, ← unroll_chart hw, h]
  maps _ _ := mem_del.2 (Complex.exp_ne_zero _)

/-- The ray which the cylinder misses. -/
def ray : Set ℂ := {z | z.im = 0 ∧ 0 < z.re}

theorem ray_sub : ray ⊆ points deletedPlane := fun z hz => mem_del.2 fun h => by
  have := hz.2; rw [h] at this; simp at this

theorem off_ray {z : ℂ} : z ∈ points deletedPlane \ ray ↔ -z ∈ Complex.slitPlane := by
  rw [Set.mem_sdiff, mem_del, Complex.mem_slitPlane_iff]
  simp only [ray, mem_ofPred_eq, Complex.neg_re, Complex.neg_im, neg_ne_zero, not_and, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : z.im = 0
    · left
      rcases (h2 h).lt_or_eq with h3 | h3
      · linarith
      · exact absurd (Complex.ext h3 h) h1
    · exact .inr h
  · rintro (h | h)
    · exact ⟨fun h0 => by simp [h0] at h, fun _ => by linarith⟩
    · exact ⟨fun h0 => h (by simp [h0]), fun h0 => absurd h0 h⟩

theorem open_off : IsOpen (points deletedPlane \ ray) := by
  have : points deletedPlane \ ray = (fun z : ℂ => -z) ⁻¹' Complex.slitPlane := by ext z; exact off_ray
  rw [this]
  exact Complex.isOpen_slitPlane.preimage continuous_neg

/-- The plane without the closed ray. -/
def slitWin : Window := win (points deletedPlane \ ray)

theorem mem_slit {z : ℂ} : z ∈ points slitWin ↔ -z ∈ Complex.slitPlane := by
  have : points slitWin = points deletedPlane \ ray := open_off.interior_eq
  rw [this]; exact off_ray

theorem slit_le : slitWin ≤ deletedPlane := fun _ hz => (interior_subset hz).1

theorem conf_unroll : Conf unroll slitWin cylinderWindow where
  diff z hz := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (-w)) z :=
      (differentiableAt_id.neg).clog (mem_slit.1 hz)
    exact ((differentiableAt_const _).sub h1).differentiableWithinAt
  inj z hz w hw h := by
    rw [← chart_unroll (mem_del.1 (slit_le hz)), ← chart_unroll (mem_del.1 (slit_le hw)), h]
  maps z hz := by
    have h1 := mem_slit.1 hz
    have h2 := (Complex.mem_slitPlane_iff_arg.1 h1).1
    have him : (unroll z).im = π - (-z).arg := by simp [unroll, Complex.log_im]
    rw [mem_cyl, him]
    have h3 := Complex.arg_le_pi (-z)
    have h4 := Complex.neg_pi_lt_arg (-z)
    exact ⟨sub_pos.2 (lt_of_le_of_ne h3 h2), by linarith⟩

theorem dim_ray : dimH ray < ENNReal.ofReal (2 - 2 * (1 / 8)) := by
  refine lt_of_le_of_lt ((dimH_mono fun z hz => hz.1).trans IGBlueprint.Lib.ExtBeffara.dimH_real_line_le) ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-! ## The two reconstructions -/

/-- **A field off the origin from its reading in the cylinder.** -/
theorem exists_unroll : ∃ T : Fld cylinderWindow → Fld deletedPlane, Measurable T ∧
    ∀ Z : Fld deletedPlane, NegSobolev (1 / 8) Z → T (pullAdd cylinderWindow cylinderChart (fun _ => 0) Z) = Z := by
  obtain ⟨R, hR, hRe⟩ := n4_7.2 (1 / 8) deletedPlane (by norm_num) (by norm_num)
  refine ⟨fun Y => R ⟨slitWin, pullAdd slitWin unroll (fun _ => 0) Y⟩,
    hR.comp ((Lib.N30_4FinCap.measurable_mkPatch slitWin).comp
      (Lib.N25_6.measurable_pullAdd_window conf_unroll.diff conf_unroll.inj conf_unroll.maps continuousOn_const)), fun Z hZ => ?_⟩
  have e : pullAdd slitWin unroll (fun _ => 0) (pullAdd cylinderWindow cylinderChart (fun _ => 0) Z) = restrictField slitWin Z := by
    rw [Lib.N4_6FieldCompose.pullAdd_comp conf_chart.diff conf_chart.inj conf_chart.maps continuousOn_const conf_unroll.diff
      conf_unroll.inj conf_unroll.maps continuousOn_const, ← Lib.N21_2.pullAdd_id_restrict slit_le]
    exact Lib.N21_2Fin.pullAdd_congr_window Z (fun z hz => chart_unroll (mem_del.1 (slit_le hz))) fun z _ => add_zero _
  show R ⟨slitWin, _⟩ = Z
  rw [e]
  exact hRe ray ray_sub open_off dim_ray Z hZ

/-- **A plane field from its restriction off the origin.** -/
theorem exists_fill : ∃ R : Fld deletedPlane → PlaneField, Measurable R ∧
    ∀ h : PlaneField, NegSobolev (1 / 8) h → R (restrictField deletedPlane h) = h := by
  obtain ⟨R, hR, hRe⟩ := n4_7.2 (1 / 8) ⊤ (by norm_num) (by norm_num)
  refine ⟨fun k => R ⟨deletedPlane, k⟩, hR.comp (Lib.N30_4FinCap.measurable_mkPatch deletedPlane), fun h hh => ?_⟩
  show R ⟨deletedPlane, _⟩ = h
  rw [← Lib.N48_4Fin.slit_eq]
  exact hRe {0} (subset_univ _) (isOpen_univ.sdiff isClosed_singleton) (by rw [dimH_singleton]; norm_num) h hh

/-! ## The radial part -/

/-- The radial function of an axis. -/
def radial (γ : ℝ) (a : C(ℝ, ℝ)) (z : ℂ) : ℝ := a (-Real.log ‖z‖) - Q γ * Real.log ‖z‖

theorem radial_cont (γ : ℝ) (a : C(ℝ, ℝ)) : ContinuousOn (radial γ a) (points deletedPlane) := by
  have h : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (mem_del.1 hz)
  exact (a.continuous.comp_continuousOn h.neg).sub (continuousOn_const.mul h)

theorem radial_loc (γ : ℝ) (a : C(ℝ, ℝ)) : LocallyIntegrableOn (radial γ a) (points deletedPlane) :=
  (S15O3.l2_cont (radial_cont γ a)).loc

/-- The field off the origin with a given axis and lateral part. -/
def assemble (γ : ℝ) (p : C(ℝ, ℝ) × Fld deletedPlane) : Fld deletedPlane := p.2 + regular deletedPlane (radial γ p.1)

/-- The lateral part, given the axis. -/
def lateral (γ : ℝ) (p : C(ℝ, ℝ) × Fld deletedPlane) : Fld deletedPlane := p.2 - regular deletedPlane (radial γ p.1)

theorem assemble_lateral (γ : ℝ) (a : C(ℝ, ℝ)) (k : Fld deletedPlane) : assemble γ (a, lateral γ (a, k)) = k := sub_add_cancel _ _

theorem measurable_radial (γ : ℝ) : Measurable fun a : C(ℝ, ℝ) => regular deletedPlane (radial γ a) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun a : C(ℝ, ℝ) => regular deletedPlane (radial γ a) φ) = fun a => ∫ z, radial γ a z * φ z :=
    funext fun a => Lib.N25_2.regular_apply (radial_loc γ a) φ
  rw [e]
  have hl : Measurable fun p : C(ℝ, ℝ) × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
  have he : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable
  have hr : Measurable fun p : C(ℝ, ℝ) × ℂ => radial γ p.1 p.2 * φ p.2 :=
    ((he.comp (measurable_fst.prodMk hl.neg)).sub (hl.const_mul _)).mul (φ.continuous.measurable.comp measurable_snd)
  exact (hr.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_assemble (γ : ℝ) : Measurable (assemble γ) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add
    ((LQGMetric.measurable_distOn_apply φ).comp ((measurable_radial γ).comp measurable_fst))

theorem measurable_lateral (γ : ℝ) : Measurable (lateral γ) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).sub
    ((LQGMetric.measurable_distOn_apply φ).comp ((measurable_radial γ).comp measurable_fst))

theorem lateral_neg (γ : ℝ) (a : C(ℝ, ℝ)) {k : Fld deletedPlane} (hk : NegSobolev (1 / 8) k) : NegSobolev (1 / 8) (lateral γ (a, k)) := by
  unfold lateral
  rw [sub_eq_add_neg]
  exact Lib.N9_5Fin.neg_add hk (Lib.N48_4Fin.sob_neg (S15O3.neg_l2 (S15O3.l2_cont (radial_cont γ a)) (by norm_num)))

/-! ## The readings in the cylinder -/

/-- The cylinder does not see the origin. -/
theorem pull_restrict {b : ℂ → ℝ} (hb : ContinuousOn b (points cylinderWindow)) (h : PlaneField) :
    pullAdd cylinderWindow cylinderChart b (restrictField deletedPlane h) = pullAdd cylinderWindow cylinderChart b h := by
  rw [← Lib.N21_2.pullAdd_id_restrict le_top, Lib.N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) (fun _ _ => mem_univ _)
    continuousOn_const conf_chart.diff conf_chart.inj conf_chart.maps hb]
  exact Lib.N21_2Fin.pullAdd_congr_window h (fun _ _ => rfl) fun z _ => zero_add _

/-- **The lateral part of Section 76** is the reading of the field less the radial function of the axis. -/
theorem pull_eq (γ : ℝ) (a : C(ℝ, ℝ)) (h : PlaneField) :
    pullAdd cylinderWindow cylinderChart (fun z => -quantumQ γ * z.re - a z.re) h =
      pullAdd cylinderWindow cylinderChart (fun _ => 0) (lateral γ (a, restrictField deletedPlane h)) := by
  have hb : Continuous fun z : ℂ => -quantumQ γ * z.re - a z.re := by fun_prop
  rw [← pull_restrict hb.continuousOn]
  obtain ⟨P, hs, h1, h2, h3⟩ := Lib.N4_6FieldCompose.pullAdd_rule conf_chart.diff conf_chart.inj conf_chart.maps hb.continuousOn
  obtain ⟨P', hs', h1', h2', h3'⟩ := Lib.N4_6FieldCompose.pullAdd_rule conf_chart.diff conf_chart.inj conf_chart.maps
    (continuousOn_const (c := (0 : ℝ)))
  have h0 : ∀ φ : Test cylinderWindow, P φ = P' φ := by
    intro φ
    ext y
    by_cases hy : y ∈ cylinderChart '' points cylinderWindow
    · obtain ⟨z, hz, rfl⟩ := hy
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 (conf_chart.deriv_ne hz))) ((h3 φ z hz).trans (h3' φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hs φ h), image_eq_zero_of_notMem_tsupport fun h => hy (hs' φ h)]
  refine DFunLike.ext _ _ fun φ => ?_
  rw [h1, h1', h0]
  show _ = (restrictField deletedPlane h (P' φ) - regular deletedPlane (radial γ a) (P' φ)) + _
  rw [Lib.N25_2.regular_apply (radial_loc γ a), h2']
  have e : ∀ z : ℂ, -quantumQ γ * z.re - a z.re = -radial γ a (cylinderChart z) := fun z => by
    have : Real.log ‖cylinderChart z‖ = -z.re := by unfold cylinderChart; rw [Complex.norm_exp, Real.log_exp, Complex.neg_re]
    unfold radial
    rw [this, neg_neg, quantumQ_eq]; ring
  have e' : ∫ z, (-quantumQ γ * z.re - a z.re) * φ z = -∫ z, radial γ a (cylinderChart z) * φ z := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun z => by show _ * φ z = -(_ * φ z); rw [e, neg_mul])
  rw [e']
  simp only [zero_mul, integral_zero, add_zero]
  exact (sub_eq_add_neg _ _).symm

end MoT.Weld.ThinCone
