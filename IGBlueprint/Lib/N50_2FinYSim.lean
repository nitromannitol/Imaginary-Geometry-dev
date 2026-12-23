import IGBlueprint.Lib.N50_2FinYEnt
import IGBlueprint.Lib.N28_4FinJoint

/-!
# Node 50.2, step `LowStep`: complex dilations of the ray and the field

`va a e`: the ray `a⁻¹ e`, on its own clock. `va_ae`: the ray of the field in the coordinate `z ↦ a z` is `va a` of the ray of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint IGBlueprint.Lib N24_5 N21_2
open IGBlueprint.Lib.N28_4Fin

variable {p : Seed} {a : ℂ}

/-- The ray in the coordinate `z ↦ a z`. -/
def va (a : ℂ) (e : PlaneRay) : PlaneRay := rot (-a.arg) (e.viewedAt (Real.log ‖a‖))

/-- The constant of the regular field. -/
def ca (p : Seed) (a : ℂ) : ℝ := -p.b * Real.log ‖a‖ + tc p (-a.arg)

/-- The regular field in the coordinate `z ↦ a z`. -/
def fa (p : Seed) (a : ℂ) (h : WPField p.r) : WPField p.r := h.inChart ⊤ (fun z => a * z) (fun _ => ca p a)

theorem polar (ha : a ≠ 0) : (Real.exp (Real.log ‖a‖) : ℂ) * cis a.arg = a := by
  rw [Real.exp_log (norm_pos_iff.2 ha)]
  exact Complex.norm_mul_exp_arg_mul_I a

theorem va_eta (ha : a ≠ 0) (e : PlaneRay) (s : ℝ) : a * (va a e).η s = e.η (s + Real.log ‖a‖) := by
  show a * (cis (-a.arg) * ((Real.exp (-Real.log ‖a‖) : ℂ) * e.η (s + Real.log ‖a‖))) = _
  conv_lhs => rw [← polar ha]
  have h1 : (Real.exp (Real.log ‖a‖) : ℂ) * (Real.exp (-Real.log ‖a‖) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [polar ha]
  calc _ = ((Real.exp (Real.log ‖a‖) : ℂ) * cis a.arg) * (cis (-a.arg) * ((Real.exp (-Real.log ‖a‖) : ℂ) * e.η (s + Real.log ‖a‖))) := by rw [polar ha]
    _ = ((Real.exp (Real.log ‖a‖) : ℂ) * (Real.exp (-Real.log ‖a‖) : ℂ)) * (cis a.arg * cis (-a.arg)) * e.η (s + Real.log ‖a‖) := by ring
    _ = _ := by rw [h1, cis_mul_neg, one_mul, one_mul]

theorem measurable_va (a : ℂ) : Measurable (va a) := (measurable_rot _).comp (N24_5.measurable_viewedAt _)

theorem pull_comp {a₁ a₂ : ℂ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (c₁ c₂ : ℝ) (g : PlaneField) :
    pullAdd ⊤ (fun z => a₂ * z) (fun _ => c₂) (pullAdd ⊤ (fun z => a₁ * z) (fun _ => c₁) g) = pullAdd ⊤ (fun z => a₁ * a₂ * z) (fun _ => c₁ + c₂) g := by
  refine N25_2.fld_ext fun φ => ?_
  rw [pullAdd_scale_apply h₂, pullAdd_scale_apply h₁, pullAdd_scale_apply (mul_ne_zero h₁ h₂), mass_push]
  have e : push h₁ (push h₂ φ) = push (mul_ne_zero h₁ h₂) φ := by
    ext w
    rw [push_apply, push_apply, push_apply, norm_mul, mul_pow, div_div, div_div, mul_comm (‖a₁‖ ^ 2)]
  rw [e]; ring

theorem pull_shift (ha : a ≠ 0) (c s : ℝ) (g : PlaneField) :
    pullAdd ⊤ (fun z => a * z) (fun _ => c) (shift g s) = shift (pullAdd ⊤ (fun z => a * z) (fun _ => c) g) s := by
  refine N25_2.fld_ext fun φ => ?_
  rw [pullAdd_scale_apply ha, N25_2Pin.shift_apply, N25_2Pin.shift_apply, pullAdd_scale_apply ha, mass_push]; ring

theorem chart_reduce (hr : 0 < p.r) (ha : a ≠ 0) (c : ℝ) (g : PlaneField) :
    (reduceField p.r g).inChart ⊤ (fun z => a * z) (fun _ => c) = reduceField p.r (pullAdd ⊤ (fun z => a * z) (fun _ => c) g) := by
  obtain ⟨m, hm⟩ := rep_reduce_ex hr g
  show reduceField p.r (pullAdd ⊤ (fun z => a * z) (fun _ => c) (reduceField p.r g).rep) = _
  rw [hm, pull_shift ha, reduce_shift_int]

theorem chart_comp (hr : 0 < p.r) {a₁ a₂ : ℂ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (c₁ c₂ : ℝ) (h : WPField p.r) :
    (h.inChart ⊤ (fun z => a₁ * z) (fun _ => c₁)).inChart ⊤ (fun z => a₂ * z) (fun _ => c₂) = h.inChart ⊤ (fun z => a₁ * a₂ * z) (fun _ => c₁ + c₂) := by
  show (reduceField p.r (pullAdd ⊤ (fun z => a₁ * z) (fun _ => c₁) h.rep)).inChart ⊤ (fun z => a₂ * z) (fun _ => c₂) = _
  rw [chart_reduce hr h₂, pull_comp h₁ h₂]; rfl

theorem va_pres (hp : p.good) (ha : a ≠ 0) : MeasurePreserving (fun x : PlanePair p => (va a x.1, fa p a x.2)) (entrance p) (entrance p) := by
  have h := (trn_ent hp (-a.arg)).comp (N24_5.Closed.stationary hp (Real.log ‖a‖))
  have e : trn p (-a.arg) ∘ N24_4.rescale p (Real.log ‖a‖) = fun x : PlanePair p => (va a x.1, fa p a x.2) := by
    funext x
    refine Prod.ext rfl ?_
    show (x.2.inChart ⊤ (fun z => (Real.exp (Real.log ‖a‖) : ℂ) * z) (fun _ => -p.b * Real.log ‖a‖)).inChart ⊤ (fun z => cis (- -a.arg) * z) (fun _ => tc p (-a.arg)) = _
    rw [chart_comp (seed_r_pos hp) (exp_ne _) (cis_ne _), neg_neg, polar ha]; rfl
  exact e ▸ h

theorem fa_law (hp : p.good) (ha : a ≠ 0) : MeasurePreserving (fa p a) (wpField p.r) (wpField p.r) :=
  N24_4.scale_preserving ha _ (seed_r_pos hp)

/-- **The ray of the field in the coordinate `z ↦ a z`.** -/
theorem va_ae {k : ℝ} {F : WPField (sd k).r → PlaneRay} (hk : flowing k) (hF : PlaneVersion (sd k) F) (ha : a ≠ 0) :
    ∀ᵐ H ∂wpField (sd k).r, F (fa (sd k) a H) = va a (F H) := by
  have h1 := va_pres (good hk) ha
  have h2 : ∀ᵐ y ∂entrance (sd k), F (fa (sd k) a y.2) = va a (F y.2) := by
    filter_upwards [hF.2, h1.quasiMeasurePreserving.ae hF.2] with y h3 h4
    rw [h3]; exact h4
  rw [← graph_entrance (good hk) hF] at h2
  exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h2

end IGBlueprint.Lib.N50_2Fin.LowY
