import IGBlueprint.Lib.N24_5C
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N9_5PullMeas
import SupercriticalConformalCovariance.ZBConformal.Pullback
import SmallGammaGeodesics.CC.Pullback

/-!
# Node 24.5, step 1 inputs: the dyadic field map, its inverse, the ray shift

IG.tex 10223-10224. The field shift of `S24Order` is `h ↦ h.inChart ⊤ (z ↦ 2z) (const c)`
(`dyadicField`, with `c = -b log 2`), and the ray shift is `viewedAt (log 2)` (`dyadicRay`).
Here they are restated on the unfolded terms (this file does not import `S24Order`):

* `pullAdd_scale_apply`: for `a ≠ 0` the linear chart `z ↦ a z` of the whole plane has the
  `PullAdd` witness `h ∘ P_a + c`, with `P_a` Leo's conformal push (`confPushTest`), and
  `pullAdd ⊤ (a ·) (const c) h φ = h (P_a φ) + c · mass φ`;
* `push_scale_push`: `P_a (P_{a⁻¹} φ) = φ`, and `P_a` keeps the mass;
* `measurable_inChart_scale`: the field map is measurable;
* `inChart_scale_inv`: `k ↦ k.inChart ⊤ (a⁻¹ ·) (const (-c))` is an exact left inverse;
* `measurable_viewedAt`: the ray shift is measurable (its continuity flags are those of the ray).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N24_5

open IGBlueprint

/-! ### The linear chart `z ↦ a z` of the plane -/

section Scale

variable {a : ℂ}

theorem coe_top_window : ((⊤ : Window) : Set ℂ) = univ := TopologicalSpace.Opens.coe_top

theorem bij_scale (ha : a ≠ 0) : SupercriticalConformalCovariance.IsConformalBijection
    (fun z => a * z) ((⊤ : Window) : Set ℂ) ((⊤ : Window) : Set ℂ) := by
  rw [coe_top_window]
  refine ⟨(differentiable_id.const_mul a).differentiableOn, ?_, ?_, ?_⟩
  · exact fun z _ => mem_univ _
  · exact fun x _ y _ h => mul_left_cancel₀ ha h
  · intro w _
    exact ⟨w / a, mem_univ _, by field_simp⟩

/-- The pushed test of the chart `z ↦ a z`. -/
def push (ha : a ≠ 0) (φ : Test ⊤) : Test ⊤ :=
  SupercriticalConformalCovariance.confPushTest (bij_scale ha) φ

theorem deriv_scale (z : ℂ) : deriv (fun w => a * w) z = a := by
  simp

theorem push_mul (ha : a ≠ 0) (φ : Test ⊤) (z : ℂ) :
    push ha φ (a * z) * ‖a‖ ^ 2 = φ z := by
  have hU : IsOpen ((⊤ : Window) : Set ℂ) := (⊤ : Window).isOpen
  have hd : DifferentiableOn ℂ (fun w => a * w) ((⊤ : Window) : Set ℂ) :=
    (differentiable_id.const_mul a).differentiableOn
  have hi : InjOn (fun w => a * w) ((⊤ : Window) : Set ℂ) :=
    fun x _ y _ h => mul_left_cancel₀ ha h
  have hz : z ∈ ((⊤ : Window) : Set ℂ) := by rw [coe_top_window]; exact mem_univ _
  have hinv : ∀ w ∈ ((⊤ : Window) : Set ℂ),
      Function.invFunOn (fun w => a * w) ((⊤ : Window) : Set ℂ) (a * w) = w :=
    fun w hw => hi.leftInvOn_invFunOn hw
  have hderiv : deriv (Function.invFunOn (fun w => a * w) ((⊤ : Window) : Set ℂ)) (a * z) =
      a⁻¹ := by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv hU hd hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz, deriv_scale] at h
    exact h.deriv
  change ((⊤ : Window) : Set ℂ).indicator (fun y =>
    ‖deriv (Function.invFunOn (fun w => a * w) ((⊤ : Window) : Set ℂ)) y‖ ^ 2 *
      φ (Function.invFunOn (fun w => a * w) ((⊤ : Window) : Set ℂ) y)) (a * z) * _ = _
  have hm : a * z ∈ ((⊤ : Window) : Set ℂ) := by rw [coe_top_window]; exact mem_univ _
  rw [indicator_of_mem hm, hderiv, hinv z hz, norm_inv]
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp

theorem push_apply (ha : a ≠ 0) (φ : Test ⊤) (w : ℂ) :
    push ha φ w = φ (w / a) / ‖a‖ ^ 2 := by
  have h := push_mul ha φ (w / a)
  have e : a * (w / a) = w := by field_simp
  rw [e] at h
  have hn : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
  rw [← h]
  field_simp

theorem push_scale_push (ha : a ≠ 0) (φ : Test ⊤) :
    push ha (push (inv_ne_zero ha) φ) = φ := by
  refine TestFunction.ext fun w => ?_
  rw [push_apply, push_apply, norm_inv]
  have e : w / a / a⁻¹ = w := by field_simp
  rw [e]
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp

theorem mass_push (ha : a ≠ 0) (φ : Test ⊤) : mass (push ha φ) = mass φ := by
  have h := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest
    (bij_scale ha) φ (fun _ => 1)
  simp only [one_mul] at h
  exact h

theorem pullAdd_scale_spec (ha : a ≠ 0) (c : ℝ) (h : Fld ⊤) :
    PullAdd (fun z => a * z) (fun _ => c) h
      (SupercriticalConformalCovariance.ZBConformal.distPullback (bij_scale ha) h +
        Distribution.ofFun (⊤ : Window) (fun _ : ℂ => c) volume ⊤) := by
  intro φ
  refine ⟨push ha φ, ?_, fun z _ => ?_, ?_⟩
  · intro y _
    exact ⟨y / a, by show y / a ∈ ((⊤ : Window) : Set ℂ); rw [coe_top_window]; exact mem_univ _,
      by field_simp⟩
  · rw [deriv_scale]
    exact push_mul ha φ z
  · show SupercriticalConformalCovariance.ZBConformal.distPullback (bij_scale ha) h φ +
      Distribution.ofFun (⊤ : Window) (fun _ : ℂ => c) volume ⊤ φ = _
    rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
      Distribution.ofFun_apply ((locallyIntegrable_const c).locallyIntegrableOn _)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul, mul_comm]

theorem exists_pullAdd_scale (ha : a ≠ 0) (c : ℝ) (h : Fld ⊤) :
    ∃ k : Fld ⊤, PullAdd (fun z => a * z) (fun _ => c) h k :=
  ⟨_, pullAdd_scale_spec ha c h⟩

theorem pullAdd_scale_apply (ha : a ≠ 0) (c : ℝ) (h : Fld ⊤) (φ : Test ⊤) :
    pullAdd ⊤ (fun z => a * z) (fun _ => c) h φ = h (push ha φ) + c * mass φ := by
  have hspec : PullAdd (fun z => a * z) (fun _ => c) h (pullAdd ⊤ (fun z => a * z) (fun _ => c) h) :=
    Classical.epsilon_spec (exists_pullAdd_scale ha c h)
  obtain ⟨ψ, hψs, hψ, hk⟩ := hspec φ
  have hf : ∀ z ∈ points (⊤ : Window), deriv (fun w => a * w) z ≠ 0 := fun z _ => by
    rw [deriv_scale]; exact ha
  have hs' : tsupport (push ha φ : ℂ → ℝ) ⊆ (fun z => a * z) '' points (⊤ : Window) := by
    intro y _
    exact ⟨y / a, by show y / a ∈ ((⊤ : Window) : Set ℂ); rw [coe_top_window]; exact mem_univ _,
      by field_simp⟩
  have h' : ∀ z ∈ points (⊤ : Window), push ha φ ((fun z => a * z) z) *
      ‖deriv (fun w => a * w) z‖ ^ 2 = φ z := fun z _ => by
    rw [deriv_scale]; exact push_mul ha φ z
  rw [hk, N9_5.push_unique hf φ hψs hs' hψ h', mass, ← integral_const_mul]

theorem measurable_pullAdd_scale (ha : a ≠ 0) (c : ℝ) :
    Measurable (pullAdd ⊤ (fun z => a * z) (fun _ => c) : Fld ⊤ → Fld ⊤) :=
  N9_5.measurable_pullAdd (fun z _ => by rw [deriv_scale]; exact ha)
    (exists_pullAdd_scale ha c)

/-- The two linear charts compose to the identity, constants cancelling. -/
theorem pullAdd_scale_inv (ha : a ≠ 0) (c s : ℝ) (g : Fld ⊤) :
    pullAdd ⊤ (fun z => a⁻¹ * z) (fun _ => -c)
      (shift (pullAdd ⊤ (fun z => a * z) (fun _ => c) g) s) = shift g s := by
  refine N21_2.field_ext fun φ => ?_
  rw [pullAdd_scale_apply (inv_ne_zero ha), N21_2.shift_apply, pullAdd_scale_apply ha,
    push_scale_push ha, mass_push, N21_2.shift_apply]
  ring

/-! ### The field map on the quotient -/

variable {r : ℝ}

theorem measurable_inChart_scale (hr : 0 < r) (ha : a ≠ 0) (c : ℝ) :
    Measurable fun h : WPField r => h.inChart ⊤ (fun z => a * z) (fun _ => c) :=
  (N21_2.measurable_reduce r).comp
    ((measurable_pullAdd_scale ha c).comp (N21_2.measurable_rep hr))

theorem inChart_scale_inv (hr : 0 < r) (ha : a ≠ 0) (c : ℝ) (h : WPField r) :
    (h.inChart ⊤ (fun z => a * z) (fun _ => c)).inChart ⊤ (fun z => a⁻¹ * z) (fun _ => -c) = h := by
  show reduceField r (pullAdd ⊤ (fun z => a⁻¹ * z) (fun _ => -c)
    (reduceField r (pullAdd ⊤ (fun z => a * z) (fun _ => c) h.rep)).rep) = h
  rw [N21_2.rep_reduce hr]
  unfold N21_2.canon
  rw [pullAdd_scale_inv ha]
  conv_rhs => rw [← N21_2.reduce_rep hr h]
  exact (Quot.sound ⟨_, rfl⟩).symm

end Scale

/-! ### The ray shift -/

theorem measurable_viewedAt (t : ℝ) : Measurable fun e : PlaneRay => e.viewedAt t := by
  have hO : Measurable fun a : PlaneRay =>
      (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
    Measurable.of_comap_le le_rfl
  have hU : Measurable fun a : PlaneRay => a.U := measurable_fst.comp hO
  have hX : Measurable fun a : PlaneRay => a.X := measurable_fst.comp (measurable_snd.comp hO)
  have hη : Measurable fun a : PlaneRay => a.η :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hO))
  have hF1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hO)))
  have hF2 : Measurable fun a : PlaneRay => decide (Continuous a.X) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hO)))
  have hfr : Measurable fracTurn := Complex.measurable_arg.comp N21_2.continuous_cis.measurable
  refine measurable_comap_iff.2 ?_
  -- the continuity flags of the shifted ray are those of the ray
  have cU : ∀ a : PlaneRay, Continuous (a.viewedAt t).U ↔ Continuous a.U := fun a => by
    constructor
    · intro hc
      have e : a.U = fun s => (a.viewedAt t).U (s - t) - fracTurn (a.U t) + a.U t := by
        funext s
        simp only [PlaneRay.viewedAt, sub_add_cancel]
        ring
      rw [e]
      exact ((hc.comp (continuous_sub_right t)).sub continuous_const).add continuous_const
    · intro hc
      show Continuous fun s => fracTurn (a.U t) + (a.U (s + t) - a.U t)
      fun_prop
  have cX : ∀ a : PlaneRay, Continuous (a.viewedAt t).X ↔ Continuous a.X := fun a => by
    constructor
    · intro hc
      have e : a.X = fun s => (a.viewedAt t).X (s - t) := by
        funext s
        simp only [PlaneRay.viewedAt, sub_add_cancel]
      rw [e]
      exact hc.comp (continuous_sub_right t)
    · intro hc
      show Continuous fun s => a.X (s + t)
      fun_prop
  have cη : ∀ a : PlaneRay, Continuous (a.viewedAt t).η ↔ Continuous a.η := fun a => by
    constructor
    · intro hc
      have e : a.η = fun s => (Real.exp t : ℂ) * (a.viewedAt t).η (s - t) := by
        funext s
        simp only [PlaneRay.viewedAt, sub_add_cancel]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one, one_mul]
      rw [e]
      exact continuous_const.mul (hc.comp (continuous_sub_right t))
    · intro hc
      show Continuous fun s => (Real.exp (-t) : ℂ) * a.η (s + t)
      fun_prop
  have e : (fun a : PlaneRay => ((a.viewedAt t).U, (a.viewedAt t).X, (a.viewedAt t).η,
      decide (Continuous (a.viewedAt t).U ∧ Continuous (a.viewedAt t).η),
      decide (Continuous (a.viewedAt t).X))) = fun a : PlaneRay =>
      ((a.viewedAt t).U, (a.viewedAt t).X, (a.viewedAt t).η,
        decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) := by
    funext a
    simp only [cU, cX, cη]
  change Measurable fun a : PlaneRay => ((a.viewedAt t).U, (a.viewedAt t).X, (a.viewedAt t).η,
      decide (Continuous (a.viewedAt t).U ∧ Continuous (a.viewedAt t).η),
      decide (Continuous (a.viewedAt t).X))
  rw [e]
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ (hF1.prodMk hF2)))
  · refine Measurable.of_eval fun s => ?_
    show Measurable fun a : PlaneRay => fracTurn (a.U t) + (a.U (s + t) - a.U t)
    exact (hfr.comp ((measurable_pi_apply t).comp hU)).add
      (((measurable_pi_apply (s + t)).comp hU).sub ((measurable_pi_apply t).comp hU))
  · refine Measurable.of_eval fun s => ?_
    exact (measurable_pi_apply (s + t)).comp hX
  · refine Measurable.of_eval fun s => ?_
    show Measurable fun a : PlaneRay => (Real.exp (-t) : ℂ) * a.η (s + t)
    exact ((measurable_pi_apply (s + t)).comp hη).const_mul _

end IGBlueprint.Lib.N24_5
