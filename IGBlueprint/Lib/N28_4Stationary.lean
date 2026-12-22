import IGBlueprint.Lib.N24_4Marginal

/-! The regular whole-plane field is stationary under translations (and addition of a
deterministic constant), hence under every map `z ↦ a z + z₀` with `a ≠ 0`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N28_4

open IGBlueprint.Lib.N24_5 IGBlueprint.Lib.N21_2

theorem bij_move (z₀ : ℂ) : SupercriticalConformalCovariance.IsConformalBijection
    (fun z => z + z₀) ((⊤ : Window) : Set ℂ) ((⊤ : Window) : Set ℂ) := by
  rw [coe_top_window]
  refine ⟨(differentiable_id.add_const z₀).differentiableOn, fun z _ => mem_univ _,
    fun x _ y _ h => add_right_cancel h, fun w _ => ⟨w - z₀, mem_univ _, sub_add_cancel w z₀⟩⟩

/-- The pushed test of the translation `z ↦ z + z₀`. -/
def movePush (z₀ : ℂ) (φ : Test ⊤) : Test ⊤ :=
  SupercriticalConformalCovariance.confPushTest (bij_move z₀) φ

theorem deriv_move (z₀ z : ℂ) : deriv (fun w => w + z₀) z = 1 := by simp

theorem movePush_add (z₀ : ℂ) (φ : Test ⊤) (z : ℂ) : movePush z₀ φ (z + z₀) = φ z := by
  have hU : IsOpen ((⊤ : Window) : Set ℂ) := (⊤ : Window).isOpen
  have hd : DifferentiableOn ℂ (fun w => w + z₀) ((⊤ : Window) : Set ℂ) :=
    (differentiable_id.add_const z₀).differentiableOn
  have hi : InjOn (fun w => w + z₀) ((⊤ : Window) : Set ℂ) :=
    fun x _ y _ h => add_right_cancel h
  have hz : z ∈ ((⊤ : Window) : Set ℂ) := by rw [coe_top_window]; exact mem_univ _
  have hinv : ∀ w ∈ ((⊤ : Window) : Set ℂ),
      Function.invFunOn (fun w => w + z₀) ((⊤ : Window) : Set ℂ) (w + z₀) = w :=
    fun w hw => hi.leftInvOn_invFunOn hw
  have hderiv : deriv (Function.invFunOn (fun w => w + z₀) ((⊤ : Window) : Set ℂ)) (z + z₀) =
      1 := by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv hU hd hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz, deriv_move, inv_one] at h
    exact h.deriv
  change ((⊤ : Window) : Set ℂ).indicator (fun y =>
    ‖deriv (Function.invFunOn (fun w => w + z₀) ((⊤ : Window) : Set ℂ)) y‖ ^ 2 *
      φ (Function.invFunOn (fun w => w + z₀) ((⊤ : Window) : Set ℂ) y)) (z + z₀) = _
  have hm : z + z₀ ∈ ((⊤ : Window) : Set ℂ) := by rw [coe_top_window]; exact mem_univ _
  rw [indicator_of_mem hm, hderiv, hinv z hz]
  simp

theorem movePush_apply (z₀ : ℂ) (φ : Test ⊤) (w : ℂ) : movePush z₀ φ w = φ (w - z₀) := by
  have h := movePush_add z₀ φ (w - z₀)
  rwa [sub_add_cancel] at h

theorem mass_movePush (z₀ : ℂ) (φ : Test ⊤) : mass (movePush z₀ φ) = mass φ := by
  have h := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest
    (bij_move z₀) φ (fun _ => 1)
  simp only [one_mul] at h
  exact h

theorem pullAdd_move_spec (z₀ : ℂ) (c : ℝ) (h : Fld ⊤) :
    PullAdd (fun z => z + z₀) (fun _ => c) h
      (SupercriticalConformalCovariance.ZBConformal.distPullback (bij_move z₀) h +
        Distribution.ofFun (⊤ : Window) (fun _ : ℂ => c) volume ⊤) := by
  intro φ
  refine ⟨movePush z₀ φ, ?_, fun z _ => ?_, ?_⟩
  · intro y _
    exact ⟨y - z₀, by
      show y - z₀ ∈ ((⊤ : Window) : Set ℂ); rw [coe_top_window]; exact mem_univ _,
      sub_add_cancel y z₀⟩
  · rw [deriv_move, norm_one, one_pow, mul_one]
    exact movePush_add z₀ φ z
  · show SupercriticalConformalCovariance.ZBConformal.distPullback (bij_move z₀) h φ +
      Distribution.ofFun (⊤ : Window) (fun _ : ℂ => c) volume ⊤ φ = _
    rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
      Distribution.ofFun_apply ((locallyIntegrable_const c).locallyIntegrableOn _)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul, mul_comm]

theorem exists_pullAdd_move (z₀ : ℂ) (c : ℝ) (h : Fld ⊤) :
    ∃ k : Fld ⊤, PullAdd (fun z => z + z₀) (fun _ => c) h k :=
  ⟨_, pullAdd_move_spec z₀ c h⟩

theorem pullAdd_move_apply (z₀ : ℂ) (c : ℝ) (h : Fld ⊤) (φ : Test ⊤) :
    pullAdd ⊤ (fun z => z + z₀) (fun _ => c) h φ = h (movePush z₀ φ) + c * mass φ := by
  have hspec : PullAdd (fun z => z + z₀) (fun _ => c) h
      (pullAdd ⊤ (fun z => z + z₀) (fun _ => c) h) :=
    Classical.epsilon_spec (exists_pullAdd_move z₀ c h)
  obtain ⟨ψ, hψs, hψ, hk⟩ := hspec φ
  have hf : ∀ z ∈ points (⊤ : Window), deriv (fun w => w + z₀) z ≠ 0 := fun z _ => by
    rw [deriv_move]; exact one_ne_zero
  have hs' : tsupport (movePush z₀ φ : ℂ → ℝ) ⊆ (fun z => z + z₀) '' points (⊤ : Window) := by
    intro y _
    exact ⟨y - z₀, by
      show y - z₀ ∈ ((⊤ : Window) : Set ℂ); rw [coe_top_window]; exact mem_univ _,
      sub_add_cancel y z₀⟩
  have h' : ∀ z ∈ points (⊤ : Window), movePush z₀ φ ((fun z => z + z₀) z) *
      ‖deriv (fun w => w + z₀) z‖ ^ 2 = φ z := fun z _ => by
    rw [deriv_move, norm_one, one_pow, mul_one]
    exact movePush_add z₀ φ z
  rw [hk, N9_5.push_unique hf φ hψs hs' hψ h', mass, ← integral_const_mul]

theorem measurable_inChart_move {r : ℝ} (hr : 0 < r) (z₀ : ℂ) (c : ℝ) :
    Measurable fun h : WPField r => h.inChart ⊤ (fun z => z + z₀) (fun _ => c) :=
  (N21_2.measurable_reduce r).comp
    ((N9_5.measurable_pullAdd (fun z _ => by rw [deriv_move]; exact one_ne_zero)
      (exists_pullAdd_move z₀ c)).comp (N21_2.measurable_rep hr))

theorem planeCov_move (z₀ : ℂ) (φ ψ : Test ⊤) :
    planeCov (movePush z₀ φ) (movePush z₀ ψ) = planeCov φ ψ := by
  have he (α β : Test ⊤) :
      planeCov α β = ∫ z, (∫ w, -Real.log ‖z-w‖ * β w) * α z := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_right_comm _ _ _)
  have hpot (z : ℂ) : (∫ w, -Real.log ‖(z + z₀) - w‖ * movePush z₀ ψ w) =
      ∫ w, -Real.log ‖z - w‖ * ψ w := by
    rw [← integral_add_right_eq_self (fun w => -Real.log ‖(z + z₀) - w‖ * movePush z₀ ψ w) z₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show -Real.log ‖z + z₀ - (w + z₀)‖ * movePush z₀ ψ (w + z₀) = _
    rw [movePush_add, add_sub_add_right_eq_sub]
  rw [he, he,
    ← integral_add_right_eq_self
      (fun z => (∫ w, -Real.log ‖z-w‖ * movePush z₀ ψ w) * movePush z₀ φ z) z₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show (∫ w, -Real.log ‖(z + z₀) - w‖ * movePush z₀ ψ w) * movePush z₀ φ (z + z₀) = _
  rw [hpot, movePush_add]

theorem isWPField_move (z₀ : ℂ) (c : ℝ) {r : ℝ} (hr : 0 < r)
    {μ : Measure (WPField r)} (hμ : IsWPField μ) :
    IsWPField (μ.map fun h => h.inChart ⊤ (fun z => z + z₀) (fun _ => c)) := by
  have := hμ.1
  have hm := measurable_inChart_move hr z₀ c
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hμ.1, ?_⟩
  intro φ hφ
  have hp : resonant r (movePush z₀ φ) := by
    simpa only [resonant, mass_movePush] using hφ
  have hchar (h : WPField r) :
      (h.inChart ⊤ (fun z => z + z₀) (fun _ => c)).character φ =
        h.character (movePush z₀ φ) * cis (c * mass φ) := by
    unfold ModField.inChart
    rw [character_reduce hr hφ, pullAdd_move_apply, N21_2.cis_add]
    rfl
  rw [integral_map hm.aemeasurable (measurable_character hr hφ).aestronglyMeasurable]
  simp_rw [hchar]
  rw [integral_mul_const, hμ.2 _ hp, mass_movePush]
  split
  · rename_i h
    rw [planeCov_move, h, mul_zero]
    simp [cis]
  · exact zero_mul _

theorem move_preserving (z₀ : ℂ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun h : WPField r => h.inChart ⊤ (fun z => z + z₀) (fun _ => c))
      (wpField r) (wpField r) := by
  have hν : IsWPField (wpField r) := Classical.epsilon_spec (N21_2.exists_isWPField hr)
  exact ⟨measurable_inChart_move hr z₀ c, isWPField_unique hr (isWPField_move z₀ c hr hν) hν⟩

end IGBlueprint.Lib.N28_4
