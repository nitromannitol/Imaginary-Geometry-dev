import IGBlueprint.S31Winding
import IGBlueprint.Lib.PlaneAlignment

/-!
# Turning a plane ray sample by a whole angle turn

A ray sample at angle `θ` of the ordinary plane field becomes, with the index of every ray raised
by one, a ray sample at `θ + 2π`: the field moves by `2πσ = r` (`moveField_add`, `flow_turn`),
which the height quotient absorbs (`reduceField_shift`), the stopped sequence follows the index
(`sequence_addIndex`), and the branches, joins and walks read only the trace (`rfl`).

The alignment of the shifted lift with the shifted field is `AlignTurn`, proved for every good
seed (`alignTurn`, from the entrance law of 21.2):

* the opening of the turned lifted word has the same chart, word, validity, unforced condition
  and readings (`*_turn`); its logarithms exist explicitly (`logsExist`) and are unique
  (`logAt_unique`), so they drop by `2πi` and the correction drops by `π(2+ρ)/√q = r`
  (`correction_turn`, `r_eq`);
* an injective holomorphic chart moves constant shifts through `pullAdd`, the conformal push
  keeping the mass (`pullAdd_formula`, `pullAdd_shift`); this applies to the opening chart
  (`opening_shift`) and to the exterior chart of the time-zero hull, a conformal bijection of the
  punctured disc for every canonical ray (`exterior_shift`, from the 21.3 chart lemmas);
* `aligned_turn` combines them for one ray, `alignTurn_of` almost surely under the entrance law.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.PlaneTurn

open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### The index of a lift: shifting `U` by whole turns -/

theorem addIndex_addIndex (e : PlaneRay) (i j : ℤ) :
    (e.addIndex i).addIndex j = e.addIndex (i + j) := by
  unfold PlaneRay.addIndex
  congr 1
  funext s
  push_cast
  ring

/-- Shifting the index commutes with the stopped sequence (the exit times read only `η`). -/
theorem sequence_addIndex (e : PlaneRay) (j : ℤ) :
    Ray.addIndex e.sequence j = (e.addIndex j).sequence := rfl

/-- The branch of a ray reads only its trace: shifting the index does not change it. -/
theorem planeBranch_addIndex (z : ℂ) (γ : Ray) (j : ℤ) :
    planeBranch z (Ray.addIndex γ j) = planeBranch z γ := rfl

theorem walkAround_addIndex {ι : Type} (z : ι → ℂ) (L R : ι → Ray) (j : ℤ) (i i' : ι) :
    walkAround z L (fun n => Ray.addIndex (R n) j) i i' = walkAround z L R i i' := rfl

/-! ### The translation chart of the plane -/

section Translate

variable (z : ℂ)

theorem bij_translate : SupercriticalConformalCovariance.IsConformalBijection
    (fun w => w + z) ((⊤ : Window) : Set ℂ) ((⊤ : Window) : Set ℂ) := by
  rw [N24_5.coe_top_window]
  refine ⟨(differentiable_id.add_const z).differentiableOn, fun _ _ => mem_univ _,
    fun x _ y _ h => add_right_cancel h, fun w _ => ⟨w - z, mem_univ _, by ring⟩⟩

/-- The pushed test of the translation. -/
def tpush (φ : Test ⊤) : Test ⊤ :=
  SupercriticalConformalCovariance.confPushTest (bij_translate z) φ

theorem deriv_translate (w : ℂ) : deriv (fun v => v + z) w = 1 := by simp

theorem tpush_add (φ : Test ⊤) (w : ℂ) : tpush z φ (w + z) = φ w := by
  have hU : IsOpen ((⊤ : Window) : Set ℂ) := (⊤ : Window).isOpen
  have hd : DifferentiableOn ℂ (fun v => v + z) ((⊤ : Window) : Set ℂ) :=
    (differentiable_id.add_const z).differentiableOn
  have hi : InjOn (fun v => v + z) ((⊤ : Window) : Set ℂ) := fun x _ y _ h => add_right_cancel h
  have hw : w ∈ ((⊤ : Window) : Set ℂ) := by rw [N24_5.coe_top_window]; exact mem_univ _
  have hinv : ∀ v ∈ ((⊤ : Window) : Set ℂ),
      Function.invFunOn (fun v => v + z) ((⊤ : Window) : Set ℂ) (v + z) = v :=
    fun v hv => hi.leftInvOn_invFunOn hv
  have hderiv : deriv (Function.invFunOn (fun v => v + z) ((⊤ : Window) : Set ℂ)) (w + z) = 1 := by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv hU hd hi hinv ⟨w, hw, rfl⟩
    rw [hinv w hw, deriv_translate] at h
    simpa using h.deriv
  change ((⊤ : Window) : Set ℂ).indicator (fun y =>
    ‖deriv (Function.invFunOn (fun v => v + z) ((⊤ : Window) : Set ℂ)) y‖ ^ 2 *
      φ (Function.invFunOn (fun v => v + z) ((⊤ : Window) : Set ℂ) y)) (w + z) = _
  have hm : w + z ∈ ((⊤ : Window) : Set ℂ) := by rw [N24_5.coe_top_window]; exact mem_univ _
  rw [indicator_of_mem hm, hderiv, hinv w hw]
  simp

theorem pullAdd_translate_spec (c : ℝ) (h : Fld ⊤) :
    PullAdd (fun w => w + z) (fun _ => c) h
      (SupercriticalConformalCovariance.ZBConformal.distPullback (bij_translate z) h +
        Distribution.ofFun (⊤ : Window) (fun _ : ℂ => c) volume ⊤) := by
  intro φ
  refine ⟨tpush z φ, ?_, fun w _ => ?_, ?_⟩
  · intro y _
    have hm : y - z ∈ points (⊤ : Window) := by
      show y - z ∈ ((⊤ : Window) : Set ℂ); rw [N24_5.coe_top_window]; exact mem_univ _
    exact ⟨y - z, hm, by ring⟩
  · show tpush z φ (w + z) * ‖deriv (fun v => v + z) w‖ ^ 2 = φ w
    rw [deriv_translate, norm_one, one_pow, mul_one]
    exact tpush_add z φ w
  · show SupercriticalConformalCovariance.ZBConformal.distPullback (bij_translate z) h φ +
      Distribution.ofFun (⊤ : Window) (fun _ : ℂ => c) volume ⊤ φ = _
    rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
      Distribution.ofFun_apply ((locallyIntegrable_const c).locallyIntegrableOn _)]
    congr 1
    congr 1
    funext w
    rw [smul_eq_mul, mul_comm]

/-- The witness of the translation pullback is unique. -/
theorem pullAdd_translate_unique {c : ℝ} {h k k' : Fld ⊤}
    (hk : PullAdd (fun w => w + z) (fun _ => c) h k)
    (hk' : PullAdd (fun w => w + z) (fun _ => c) h k') : k = k' := by
  refine N25_2Pin.fld_ext fun φ => ?_
  obtain ⟨ψ, hψs, hψ, he⟩ := hk φ
  obtain ⟨ψ', hψs', hψ', he'⟩ := hk' φ
  have hf : ∀ w ∈ points (⊤ : Window), deriv (fun v => v + z) w ≠ 0 := fun w _ => by
    rw [deriv_translate]; exact one_ne_zero
  rw [he, he', N9_5.push_unique hf φ hψs hψs' hψ hψ']

/-- **Moving the field by `c + d` is moving it by `c`, then shifting by `d`.** -/
theorem moveField_add (c d : ℝ) (h : Fld ⊤) :
    moveField ⊤ z (c + d) h = shift (moveField ⊤ z c h) d := by
  have hsc : PullAdd (fun w => w + z) (fun _ => c) h (moveField ⊤ z c h) :=
    Classical.epsilon_spec ⟨_, pullAdd_translate_spec z c h⟩
  have hsd : PullAdd (fun w => w + z) (fun _ => c + d) h (moveField ⊤ z (c + d) h) :=
    Classical.epsilon_spec ⟨_, pullAdd_translate_spec z (c + d) h⟩
  have hsh : PullAdd (fun w => w + z) (fun _ => c + d) h (shift (moveField ⊤ z c h) d) := by
    intro φ
    obtain ⟨ψ, hψs, hψ, he⟩ := hsc φ
    refine ⟨ψ, hψs, hψ, ?_⟩
    rw [N25_2Pin.shift_apply, he, mass, integral_const_mul, integral_const_mul]
    ring
  exact pullAdd_translate_unique z hsd hsh

end Translate

theorem reduceField_shift {U : Window} (r : ℝ) (H : Fld U) :
    reduceField r (shift H r) = reduceField r H :=
  Quot.sound ⟨-1, by rw [N25_2Pin.shift_shift]; push_cast; rw [show r + -1 * r = 0 by ring,
    N25_2Pin.shift_zero]⟩

/-! ### Turning the angle by `2π` -/

/-- For the flow seed, a whole turn of the angle moves the field by exactly the period. -/
theorem flow_turn {k : ℝ} (hk : 0 < k) :
    (2 * π) * (Seed.flow k 0 0).σ = (Seed.flow k 0 0).r := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  simp only [Seed.σ, Seed.r, Seed.flow, chi, QuantumZipper.chiC, lam, InteractingSLE.sleLambda,
    mul_zero, zero_div, add_zero]
  field_simp
  rw [hsq]
  ring

theorem measurable_planeRay_addIndex (j : ℤ) : Measurable fun e : PlaneRay => e.addIndex j := by
  set obs := fun a : PlaneRay =>
    (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))
  set G : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) × Bool × Bool → (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) × Bool × Bool :=
    fun t => (fun s => t.1 s + j * fullTurn, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
  have hG : Measurable G := by
    refine Measurable.prodMk ?_ measurable_snd
    exact measurable_pi_iff.2 fun s => ((measurable_pi_apply s).comp measurable_fst).add_const _
  have hcomp : obs ∘ (fun e : PlaneRay => e.addIndex j) = G ∘ obs := by
    funext a
    have hc : Continuous (fun s => a.U s + j * fullTurn) ↔ Continuous a.U :=
      ⟨fun h => by
        have h2 := h.sub (continuous_const (y := (j : ℝ) * fullTurn))
        convert h2 using 1
        funext s
        simp,
        fun h => h.add continuous_const⟩
    simp only [Function.comp_apply, obs, G, PlaneRay.addIndex, hc]
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap obs _) ≤ MeasurableSpace.comap obs _
  rw [MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hG.comap_le

theorem measurable_ray_addIndex (j : ℤ) : Measurable fun γ : Ray => Ray.addIndex γ j :=
  measurable_pi_iff.2 fun n => (measurable_planeRay_addIndex j).comp (measurable_pi_apply n)

/-- **The turn of the alignment**, the missing input: under the entrance law, if the lift of
index `i` is aligned with a field `H` of the sampled height class, the lift of index `i + 1` is
aligned with `H` shifted by the period. (Shifting `U` by a whole turn shifts the opening
corrections by `-r`, and the constant `r` passes unchanged through the exterior and opening
charts.) -/
def AlignTurn (p : Seed) : Prop :=
  ∀ᵐ y ∂(entrance p), ∀ (i : ℤ) (H : PlaneField), reduceField p.r H = y.2 →
    (y.1.addIndex i).aligned p H → (y.1.addIndex (i + 1)).aligned p (shift H p.r)

/-- **A ray sample at `θ` is, with its index shifted by one, a ray sample at `θ + 2π`.** -/
theorem raySample_turn {k : ℝ} (hk : 0 < k) (hA : AlignTurn (.flow k 0 0)) {P : Measure Ω}
    {z : ℂ} {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray}
    (hs : RaySample (.plane (period k)) (.flow k 0 0) P z θ h γ) :
    RaySample (.plane (period k)) (.flow k 0 0) P z (θ + 2 * π) h
      (fun x => Ray.addIndex (γ x) 1) := by
  obtain ⟨hz, hγ, hrest⟩ := hs
  refine ⟨hz, (measurable_ray_addIndex 1).comp_aemeasurable hγ, ?_⟩
  have hU : (Background.plane (period k)).U = ⊤ := rfl
  simp only [hU, ite_true] at hrest ⊢
  obtain ⟨e, hlaw, hae⟩ := hrest
  have hH : ∀ x, moveField ⊤ z ((θ + 2 * π) * (Seed.flow k 0 0).σ) (h x) =
      shift (moveField ⊤ z (θ * (Seed.flow k 0 0).σ) (h x)) (Seed.flow k 0 0).r := fun x => by
    rw [add_mul, flow_turn hk, moveField_add]
  refine ⟨e, ?_, ?_⟩
  · convert hlaw using 3 with x
    exact (congrArg (reduceField _) (hH x)).trans (reduceField_shift _ _)
  · have hA' := hA
    unfold AlignTurn at hA'
    rw [← hlaw.2] at hA'
    have hAx := ae_of_ae_map hlaw.1 hA'
    filter_upwards [hae, hAx] with x ⟨i, hal, hseq⟩ hAt
    refine ⟨i + 1, ?_, ?_⟩
    · exact (hH x) ▸ hAt i _ rfl hal
    · rw [hseq, sequence_addIndex, addIndex_addIndex]

/-- **A plane sample at `θ` is, with its indices shifted by one, a plane sample at `θ + 2π`.** -/
theorem planeSamples_turn {ι : Type} {k θ : ℝ} (hA : AlignTurn (.flow k 0 0)) {P : Measure Ω}
    {z : ι → ℂ} {h : Ω → PlaneField} {R : Ω → ι → Ray} (hs : planeSamples k θ P z h R) :
    planeSamples k (θ + 2 * π) P z h (fun x n => Ray.addIndex (R x n) 1) := by
  obtain ⟨hk, hfit, hP, hh, hray⟩ := hs
  exact ⟨hk, hfit, hP, hh, fun i => raySample_turn hk.1 hA (hray i)⟩

/-- The angle `-π/2` turned once is `π/2 + π`. -/
theorem planeSamples_turn' {k : ℝ} (hA : AlignTurn (.flow k 0 0)) {P : Measure Ω}
    {z : ℕ → ℂ} {h : Ω → PlaneField} {R : Ω → ℕ → Ray} (hs : planeSamples k (-π / 2) P z h R) :
    planeSamples k (π / 2 + π) P z h (fun x n => Ray.addIndex (R x n) 1) := by
  have e : π / 2 + π = -π / 2 + 2 * π := by ring
  rw [e]
  exact planeSamples_turn hA hs

/-! ### The alignment turn for the entrance law -/

section Turn

/-- **`AlignTurn` from the time-zero exterior charts of the entrance rays.** -/
theorem alignTurn_of {p : Seed}
    (hcan : ∀ᵐ y ∂(entrance p), reciprocalDisk (y.1.trace 0) 0 (y.1.inv 0)) : AlignTurn p := by
  filter_upwards [hcan] with y hy i H _ hal
  exact aligned_turn hy p i H hal

/-- **`AlignTurn` for every entrance law.** -/
theorem alignTurn_of_entrance {p : Seed} (hJ : IsEntrance p (entrance p)) : AlignTurn p :=
  alignTurn_of (hJ.2.2.1.mono fun y hy => reciprocalDisk_of_canonical hy 0)

/-- **`AlignTurn` for a good seed**, from the existence of the entrance law (21.2). -/
theorem alignTurn (p : Seed) (hp : p.good) : AlignTurn p :=
  alignTurn_of_entrance (Classical.epsilon_spec (n21_2 p hp).2)

theorem flow_good {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  simp only [Seed.flow, mul_zero, zero_div, add_zero]
  linarith [hk.2]

end Turn

end IGBlueprint.Lib.PlaneTurn
