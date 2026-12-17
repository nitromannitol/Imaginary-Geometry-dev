import IGBlueprint.S31Winding
import IGBlueprint.Lib.N24_5D
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N21_3ExtLog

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

/-! ### The opening does not see a whole turn of the lifted word -/

section Opening

theorem cis_sub_two_pi (u : ℝ) : cis (u - 2 * π) = cis u := by
  have h := N21_2.cis_add u (2 * π * ((-1 : ℤ) : ℝ))
  rw [N21_2.cis_int, mul_one] at h
  convert h using 2
  push_cast
  ring

/-- The lifted word of the next index is the lifted word turned once. -/
theorem lifted_addIndex_succ (e : PlaneRay) (ρ : ℝ) (i : ℤ) :
    (e.addIndex (i + 1)).lifted ρ 0 =
      CircleWord.reciprocal (-(e.addIndex i).U 0 - 2 * π) (-(e.addIndex i).V 0 - 2 * π) ρ := by
  simp only [PlaneRay.lifted, PlaneRay.addIndex, PlaneRay.V, fullTurn]
  congr 1 <;> push_cast <;> ring

variable (w v ρ : ℝ) (z : ℂ) (R x : ℝ)

/-- The opening of the turned word, with the same target, radius and anchor. -/
abbrev before : Opening := ⟨CircleWord.reciprocal w v ρ, z, R, x⟩
abbrev after : Opening := ⟨CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ, z, R, x⟩

theorem poleImage_turn : (after w v ρ z R x).poleImage = (before w v ρ z R x).poleImage := by
  simp only [Opening.poleImage, CircleWord.reciprocal, cis_sub_two_pi]

theorem f_turn : (after w v ρ z R x).f = (before w v ρ z R x).f := by
  funext u
  simp only [Opening.f, poleImage_turn]

theorem inv_turn : (after w v ρ z R x).inv = (before w v ρ z R x).inv := by
  funext u
  simp only [Opening.inv, poleImage_turn]

theorem pivot_turn : (after w v ρ z R x).pivot = (before w v ρ z R x).pivot := by
  unfold Opening.pivot
  rw [poleImage_turn]
  congr 1
  funext y
  have e : (CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ).w + y = (w + y) - 2 * π := by
    show w - 2 * π + y = _; ring
  rw [e, cis_sub_two_pi]
  rfl

theorem gap_turn (i : Fin 1) :
    (CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ).gap i =
      (CircleWord.reciprocal w v ρ).gap i := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  show v - 2 * π + 2 * π * ((1 : ℤ) : ℝ) - (w - 2 * π) = v + 2 * π * ((1 : ℤ) : ℝ) - w
  ring

theorem location_turn (i : Fin 1) :
    (after w v ρ z R x).location i = (before w v ρ z R x).location i := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  unfold Opening.location
  rw [inv_turn]
  show ((before w v ρ z R x).inv (cis (v - 2 * π))).re = ((before w v ρ z R x).inv (cis v)).re
  rw [cis_sub_two_pi]

theorem rho_turn : (CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ).ρ =
    (CircleWord.reciprocal w v ρ).ρ := by
  funext (i : Fin 1)
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rfl

theorem word_turn : (after w v ρ z R x).word = (before w v ρ z R x).word := by
  unfold Opening.word
  have hg : (CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ).gap =
      (CircleWord.reciprocal w v ρ).gap := funext (gap_turn w v ρ)
  have hl : (after w v ρ z R x).location = (before w v ρ z R x).location :=
    funext (location_turn w v ρ z R x)
  simp only [pivot_turn]
  rw [hg, hl, rho_turn]
  rfl

theorem legal_turn :
    (CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ).legal ↔ (CircleWord.reciprocal w v ρ).legal := by
  have hg : (CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ).gap =
      (CircleWord.reciprocal w v ρ).gap := funext (gap_turn w v ρ)
  unfold CircleWord.legal CircleWord.ordered
  rw [hg, rho_turn]
  rfl

theorem valid_turn : (after w v ρ z R x).valid ↔ (before w v ρ z R x).valid := by
  unfold Opening.valid
  rw [word_turn, poleImage_turn]
  have hv : ∀ i : Fin 1, cis ((after w v ρ z R x).a.v i) = cis ((before w v ρ z R x).a.v i) := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact cis_sub_two_pi v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(legal_turn w v ρ).1 h1, h2, h3, fun i => (hv i) ▸ h4 i, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(legal_turn w v ρ).2 h1, h2, h3, fun i => (hv i).symm ▸ h4 i, h5⟩

theorem unforced_turn : (after w v ρ z R x).unforced ↔ (before w v ρ z R x).unforced := by
  unfold Opening.unforced
  rw [pivot_turn]
  have hg : (CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ).gap =
      (CircleWord.reciprocal w v ρ).gap := funext (gap_turn w v ρ)
  show (∀ i, ((CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ).gap i < _ → x < 0) ∧ _) ↔ _
  rw [hg]
  rfl

end Opening

/-! ### Logarithms with prescribed value are unique on a connected set -/

section Log

theorem not_int_half (m : ℤ) (h : (m : ℝ) = 1 / 2 ∨ (m : ℝ) = -1 / 2) : 0 = (1 : ℤ) := by
  rcases h with h | h
  · have h2 : ((2 * m : ℤ) : ℝ) = (1 : ℤ) := by push_cast; rw [h]; norm_num
    have := Int.cast_injective (α := ℝ) h2
    omega
  · have h2 : ((2 * m : ℤ) : ℝ) = (-1 : ℤ) := by push_cast; rw [h]; norm_num
    have := Int.cast_injective (α := ℝ) h2
    omega

theorem logAt_unique {A : Set ℂ} (hA : IsPreconnected A) {f : ℂ → ℂ} {z v : ℂ} (hz : z ∈ A)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g A ∧ g z = v ∧ ∀ x ∈ A, Complex.exp (g x) = f x) :
    EqOn (logAt A f z v) g A := by
  have hs : DifferentiableOn ℂ (logAt A f z v) A ∧ logAt A f z v z = v ∧
      ∀ x ∈ A, Complex.exp (logAt A f z v x) = f x :=
    Classical.epsilon_spec (p := fun g => DifferentiableOn ℂ g A ∧ g z = v ∧
      ∀ x ∈ A, Complex.exp (g x) = f x) ⟨g, hg⟩
  set g' := logAt A f z v
  have hd : ∀ x ∈ A, ∃ n : ℤ, g' x - g x = n * (2 * π * Complex.I) := fun x hx =>
    Complex.exp_eq_one_iff.1 (by
      rw [Complex.exp_sub, hs.2.2 x hx, ← hg.2.2 x hx, div_self (Complex.exp_ne_zero _)])
  set u : ℂ → ℝ := fun x => (g' x - g x).im / (2 * π)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hre : ∀ x ∈ A, (g' x - g x).re = 0 := by
    intro x hx
    obtain ⟨n, hn⟩ := hd x hx
    rw [hn]; simp
  have hint : ∀ x ∈ A, ∃ n : ℤ, u x = n := by
    intro x hx
    obtain ⟨n, hn⟩ := hd x hx
    have him : (g' x - g x).im = n * (2 * π) := by rw [hn]; simp
    exact ⟨n, by show (g' x - g x).im / (2 * π) = n; rw [him]; field_simp⟩
  have hc : ContinuousOn u A :=
    ((Complex.continuous_im.comp_continuousOn (hs.1.continuousOn.sub hg.1.continuousOn)).div_const _)
  have hu0 : u z = 0 := by simp only [u, hs.2.1, hg.2.1, sub_self, Complex.zero_im, zero_div]
  have hconst : ∀ x ∈ A, u x = 0 := by
    intro x hx
    obtain ⟨n, hn⟩ := hint x hx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hn] at hlt
      have h1 : n < 0 := by exact_mod_cast hlt
      have h2 : n ≤ -1 := by omega
      have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast h2
      have hmem : (-1 / 2 : ℝ) ∈ Icc (u x) (u z) := by
        rw [hu0, hn]
        exact ⟨by linarith, by norm_num⟩
      obtain ⟨y, hy, hyv⟩ := hA.intermediate_value hx hz hc hmem
      obtain ⟨m, hm⟩ := hint y hy
      have := not_int_half m (Or.inr (hm ▸ hyv))
      omega
    · rw [hn] at hgt
      have h1 : 0 < n := by exact_mod_cast hgt
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h1
      have hmem : (1 / 2 : ℝ) ∈ Icc (u z) (u x) := by
        rw [hu0, hn]
        exact ⟨by norm_num, by linarith⟩
      obtain ⟨y, hy, hyv⟩ := hA.intermediate_value hz hx hc hmem
      obtain ⟨m, hm⟩ := hint y hy
      have := not_int_half m (Or.inl (hm ▸ hyv))
      omega
  intro x hx
  have him : (g' x - g x).im = 0 := by
    have h := hconst x hx
    simp only [u, div_eq_zero_iff, hpi, or_false] at h
    exact h
  have h0 : g' x - g x = 0 := Complex.ext (by rw [hre x hx]; rfl) (by rw [him]; rfl)
  exact sub_eq_zero.1 h0

/-- Shifting the prescribed value by whole turns shifts the logarithm. -/
theorem logAt_turn {A : Set ℂ} (hA : IsPreconnected A) {f : ℂ → ℂ} {z v : ℂ} (hz : z ∈ A)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g A ∧ g z = v ∧ ∀ x ∈ A, Complex.exp (g x) = f x)
    (n : ℤ) :
    EqOn (logAt A f z (v + n * (2 * π * Complex.I))) (fun x => logAt A f z v x + n * (2 * π * Complex.I))
      A := by
  intro x hx
  show _ = logAt A f z v x + _
  rw [logAt_unique hA hz hg hx]
  refine logAt_unique hA hz ⟨hg.1.add_const _, by rw [hg.2.1], fun y hy => ?_⟩ hx
  rw [Complex.exp_add, hg.2.2 y hy, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Log

/-! ### The corrections of the turned opening -/

section Correction

variable (w v ρ : ℝ) (z : ℂ) (R x : ℝ)

theorem total_reciprocal : (CircleWord.reciprocal w v ρ).total = ρ := by
  unfold CircleWord.total
  exact (Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.reciprocal w v ρ).ρ i)).trans rfl

theorem strength_turn (q : ℝ) :
    (CircleWord.reciprocal (w - 2 * π) (v - 2 * π) ρ).strength q =
      (CircleWord.reciprocal w v ρ).strength q := by
  unfold CircleWord.strength
  rw [total_reciprocal, total_reciprocal]

/-- The two logarithms read by the opening exist (they are explicit: the chart is a Möbius map
with its pole away from the ball). -/
def LogsExist : Prop :=
  let o := before w v ρ z R x
  let B := Metric.ball (0 : ℂ) (3 * o.R)
  (∃ g : ℂ → ℂ, DifferentiableOn ℂ g B ∧ g 0 = o.a.w * Complex.I ∧ ∀ u ∈ B, Complex.exp (g u) = o.f u) ∧
  (∃ g : ℂ → ℂ, DifferentiableOn ℂ g B ∧
    g 0 = Real.log ‖deriv o.f 0‖ + (o.a.w + π / 2) * Complex.I ∧
    ∀ u ∈ B, Complex.exp (g u) = deriv o.f u)

/-- **A whole turn of the lifted word lowers the correction by `π(2+ρ)/√q`.** -/
theorem correction_turn (q b : ℝ) (hR : 0 < R) (hlog : LogsExist w v ρ z R x) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (3 * R)) :
    (after w v ρ z R x).correction q b u =
      (before w v ρ z R x).correction q b u - π * (2 + ρ) / Real.sqrt q := by
  obtain ⟨⟨g, hg⟩, ⟨d, hd⟩⟩ := hlog
  have hB : IsPreconnected (Metric.ball (0 : ℂ) (3 * R)) := (convex_ball _ _).isPreconnected
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (3 * R) := Metric.mem_ball_self (by positivity)
  set L := (before w v ρ z R x).lift u
  set D := (before w v ρ z R x).dlift u
  have hlift : (after w v ρ z R x).lift u = L + ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
    have h := logAt_turn hB h0 hg (-1) hu
    have e : ((after w v ρ z R x).a.w : ℂ) * Complex.I =
        ((before w v ρ z R x).a.w : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
      show ((w - 2 * π : ℝ) : ℂ) * Complex.I = (w : ℂ) * Complex.I + _
      push_cast; ring
    show logAt (Metric.ball (0 : ℂ) (3 * R)) (after w v ρ z R x).f 0
      ((after w v ρ z R x).a.w * Complex.I) u = _
    rw [f_turn, e]
    exact h
  have hdlift : (after w v ρ z R x).dlift u = D + ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
    have h := logAt_turn hB h0 hd (-1) hu
    have e : (Real.log ‖deriv (after w v ρ z R x).f 0‖ : ℂ) +
        ((after w v ρ z R x).a.w + π / 2) * Complex.I =
        (Real.log ‖deriv (before w v ρ z R x).f 0‖ : ℂ) +
          ((before w v ρ z R x).a.w + π / 2) * Complex.I +
          ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
      rw [f_turn]
      show _ + (((w - 2 * π : ℝ) : ℂ) + π / 2) * Complex.I = _ + ((w : ℂ) + π / 2) * Complex.I + _
      push_cast; ring
    show logAt (Metric.ball (0 : ℂ) (3 * R)) (deriv (after w v ρ z R x).f) 0
      ((Real.log ‖deriv (after w v ρ z R x).f 0‖ : ℂ) +
        ((after w v ρ z R x).a.w + π / 2) * Complex.I) u = _
    rw [e, f_turn]
    exact h
  have hst : (after w v ρ z R x).a.strength q = (before w v ρ z R x).a.strength q :=
    strength_turn w v ρ q
  have hs : (before w v ρ z R x).a.strength q = chi q + (2 + ρ) / (2 * Real.sqrt q) := by
    unfold CircleWord.strength
    rw [total_reciprocal]
  have him : ∀ M : ℂ, (M + ((-1 : ℤ) : ℂ) * (2 * π * Complex.I)).im = M.im - 2 * π := by
    intro M; simp; ring
  have hre : ∀ M : ℂ, (M + ((-1 : ℤ) : ℂ) * (2 * π * Complex.I)).re = M.re := by
    intro M; simp
  unfold Opening.correction
  rw [hlift, hdlift, hst, hs, him, him, hre]
  ring

end Correction

/-! ### A conformal chart moves constant shifts of the field through `pullAdd` -/

section Chart

variable {U V : Window} {f : ℂ → ℂ}

/-- For an injective holomorphic `f : V → U`, `pullAdd V f g h φ = h (P φ) + ∫ g φ` with a test
`P φ` (the conformal push onto `f V`) independent of `h` and `g`, of the same mass as `φ`. -/
theorem pullAdd_formula (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) :
    ∃ P : Test V → Test U, (∀ φ, mass (P φ) = mass φ) ∧
      ∀ g : ℂ → ℝ, ContinuousOn g (points V) → ∀ (h : Fld U) (φ : Test V),
        pullAdd V f g h φ = h (P φ) + ∫ z, g z * φ z := by
  have hd0 : ∀ z ∈ points V, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn V.isOpen hd hi hz
  set Wo : Window := ⟨f '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩
  have hbij : SupercriticalConformalCovariance.IsConformalBijection f V Wo :=
    ⟨hd, hi.bijOn_image⟩
  have hWo : Wo ≤ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hU hz
  set P : Test V → Test U := fun φ =>
    asTest U (SupercriticalConformalCovariance.confPushTest hbij φ)
  have hval : ∀ φ y, P φ y = SupercriticalConformalCovariance.confPushTest hbij φ y :=
    fun φ y => N4_7.asTest_apply hWo _ y
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z :=
    fun z hz => hi.leftInvOn_invFunOn hz
  have hderiv : ∀ z ∈ points V,
      deriv (Function.invFunOn f (points V)) (f z) = (deriv f z)⁻¹ := by
    intro z hz
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hd hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  have hP2 : ∀ φ : Test V, ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
    intro φ z hz
    rw [hval]
    change (Wo : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖ ^ 2 *
      φ (Function.invFunOn f (points V) y)) (f z) * _ = _
    rw [indicator_of_mem (show f z ∈ (Wo : Set ℂ) from ⟨z, hz, rfl⟩), hderiv z hz, hinv z hz,
      norm_inv]
    have hn : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
    field_simp
  have hP1 : ∀ φ : Test V, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V := by
    intro φ
    have he : (P φ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest hbij φ :=
      funext (hval φ)
    rw [he]
    exact (SupercriticalConformalCovariance.confPushTest hbij φ).tsupport_subset
  refine ⟨P, fun φ => ?_, fun g hg h φ => ?_⟩
  · have h1 := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hbij φ
      (fun _ => 1)
    simp only [one_mul] at h1
    rw [mass, mass, ← h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => hval φ y)
  have hspec : PullAdd f g h (pullAdd V f g h) := by
    refine Classical.epsilon_spec (p := PullAdd f g h)
      ⟨SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) +
        Distribution.ofFun V g volume ⊤, fun φ => ⟨P φ, hP1 φ, hP2 φ, ?_⟩⟩
    show SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) φ +
      Distribution.ofFun V g volume ⊤ φ = _
    rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
      N4_7.restrictField_apply hWo,
      Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul, mul_comm]
  obtain ⟨ψ, hψs, hψ, hkφ⟩ := hspec φ
  have hψe : ψ = P φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ hn ((hψ z hz).trans (hP2 φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hψs h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hP1 φ h'))]
  rw [hkφ, hψe]

/-- **Shifting the field by `c` and the added function by `-c'` shifts the pullback by
`c - c'`.** Only the values of the added functions on `V` matter. -/
theorem pullAdd_shift (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) {g g' : ℂ → ℝ} (hg : ContinuousOn g (points V))
    (c c' : ℝ) (hg' : EqOn g' (fun z => g z - c') (points V)) (h : Fld U) :
    pullAdd V f g' (shift h c) = shift (pullAdd V f g h) (c - c') := by
  obtain ⟨P, hm, hP⟩ := pullAdd_formula hd hi hU
  have hgc : ContinuousOn g' (points V) := (hg.sub continuousOn_const).congr hg'
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [hP g' hgc, N25_2Pin.shift_apply, N25_2Pin.shift_apply, hP g hg, hm]
  have he : ∫ z, g' z * φ z = ∫ z, (g z * φ z - c' * φ z) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · show g' z * φ z = g z * φ z - c' * φ z
      rw [hg' hz]; ring
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h')
      show g' z * φ z = g z * φ z - c' * φ z
      rw [h0]; ring
  rw [he, integral_sub (N25_2.integrable_mul_test hg φ)
    (N25_2.integrable_mul_test (continuousOn_const (c := c')) φ), integral_const_mul, mass]
  ring

end Chart

/-! ### The exterior chart of the time-zero hull -/

section Exterior

theorem points_punctured : points punctured = (N21_3.puncDisc : Set ℂ) := by
  show interior (D \ {0}) = Metric.ball 0 1 \ {0}
  exact (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq

theorem continuousOn_chartTerm {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    ContinuousOn (e.chartTerm p s) (e.exterior s) := by
  have hQ := (N21_3.extLog_Q_spec hf).1.continuousOn
  have hL := (N21_3.extLog_L_spec hf).1.continuousOn
  unfold PlaneRay.chartTerm
  exact ((((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hQ)).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hL))).add
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hQ))).add
    continuousOn_const).sub continuousOn_const

/-- **The plane-to-punctured-disc pullback of `aligned` moves a constant shift of the field.** -/
theorem exterior_shift {e : PlaneRay} (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) (p : Seed)
    (H : PlaneField) (c : ℝ) :
    pullAdd punctured (localCoord (e.inv 0)) (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z))
        (shift H c) =
      shift (pullAdd punctured (localCoord (e.inv 0))
        (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z)) H) c := by
  have hF := N21_3.isConformalBijection_chart hf
  have hd : DifferentiableOn ℂ (localCoord (e.inv 0)) (points punctured) := by
    rw [points_punctured]; exact hF.1
  have hi : InjOn (localCoord (e.inv 0)) (points punctured) := by
    rw [points_punctured]; exact hF.2.injOn
  have hU : MapsTo (localCoord (e.inv 0)) (points punctured) (points (⊤ : Window)) :=
    fun _ _ => by show _ ∈ ((⊤ : Window) : Set ℂ); rw [N24_5.coe_top_window]; exact mem_univ _
  have hmaps : MapsTo (localCoord (e.inv 0)) (points punctured) (e.exterior 0) := by
    rw [points_punctured, ← N21_3.exterior_eq hf]
    exact fun w hw => ⟨w, hw, rfl⟩
  have hg : ContinuousOn (fun z => -e.chartTerm p 0 (localCoord (e.inv 0) z)) (points punctured) :=
    ((continuousOn_chartTerm hf p).comp hd.continuousOn hmaps).neg
  have h := pullAdd_shift hd hi hU hg c 0 (fun z _ => (sub_zero _).symm) H
  rw [sub_zero] at h
  exact h

end Exterior

/-! ### The two logarithms of the opening chart exist -/

section Logs

variable (w v ρ : ℝ) (z : ℂ) (R x : ℝ)

theorem f_apply (u : ℂ) :
    (before w v ρ z R x).f u = Complex.exp (w * Complex.I) * star z / z * (u - z) / (u - star z) :=
  rfl

theorem hasDerivAt_f {u : ℂ} (hu : u - star z ≠ 0) :
    HasDerivAt (before w v ρ z R x).f
      (Complex.exp (w * Complex.I) * star z / z * (z - star z) / (u - star z) ^ 2) u := by
  set P := Complex.exp (w * Complex.I) * star z / z
  have h := (((hasDerivAt_id u).sub_const z).const_mul P).div
    ((hasDerivAt_id u).sub_const (star z)) hu
  have e : (before w v ρ z R x).f = fun u => P * (id u - z) / (id u - star z) := rfl
  rw [e]
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- **`LogsExist` for every opening with its target high above the ball.** -/
theorem logsExist (hR : 0 < R) (hz : 8 * R < z.im) : LogsExist w v ρ z R x := by
  have hzim : 0 < z.im := by linarith
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hzim; exact lt_irrefl _ hzim
  have hzs0 : star z ≠ 0 := star_ne_zero.2 hz0
  have hsmall : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R), ∀ a : ℂ, ‖a‖ = ‖z‖ → ‖u / a‖ < 1 := by
    intro u hu a ha
    have hu' : ‖u‖ < 3 * R := by simpa using hu
    have ha0 : 0 < ‖a‖ := by rw [ha]; linarith [Complex.im_le_norm z]
    rw [norm_div, div_lt_one ha0, ha]
    linarith [Complex.im_le_norm z]
  have hslit : ∀ a : ℂ, ‖a‖ < 1 → 1 - a ∈ Complex.slitPlane := fun a ha =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by
      rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm a]))
  have hne : ∀ a : ℂ, ‖a‖ < 1 → 1 - a ≠ 0 := fun a ha => Complex.slitPlane_ne_zero (hslit a ha)
  have hz1 : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R), ‖u / z‖ < 1 := fun u hu => hsmall u hu z rfl
  have hz2 : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R), ‖u / star z‖ < 1 :=
    fun u hu => hsmall u hu (star z) (norm_star z)
  have hden : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R), u - star z ≠ 0 := by
    intro u hu h
    apply hne _ (hz2 u hu)
    rw [show u = star z by linear_combination h, div_self hzs0, sub_self]
  -- the derivative at the tip
  set t : ℝ := 2 * z.im / Complex.normSq z
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  have ht : 0 < t := by positivity
  have hsub : z - star z = 2 * z.im * Complex.I := by
    apply Complex.ext <;> simp; ring
  have hmul : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  have hf0 : Complex.exp (w * Complex.I) * star z / z * (z - star z) / (0 - star z) ^ 2 =
      (t : ℂ) * (Complex.exp (w * Complex.I) * Complex.I) := by
    have htc : (t : ℂ) = 2 * z.im / (z * star z) := by
      rw [hmul]; show ((2 * z.im / Complex.normSq z : ℝ) : ℂ) = _; push_cast; ring
    rw [htc, hsub]
    field_simp
    ring
  have hd0 : deriv (before w v ρ z R x).f 0 = (t : ℂ) * (Complex.exp (w * Complex.I) * Complex.I) := by
    rw [(hasDerivAt_f w v ρ z R x (by rw [zero_sub]; exact neg_ne_zero.2 hzs0)).deriv, hf0]
  have hnorm : ‖deriv (before w v ρ z R x).f 0‖ = t := by
    rw [hd0, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    ring
  have hA : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R),
      DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 - u / z)) u := fun u hu =>
    ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const z)).clog (hslit _ (hz1 u hu))
  have hB : ∀ u ∈ Metric.ball (0 : ℂ) (3 * R),
      DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 - u / star z)) u := fun u hu =>
    ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.div_const (star z))).clog
      (hslit _ (hz2 u hu))
  refine ⟨⟨fun u => (w : ℂ) * Complex.I + Complex.log (1 - u / z) - Complex.log (1 - u / star z),
    ?_, ?_, ?_⟩, ⟨fun u => ((Real.log ‖deriv (before w v ρ z R x).f 0‖ : ℝ) : ℂ) +
      ((w : ℂ) + (π : ℂ) / 2) * Complex.I - 2 * Complex.log (1 - u / star z), ?_, ?_, ?_⟩⟩
  · intro u hu
    exact (((differentiableAt_const _).add (hA u hu)).sub (hB u hu)).differentiableWithinAt
  · show (w : ℂ) * Complex.I + Complex.log (1 - 0 / z) - Complex.log (1 - 0 / star z) =
      (w : ℂ) * Complex.I
    simp
  · intro u hu
    show _ = Complex.exp (w * Complex.I) * star z / z * (u - z) / (u - star z)
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (hne _ (hz1 u hu)),
      Complex.exp_log (hne _ (hz2 u hu))]
    have h1 := hden u hu
    have key : (1 - u / z) / (1 - u / star z) = star z / z * (u - z) / (u - star z) := by
      rw [div_eq_div_iff (hne _ (hz2 u hu)) h1]
      field_simp
      ring
    rw [mul_div_assoc, key]
    ring
  · intro u hu
    exact ((differentiableAt_const _).sub ((hB u hu).const_mul 2)).differentiableWithinAt
  · show _ - 2 * Complex.log (1 - 0 / star z) = ((Real.log ‖deriv (before w v ρ z R x).f 0‖ : ℝ) : ℂ) +
      ((w : ℂ) + (π : ℂ) / 2) * Complex.I
    simp
  · intro u hu
    rw [(hasDerivAt_f w v ρ z R x (hden u hu)).deriv, Complex.exp_sub, Complex.exp_add,
      show (2 : ℂ) * Complex.log (1 - u / star z) = ((2 : ℕ) : ℂ) * Complex.log (1 - u / star z) by
        norm_num,
      Complex.exp_nat_mul, Complex.exp_log (hne _ (hz2 u hu)), hnorm, ← Complex.ofReal_exp,
      Real.exp_log ht, add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have h1 := hden u hu
    have h2 := hne _ (hz2 u hu)
    rw [← hf0, div_div, ← mul_pow,
      show (0 - star z) * (1 - u / star z) = u - star z by field_simp; ring]

end Logs

/-! ### The opening chart moves the constant shift -/

section OpeningChart

variable (w v ρ : ℝ) (z : ℂ) (R x : ℝ)

theorem mem_of_points_hCap {r : ℝ} {u : ℂ} (hu : u ∈ points (hCap r)) : 0 < u.im ∧ ‖u‖ < r := by
  have h : u ∈ halfDisk r := interior_subset hu
  exact ⟨h.1, by simpa using h.2⟩

theorem sub_star_ne (hz : 0 < z.im) {u : ℂ} (hu : 0 < u.im) : u - star z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem opening_chart (hR : 0 < R) (hz : 8 * R < z.im) :
    DifferentiableOn ℂ (before w v ρ z R x).f (points (hCap (2 * R))) ∧
    InjOn (before w v ρ z R x).f (points (hCap (2 * R))) ∧
    MapsTo (before w v ρ z R x).f (points (hCap (2 * R))) (points punctured) := by
  have hzim : 0 < z.im := by linarith
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hzim; exact lt_irrefl _ hzim
  have hzs0 : star z ≠ 0 := star_ne_zero.2 hz0
  have hP : Complex.exp (w * Complex.I) * star z / z ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hzs0) hz0
  have hzz : z - star z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have e : ∀ u, (before w v ρ z R x).f u =
      Complex.exp (w * Complex.I) * star z / z * ((u - z) / (u - star z)) := fun u => by
    rw [f_apply]; ring
  have hPn : ‖Complex.exp (w * Complex.I) * star z / z‖ = 1 := by
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star, one_mul,
      div_self (norm_ne_zero_iff.2 hz0)]
  refine ⟨fun u hu => ?_, fun u1 hu1 u2 hu2 h => ?_, fun u hu => ?_⟩
  · exact (hasDerivAt_f w v ρ z R x
      (sub_star_ne z hzim (mem_of_points_hCap hu).1)).differentiableAt.differentiableWithinAt
  · have h1 := sub_star_ne z hzim (mem_of_points_hCap hu1).1
    have h2 := sub_star_ne z hzim (mem_of_points_hCap hu2).1
    rw [e, e, mul_right_inj' hP, div_eq_div_iff h1 h2] at h
    have h3 : (u1 - u2) * (z - star z) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hzz)
  · obtain ⟨hui, hun⟩ := mem_of_points_hCap hu
    have h1 := sub_star_ne z hzim hui
    have huz : u - z ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      have : u.im ≤ ‖u‖ := Complex.im_le_norm u
      linarith
    have hlt : ‖u - z‖ < ‖u - star z‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp
      nlinarith
    rw [points_punctured]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, e, norm_mul, hPn, one_mul, norm_div,
        div_lt_one (norm_pos_iff.2 h1)]
      exact hlt
    · rw [e, mem_singleton_iff]
      exact mul_ne_zero hP (div_ne_zero huz h1)

theorem continuousOn_correction (hR : 0 < R) (hz : 8 * R < z.im) (q b : ℝ) :
    ContinuousOn ((before w v ρ z R x).correction q b) (Metric.ball (0 : ℂ) (3 * R)) := by
  obtain ⟨⟨g, hg⟩, ⟨d, hd⟩⟩ := logsExist w v ρ z R x hR hz
  have hB : IsPreconnected (Metric.ball (0 : ℂ) (3 * R)) := (convex_ball _ _).isPreconnected
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (3 * R) := Metric.mem_ball_self (by positivity)
  have hl : EqOn (before w v ρ z R x).lift g (Metric.ball (0 : ℂ) (3 * R)) := logAt_unique hB h0 hg
  have hdl : EqOn (before w v ρ z R x).dlift d (Metric.ball (0 : ℂ) (3 * R)) :=
    logAt_unique hB h0 hd
  have hc : ContinuousOn (fun u => (before w v ρ z R x).a.strength q * (g u).im + b * (g u).re -
      chi q * (d u).im) (Metric.ball (0 : ℂ) (3 * R)) :=
    ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hg.1.continuousOn)).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hg.1.continuousOn))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hd.1.continuousOn))
  refine hc.congr fun u hu => ?_
  show _ * ((before w v ρ z R x).lift u).im + _ * ((before w v ρ z R x).lift u).re -
    _ * ((before w v ρ z R x).dlift u).im = _
  rw [hl hu, hdl hu]

/-- **The opening pullback of the turned opening, at the field shifted by `π(2+ρ)/√q`, is the
opening pullback of the original one.** -/
theorem opening_shift (hR : 0 < R) (hz : 8 * R < z.im) (q b : ℝ) (k : Fld punctured) :
    pullAdd (hCap (2 * R)) (after w v ρ z R x).f ((after w v ρ z R x).correction q b)
        (shift k (π * (2 + ρ) / Real.sqrt q)) =
      pullAdd (hCap (2 * R)) (before w v ρ z R x).f ((before w v ρ z R x).correction q b) k := by
  obtain ⟨hd, hi, hU⟩ := opening_chart w v ρ z R x hR hz
  have hsub : points (hCap (2 * R)) ⊆ Metric.ball (0 : ℂ) (3 * R) := fun u hu => by
    have := (mem_of_points_hCap hu).2
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hg := (continuousOn_correction w v ρ z R x hR hz q b).mono hsub
  rw [f_turn]
  have h := pullAdd_shift hd hi hU hg (π * (2 + ρ) / Real.sqrt q) (π * (2 + ρ) / Real.sqrt q)
    (fun u hu => correction_turn w v ρ z R x q b hR (logsExist w v ρ z R x hR hz) (hsub hu)) k
  rw [h, sub_self, N25_2Pin.shift_zero]

end OpeningChart

/-! ### The alignment turn -/

section Turn

theorem reads_turn (w v ρ : ℝ) (z : ℂ) (R x q : ℝ) :
    (after w v ρ z R x).reads q = (before w v ρ z R x).reads q := by
  unfold Opening.reads Opening.interval
  rw [word_turn]

theorem r_eq (p : Seed) : p.r = π * (2 + p.ρ) / Real.sqrt p.q := by
  simp only [Seed.r, lam, InteractingSLE.sleLambda]
  ring

/-- **The alignment turn for one ray.** If the exterior chart of the time-zero hull is a
reciprocal disc map, the lift of index `i` aligned with `H` gives the lift of index `i + 1`
aligned with `H` shifted by `r`. -/
theorem aligned_turn {e : PlaneRay} (hf : reciprocalDisk (e.trace 0) 0 (e.inv 0)) (p : Seed)
    (i : ℤ) (H : PlaneField) (hal : (e.addIndex i).aligned p H) :
    (e.addIndex (i + 1)).aligned p (shift H p.r) := by
  set W := -(e.addIndex i).U 0
  set V := -(e.addIndex i).V 0
  have ha : (e.addIndex (i + 1)).lifted p.ρ 0 = CircleWord.reciprocal (W - 2 * π) (V - 2 * π) p.ρ :=
    lifted_addIndex_succ e p.ρ i
  have ha0 : (e.addIndex i).lifted p.ρ 0 = CircleWord.reciprocal W V p.ρ := rfl
  have hk : pullAdd punctured (localCoord ((e.addIndex (i + 1)).inv 0))
      (fun z => -(e.addIndex (i + 1)).chartTerm p 0 (localCoord ((e.addIndex (i + 1)).inv 0) z))
      (shift H p.r) =
      shift (pullAdd punctured (localCoord ((e.addIndex i).inv 0))
        (fun z => -(e.addIndex i).chartTerm p 0 (localCoord ((e.addIndex i).inv 0) z)) H) p.r :=
    exterior_shift hf p H p.r
  dsimp only [PlaneRay.aligned] at hal ⊢
  rw [hk]
  obtain ⟨⟨o, hoa, hov, hou⟩, hall⟩ := hal
  refine ⟨?_, fun o' ho'a ho'v ho'u => ?_⟩
  · obtain ⟨a, z0, R0, x0⟩ := o
    rw [ha0] at hoa
    change a = _ at hoa
    subst hoa
    exact ⟨after W V p.ρ z0 R0 x0, ha.symm, (valid_turn W V p.ρ z0 R0 x0).2 hov,
      (unforced_turn W V p.ρ z0 R0 x0).2 hou⟩
  · obtain ⟨a, z0, R0, x0⟩ := o'
    rw [ha] at ho'a
    change a = _ at ho'a
    subst ho'a
    have hv := (valid_turn W V p.ρ z0 R0 x0).1 ho'v
    have hu := (unforced_turn W V p.ρ z0 R0 x0).1 ho'u
    have hr := hall (before W V p.ρ z0 R0 x0) ha0.symm hv hu
    change (after W V p.ρ z0 R0 x0).reads p.q (pullAdd (hCap (2 * R0)) (after W V p.ρ z0 R0 x0).f
      ((after W V p.ρ z0 R0 x0).correction p.q p.b) (shift _ p.r))
    rw [r_eq p, opening_shift W V p.ρ z0 R0 x0 hv.2.1 hv.2.2.1, reads_turn]
    exact hr

/-- **`AlignTurn` from the time-zero exterior charts of the entrance rays.** -/
theorem alignTurn_of {p : Seed}
    (hcan : ∀ᵐ y ∂(entrance p), reciprocalDisk (y.1.trace 0) 0 (y.1.inv 0)) : AlignTurn p := by
  filter_upwards [hcan] with y hy i H _ hal
  exact aligned_turn hy p i H hal

/-- Canonical rays carry the reciprocal disc map of every time. -/
theorem reciprocalDisk_of_canonical {e : PlaneRay} (he : e.canonical) (s : ℝ) :
    reciprocalDisk (e.trace s) s (e.inv s) :=
  (((he.2 s).1.2.2.2 s le_rfl).2.1).1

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
