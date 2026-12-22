import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N4_6FieldCompose

/-! # Node 21.2: pushed tests

`IsPush f V φ ψ` says that `ψ` is the area-Jacobian push of `φ` by the conformal map `f` on the
window `V`. A pullback `pullAdd V f g h` is evaluated by any pushed test (`IsPush.apply`). The
relation is closed under composition, inversion and change of the window. -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

/-- `ψ` is the area-Jacobian push of `φ` by `f`. -/
structure IsPush (f : ℂ → ℂ) (V : Window) (φ ψ : ℂ → ℝ) : Prop where
  off : ∀ y ∉ f '' points V, ψ y = 0
  val : ∀ z ∈ points V, ψ (f z) * ‖deriv f z‖ ^ 2 = φ z

/-- The frozen distribution pullback depends only on the map and the additive correction on the
window. -/
theorem pullAdd_congr_window {U V : Window} {f g : ℂ → ℂ} {a b : ℂ → ℝ} (h : Fld U)
    (hfg : EqOn f g (points V)) (hab : EqOn a b (points V)) :
    pullAdd V f a h = pullAdd V g b h := by
  have hde := hfg.deriv V.isOpen
  have him := hfg.image_eq
  have hi (φ : Test V) : (∫ z, a z * φ z) = ∫ z, b z * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · show a z * φ z = b z * φ z
      rw [hab hz]
    · show a z * φ z = b z * φ z
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (φ.tsupport_subset ht)), mul_zero, mul_zero]
  unfold pullAdd
  congr 1
  funext k
  refine propext (forall_congr' fun φ => exists_congr fun ψ => ?_)
  rw [him, hi φ]
  refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun z hz => ?_
  rw [hfg hz, hde hz]

section Push

variable {U V : Window} {f : ℂ → ℂ}

theorem deriv_ne_of_conf (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) {z : ℂ}
    (hz : z ∈ points V) : ‖deriv f z‖ ^ 2 ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))

theorem IsPush.unique (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    {φ ψ ψ' : ℂ → ℝ} (h : IsPush f V φ ψ) (h' : IsPush f V φ ψ') : ψ = ψ' := by
  funext y
  by_cases hy : y ∈ f '' points V
  · obtain ⟨z, hz, rfl⟩ := hy
    exact mul_right_cancel₀ (deriv_ne_of_conf hd hi hz) ((h.val z hz).trans (h'.val z hz).symm)
  · rw [h.off y hy, h'.off y hy]

theorem exists_push (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) (φ : Test V) :
    ∃ ψ : Test U, IsPush f V φ ψ ∧ tsupport (ψ : ℂ → ℝ) ⊆ f '' tsupport (φ : ℂ → ℝ) := by
  obtain ⟨P, hs, -, -, hj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hU
    (continuousOn_const (c := (0 : ℝ)))
  have hp : IsPush f V φ (P φ) :=
    ⟨fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hs φ h), hj φ⟩
  refine ⟨P φ, hp, closure_minimal (fun y hy => ?_) ?_⟩
  · by_contra h
    apply hy
    by_cases hy' : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy'
      have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => h ⟨z, h', rfl⟩
      have := hp.val z hz
      rw [h0] at this
      exact (mul_eq_zero.1 this).resolve_right (deriv_ne_of_conf hd hi hz)
    · exact hp.off y hy'
  · have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
    exact (hK.image_of_continuousOn (hd.continuousOn.mono φ.tsupport_subset)).isClosed

theorem IsPush.rule (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) {φ : Test V} {ψ : Test U} (h : IsPush f V φ ψ) :
    (∀ (u : ℂ → ℝ), ∫ y, u y * ψ y = ∫ z, u (f z) * φ z) ∧
    ∀ (g : ℂ → ℝ), ContinuousOn g (points V) → ∀ k : Fld U,
      pullAdd V f g k φ = k ψ + ∫ z, g z * φ z := by
  have key : ∀ g : ℂ → ℝ, ContinuousOn g (points V) →
      (∀ (u : ℂ → ℝ), ∫ y, u y * ψ y = ∫ z, u (f z) * φ z) ∧
      ∀ k : Fld U, pullAdd V f g k φ = k ψ + ∫ z, g z * φ z := by
    intro g hg
    obtain ⟨P, hs, he, hu, hj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hU hg
    have hp : IsPush f V φ (P φ) :=
      ⟨fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hs φ h), hj φ⟩
    have hP : P φ = ψ := DFunLike.coe_injective (hp.unique hd hi h)
    exact ⟨fun u => hP ▸ hu u φ, fun k => hP ▸ he k φ⟩
  exact ⟨(key _ (continuousOn_const (c := (0 : ℝ)))).1, fun g hg => (key g hg).2⟩

theorem IsPush.apply (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) {φ : Test V} {ψ : Test U} (h : IsPush f V φ ψ)
    {g : ℂ → ℝ} (hg : ContinuousOn g (points V)) (k : Fld U) :
    pullAdd V f g k φ = k ψ + ∫ z, g z * φ z := (h.rule hd hi hU).2 g hg k

theorem IsPush.integral (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) {φ : Test V} {ψ : Test U} (h : IsPush f V φ ψ)
    (u : ℂ → ℝ) : ∫ y, u y * ψ y = ∫ z, u (f z) * φ z := (h.rule hd hi hU).1 u

theorem IsPush.mass (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) {φ : Test V} {ψ : Test U} (h : IsPush f V φ ψ) :
    IGBlueprint.mass ψ = IGBlueprint.mass φ := by
  have := h.integral hd hi hU (fun _ => 1)
  simpa [IGBlueprint.mass] using this

/-- The push by the inverse map returns the original test. -/
theorem IsPush.inv (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    {φ ψ : ℂ → ℝ} (h : IsPush f V φ ψ) (hφ : ∀ z ∉ points V, φ z = 0) {g : ℂ → ℂ} {W : Window}
    (hW : ∀ y, ψ y ≠ 0 → y ∈ points W) (hWV : points W ⊆ f '' points V)
    (hg : ∀ z ∈ points V, g (f z) = z) : IsPush g W ψ φ := by
  have hder : ∀ z ∈ points V, deriv g (f z) = (deriv f z)⁻¹ := fun z hz => by
    have := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hd hi hg ⟨z, hz, rfl⟩
    rw [hg z hz] at this
    exact this.deriv
  refine ⟨fun z hz => ?_, fun y hy => ?_⟩
  · by_cases hzV : z ∈ points V
    · rw [← h.val z hzV]
      by_cases h0 : ψ (f z) = 0
      · rw [h0, zero_mul]
      · exact absurd ⟨f z, hW _ h0, hg z hzV⟩ hz
    · exact hφ z hzV
  · obtain ⟨z, hz, rfl⟩ := hWV hy
    rw [hg z hz, ← h.val z hz, hder z hz, norm_inv, inv_pow, mul_assoc,
      mul_inv_cancel₀ (deriv_ne_of_conf hd hi hz), mul_one]

theorem IsPush.comp {V' : Window} {f' : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V))
    (hd' : DifferentiableOn ℂ f' (points V')) (hi' : InjOn f' (points V'))
    (hm : MapsTo f (points V) (points V')) {φ ψ χ : ℂ → ℝ} (h : IsPush f V φ ψ)
    (h' : IsPush f' V' ψ χ) : IsPush (f' ∘ f) V φ χ := by
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · by_cases hy' : y ∈ f' '' points V'
    · obtain ⟨w, hw, rfl⟩ := hy'
      have hw' : w ∉ f '' points V := fun ⟨z, hz, e⟩ => hy ⟨z, hz, congrArg f' e⟩
      have := h'.val w hw
      rw [h.off w hw'] at this
      exact (mul_eq_zero.1 this).resolve_right (deriv_ne_of_conf hd' hi' hw)
    · exact h'.off y hy'
  · have h1 := (hd.differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt
    have h2 := (hd'.differentiableAt (V'.isOpen.mem_nhds (hm hz))).hasDerivAt
    rw [(h2.comp z h1).deriv, norm_mul, mul_pow, ← mul_assoc]
    show χ (f' (f z)) * _ * _ = _
    rw [h'.val _ (hm hz), h.val z hz]

/-- Only the part of the window that carries the test matters. -/
theorem IsPush.shrink (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    {φ ψ : ℂ → ℝ} (h : IsPush f V φ ψ) {V' : Window} (hV : points V' ⊆ points V)
    (hφ : ∀ z ∉ points V', φ z = 0) : IsPush f V' φ ψ := by
  refine ⟨fun y hy => ?_, fun z hz => h.val z (hV hz)⟩
  by_cases hy' : y ∈ f '' points V
  · obtain ⟨z, hz, rfl⟩ := hy'
    have := h.val z hz
    rw [hφ z fun hz' => hy ⟨z, hz', rfl⟩] at this
    exact (mul_eq_zero.1 this).resolve_right (deriv_ne_of_conf hd hi hz)
  · exact h.off y hy'

end Push

/-- A test with the same values on another window. -/
theorem exists_test_window {U W : Window} (φ : Test U) (h : tsupport (φ : ℂ → ℝ) ⊆ points W) :
    ∃ ψ : Test W, (ψ : ℂ → ℝ) = φ :=
  ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩, rfl⟩

theorem restrict_eval {U V : Window} (hV : V ≤ U) (h : Fld U) (φ : Test V) (ψ : Test U)
    (e : (ψ : ℂ → ℝ) = φ) : restrictField V h φ = h ψ := by
  rw [N4_7.restrictField_apply hV]
  congr 1
  exact DFunLike.coe_injective ((funext fun z => N4_7.asTest_apply hV φ z).trans e.symm)

end IGBlueprint.Lib.N21_2Fin
