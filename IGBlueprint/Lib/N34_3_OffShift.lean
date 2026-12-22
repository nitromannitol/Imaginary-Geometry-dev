import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_3_PlaneShift
import IGBlueprint.Lib.N2_3Patch
import IGBlueprint.Lib.N2_3Restrict

/-!
# Node 34.3: the translation step of `off_transport`

The field on the complement window of the disk is the second pocket's field moved by `z`.
`measurable_movePatch` makes the translation a measurable map of patches, so
`off_transport_of_recovery` reduces `off_transport` to recovering the field before the
translation.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace IGBlueprint.Lib.N34_3

open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

/-- The window `z + W`. -/
def shiftWin (z : ℂ) (W : Window) : Window :=
  ⟨(fun w : ℂ => w + -z) ⁻¹' points W, W.isOpen.preimage (continuous_id.add continuous_const)⟩

theorem bij_shiftWin (z : ℂ) (W : Window) :
    SupercriticalConformalCovariance.IsConformalBijection (fun w : ℂ => w + -z)
      ((shiftWin z W : Window) : Set ℂ) ((W : Window) : Set ℂ) := by
  refine ⟨(differentiable_id.add_const (-z)).differentiableOn, fun _ h => h,
    fun x _ y _ h => add_right_cancel h, fun w hw => ⟨w + z, ?_, by ring⟩⟩
  show (w + z) + -z ∈ points W
  rw [add_neg_cancel_right]; exact hw

/-- The pushed test of a translation is the translated test. -/
theorem push_shiftWin (z : ℂ) (W : Window) (φ : Test (shiftWin z W)) (v : ℂ) :
    SupercriticalConformalCovariance.confPushTest (bij_shiftWin z W) φ v = φ (v + z) := by
  set U : Set ℂ := ((shiftWin z W : Window) : Set ℂ) with hUdef
  have hU : IsOpen U := (shiftWin z W).isOpen
  have hd : DifferentiableOn ℂ (fun u : ℂ => u + -z) U :=
    (differentiable_id.add_const (-z)).differentiableOn
  have hi : InjOn (fun u : ℂ => u + -z) U := fun x _ y _ h => add_right_cancel h
  have hmem : ∀ u : ℂ, u + z ∈ U ↔ u ∈ (W : Set ℂ) := fun u => by
    show (u + z) + -z ∈ points W ↔ _
    rw [add_neg_cancel_right]; rfl
  change ((W : Window) : Set ℂ).indicator (fun y =>
    ‖deriv (Function.invFunOn (fun u : ℂ => u + -z) U) y‖ ^ 2 *
      φ (Function.invFunOn (fun u : ℂ => u + -z) U y)) v = _
  by_cases hv : v ∈ (W : Set ℂ)
  · have hw : v + z ∈ U := (hmem v).2 hv
    have e : (v + z) + -z = v := add_neg_cancel_right v z
    have hinv : Function.invFunOn (fun u : ℂ => u + -z) U v = v + z := by
      have := hi.leftInvOn_invFunOn hw
      rwa [e] at this
    have hderiv : deriv (Function.invFunOn (fun u : ℂ => u + -z) U) v = 1 := by
      have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv hU hd hi
        (ψ := Function.invFunOn (fun u : ℂ => u + -z) U)
        (fun u hu => hi.leftInvOn_invFunOn hu) ⟨v + z, hw, e⟩
      rw [hinv] at h
      have e1 : deriv (fun u : ℂ => u + -z) (v + z) = 1 := by simp
      rw [e1] at h
      simpa using h.deriv
    rw [indicator_of_mem hv, hderiv, hinv]
    simp
  · rw [indicator_of_notMem hv]
    symm
    exact image_eq_zero_of_notMem_tsupport fun h => hv ((hmem v).1 (φ.tsupport_subset h))

/-- Translation of a patch by `z`. -/
def movePatch (z : ℂ) (p : Patch) : Patch :=
  ⟨shiftWin z p.dom,
    SupercriticalConformalCovariance.ZBConformal.distPullback (bij_shiftWin z p.dom) p.h⟩

theorem movePatch_read (z : ℂ) (p : Patch) (φ : PlaneTest) :
    (movePatch z p).read φ = p.read (PlaneTurn.tpush (-z) φ) := by
  have hval : ∀ y, PlaneTurn.tpush (-z) φ y = φ (y + z) := fun y => by
    have h := PlaneTurn.tpush_add (-z) φ (y + z)
    rwa [add_neg_cancel_right] at h
  have hfun : ⇑(PlaneTurn.tpush (-z) φ) = ⇑φ ∘ (Homeomorph.addRight z) := funext hval
  have hts : tsupport (PlaneTurn.tpush (-z) φ) = (Homeomorph.addRight z) ⁻¹' tsupport φ := by
    rw [hfun]; exact tsupport_comp_eq_preimage _ _
  have hiff : tsupport (PlaneTurn.tpush (-z) φ) ⊆ points p.dom ↔
      tsupport φ ⊆ points (shiftWin z p.dom) := by
    rw [hts]
    constructor
    · intro h u hu
      show u + -z ∈ points p.dom
      apply h
      show (u + -z) + z ∈ tsupport φ
      rwa [neg_add_cancel_right]
    · intro h y hy
      have h2 : (y + z) + -z ∈ points p.dom := h hy
      rwa [add_neg_cancel_right] at h2
  unfold Patch.read
  show (if tsupport φ ⊆ points (shiftWin z p.dom) then _ else _) = _
  by_cases h : tsupport φ ⊆ points (shiftWin z p.dom)
  · rw [if_pos h, if_pos (hiff.2 h)]
    show p.h (SupercriticalConformalCovariance.confPushTest (bij_shiftWin z p.dom)
      (asTest (shiftWin z p.dom) φ)) = _
    congr 1
    apply DFunLike.ext
    intro v
    rw [push_shiftWin, N2_3.coe_asTest φ h, N2_3.coe_asTest _ (hiff.2 h), hval]
  · rw [if_neg h, if_neg (fun c => h (hiff.1 c))]

theorem measurable_shiftWin (z : ℂ) : Measurable (shiftWin z) := by
  refine measurable_generateFrom ?_
  rintro B ⟨U, hU, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom
    ⟨(Homeomorph.addRight (-z)) '' U, (Homeomorph.addRight (-z)).isOpenMap _ hU, ?_⟩
  ext W
  constructor
  · rintro ⟨u, hu, hn⟩
    exact ⟨u + -z, ⟨u, hu, rfl⟩, hn⟩
  · rintro ⟨v, ⟨u, hu, rfl⟩, hn⟩
    exact ⟨u, hu, hn⟩

theorem measurable_movePatch (z : ℂ) : Measurable (movePatch z) := by
  refine N2_3.measurable_patch_iff.2
    ⟨(measurable_shiftWin z).comp N2_3.measurable_patch_dom, fun φ => ?_⟩
  simp only [movePatch_read]
  exact N2_3.measurable_patch_read _

/-- Translating back the plane field on a window gives the section on the moved window. -/
theorem movePatch_section (z : ℂ) (g : Fld ⊤) (W : Window) :
    movePatch z ⟨W, restrictField W (moveField ⊤ z 0 g)⟩ =
      ⟨shiftWin z W, restrictField (shiftWin z W) g⟩ := by
  have e : SupercriticalConformalCovariance.ZBConformal.distPullback (bij_shiftWin z W)
      (restrictField W (moveField ⊤ z 0 g)) = restrictField (shiftWin z W) g := by
    refine ContinuousLinearMap.ext fun φ => ?_
    show (restrictField W (moveField ⊤ z 0 g))
        (SupercriticalConformalCovariance.confPushTest (bij_shiftWin z W) φ) =
      (restrictField (shiftWin z W) g) φ
    rw [N2_3R.restrictField_apply le_top, N2_3R.restrictField_apply le_top, moveField_zero_apply]
    congr 1
    apply DFunLike.ext
    intro y
    have h := PlaneTurn.tpush_add z
      (asTest ⊤ (SupercriticalConformalCovariance.confPushTest (bij_shiftWin z W) φ)) (y + -z)
    rw [neg_add_cancel_right] at h
    rw [h, N2_3.coe_asTest _ (show tsupport _ ⊆ points (⊤ : Window) from fun _ _ => trivial),
      push_shiftWin, neg_add_cancel_right,
      N2_3.coe_asTest φ (show tsupport φ ⊆ points (⊤ : Window) from fun _ _ => trivial)]
  exact congrArg (fun T => (⟨shiftWin z W, T⟩ : Patch)) e

theorem win_image_add (z : ℂ) (S : Set ℂ) :
    win ((fun w => w + z) '' S) = shiftWin z (win S) := by
  apply TopologicalSpace.Opens.ext
  show interior ((fun w => w + z) '' S) = (fun w : ℂ => w + -z) ⁻¹' interior S
  have h1 : (fun w : ℂ => w + z) '' interior S = interior ((fun w => w + z) '' S) :=
    (Homeomorph.addRight z).image_interior S
  rw [← h1]
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    show (v + z) + -z ∈ interior S
    rwa [add_neg_cancel_right]
  · intro hu
    exact ⟨u + -z, hu, neg_add_cancel_right u z⟩

/-- `off_transport` follows from recovering, measurably, the second ray's field on the image of
the right pocket. -/
theorem off_transport_of_recovery (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (w : ℂ) (q : Side → Ray × Curve → Pocket)
    (hrec : ∃ Ψ : Ray × Curve × HField → Patch, Measurable Ψ ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        (⟨win ((fullLens k (rayA γ x)).project ''
              points (q .right (rayA γ x, chordT k γ x)).dom),
          restrictField (win ((fullLens k (rayA γ x)).project ''
              points (q .right (rayA γ x, chordT k γ x)).dom)) (fieldS k γ H x)⟩ : Patch) =
          Ψ (rayA γ x, chordT k γ x, pocketV k γ H q .right x)) :
    ∃ Φ : Ray × Curve × HField → Patch, Measurable Φ ∧
      ∀ᵐ x ∂rightEvent k P z h w,
        (⟨win ((fun w => w + z) '' ((fullLens k (rayA γ x)).project ''
              points (q .right (rayA γ x, chordT k γ x)).dom)),
          restrictField (win ((fun w => w + z) '' ((fullLens k (rayA γ x)).project ''
              points (q .right (rayA γ x, chordT k γ x)).dom)))
            (wallSection k L h x)⟩ : Patch) =
          Φ (rayA γ x, chordT k γ x, pocketV k γ H q .right x) := by
  obtain ⟨Ψ, hΨ, hΨe⟩ := hrec
  refine ⟨fun c => movePatch z (Ψ c), (measurable_movePatch z).comp hΨ, ?_⟩
  have hae : ∀ᵐ x ∂rightEvent k P z h w,
      (γ x 0).groundField (fp k) (H x) = moveField ⊤ z 0 (wallSection k L h x) :=
    ae_restrict_of_ae (S.hae.mono fun x hx => hx.2.2)
  filter_upwards [hΨe, hae] with x hx hf
  rw [← hx]
  have ef : fieldS k γ H x = moveField ⊤ z 0 (wallSection k L h x) := hf
  rw [ef, movePatch_section, win_image_add]

end IGBlueprint.Lib.N34_3

end
