import IGBlueprint.Lib.N37_4FinGrpCpl
import IGBlueprint.Lib.N37_4FinCrdLen
import IGBlueprint.Lib.N36_2FinWidSht
import IGBlueprint.Lib.N29_8PropMain
import IGBlueprint.Lib.N27_3FinRead
import IGBlueprint.Lib.N34_5FinDsk

/-!
# Node 37.4, SealStep: the field of a face with holes, off a compact set of the lens

A lens whose region has holes of the domain has no field on the whole half-plane. `pull l p φ O h` is the field `h` of the domain in the
coordinate of the lens on a window `O` which is mapped into the domain. `pull_twin`: it is the restriction of the field of the plane twin.
`exists_dir`: a smooth function with compact support in the half-plane is moved to the plane by the lens, after a change on a compact set.
`pull_add_dir`: the pulled field changes by the given function.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply)
open IGBlueprint.Lib.N29_7Fin (corr LiftOK)
open IGBlueprint.Lib.N29_8Prop (Twin restrict_apply)
open IGBlueprint.Lib.N36_2Fin (dl project_dl liftMap_dl H_sub)

/-! ### A conformal map on a window -/

section Gen

variable {U W O : Window} {f : ℂ → ℂ} {b : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points O)) (hi : InjOn f (points O))
  (hb : ContinuousOn b (points O))
include hd hi hb

/-- The pulled field sees the field in any window which contains the image. -/
theorem pull_restrict (hWU : W ≤ U) (hm : MapsTo f (points O) (points W)) (h : Fld U) :
    pullAdd O f b h = pullAdd O f b (restrictField W h) := by
  obtain ⟨P, hP, -, hP2⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := O) hd hi (fun z hz => hWU (hm hz) : MapsTo f (points O) (points U))
  obtain ⟨Q, hQ, -, hQ2⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := O) hd hi hm
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [hP2 _ hb, hQ2 _ hb, restrict_apply hWU h (φ := P φ) fun z => by rw [hP, hQ]]

theorem pull_measurable (hm : MapsTo f (points O) (points U)) : Measurable (pullAdd O f b : Fld U → Fld O) := by
  obtain ⟨P, -, -, hP⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := O) hd hi hm
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [hP _ hb]
  exact (N25_2.measurable_eval (P φ)).add_const _

/-- **A smooth change of the field in the coordinate of the map.** -/
theorem pull_add_dir (hm : MapsTo f (points O) (points U)) {ψ s : zsSub ((⊤ : Opens ℂ) : Set ℂ)} (hs : ∀ z ∈ points O, ψ.1 (f z) = s.1 z)
    (h : Fld U) : pullAdd O f b (h + dirFld U ψ 1) = pullAdd O f b h + dirFld O s 1 := by
  obtain ⟨P, hP, -, hP2⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := O) hd hi hm
  refine N25_2Pin.fld_ext fun φ => ?_
  have h1 : (P φ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest (N4_1Field.conf_image O hd hi) φ := by
    funext y; rw [hP]; rfl
  show _ = pullAdd O f b h φ + dirFld O s 1 φ
  rw [hP2 _ hb, hP2 _ hb]
  show h (P φ) + dirFld U ψ 1 (P φ) + _ = _
  rw [dirFld_apply, dirFld_apply, one_mul, one_mul]
  have h2 : ∫ z, P φ z * ψ.1 z = ∫ z, φ z * s.1 z := by
    have h3 := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (N4_1Field.conf_image O hd hi) φ ψ.1
    rw [← h1] at h3
    calc ∫ z, P φ z * ψ.1 z = ∫ y, ψ.1 y * P φ y := integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
      _ = ∫ x, ψ.1 (f x) * φ x := h3
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => by
        show ψ.1 (f z) * φ z = φ z * s.1 z
        by_cases hz : z ∈ points O
        · rw [hs z hz, mul_comm]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, zero_mul])
  rw [h2]; ring

end Gen

/-- **A smooth function is moved by a conformal map, after a change near a compact set.** -/
theorem exists_dir {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) {F K : Set ℂ} (hF : IsCompact F) (hFK : F ⊆ interior K)
    {s : zsSub ((⊤ : Opens ℂ) : Set ℂ)} (hs : tsupport s.1 ⊆ H) :
    ∃ ψ : zsSub ((⊤ : Opens ℂ) : Set ℂ), tsupport ψ.1 ⊆ f '' (H \ F) ∧ ∀ z ∈ H \ K, ψ.1 (f z) = s.1 z := by
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨K', hK', hF', hKK⟩ := exists_compact_between hF isOpen_interior hFK
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior hK'.isClosed hKK
  let E : Opens ℂ := ⟨H \ F, hHo.sdiff hF.isClosed⟩
  have hEH : (E : Set ℂ) ⊆ H := sdiff_subset
  have hdE : DifferentiableOn ℂ f E := hd.mono hEH
  have hiE : InjOn f E := hi.mono hEH
  let g : ℂ → ℝ := fun z => (1 - χ z) * s.1 z * ‖deriv f z‖ ^ 2
  have hts : tsupport g ⊆ tsupport s.1 := closure_mono fun z hz h0 => hz (by show _ * s.1 z * _ = 0; rw [h0, mul_zero, zero_mul])
  have htF : tsupport g ⊆ (interior K')ᶜ := by
    refine closure_minimal (fun z hz h0 => hz ?_) isOpen_interior.isClosed_compl
    show (1 - χ z) * _ * _ = 0
    rw [(hχ1 z).1 (interior_subset h0), sub_self, zero_mul, zero_mul]
  have htE : tsupport g ⊆ E := fun z hz => ⟨hs (hts hz), fun h => htF hz (hF' h)⟩
  have hgs : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport g
    · have hzH : z ∈ H := hs (hts hz)
      have h1 : ContDiffAt ℂ ∞ (deriv f) z := ((hd.analyticOnNhd hHo).deriv z hzH).contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun z => ‖deriv f z‖ ^ 2) z := (h1.restrict_scalars ℝ).norm_sq ℝ
      exact ((contDiffAt_const.sub hχ.contDiffAt).mul s.2.1.contDiffAt).mul h2
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz)
  let G : LQGMetric.TestOn E := ⟨g, hgs, s.2.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) hts, htE⟩
  let ψ := SupercriticalConformalCovariance.confPushTest (N4_1Field.conf_image E hdE hiE) G
  refine ⟨⟨ψ, ψ.contDiff, ψ.hasCompactSupport, fun _ _ => trivial⟩, ψ.tsupport_subset, fun z hz => ?_⟩
  have hzE : z ∈ (E : Set ℂ) := ⟨hz.1, fun h => hz.2 (interior_subset (hFK h))⟩
  have hinv : ∀ z ∈ (E : Set ℂ), Function.invFunOn f (E : Set ℂ) (f z) = z := fun z hz => hiE.leftInvOn_invFunOn hz
  have hderiv : deriv (Function.invFunOn f (E : Set ℂ)) (f z) = (deriv f z)⁻¹ := by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv E.isOpen hdE hiE hinv ⟨z, hzE, rfl⟩
    rw [hinv z hzE] at h
    exact h.deriv
  have hd0 : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn E.isOpen hdE hiE hzE)
  show (f '' (E : Set ℂ)).indicator (fun y => ‖deriv (Function.invFunOn f (E : Set ℂ)) y‖ ^ 2 * g (Function.invFunOn f (E : Set ℂ) y)) (f z) = _
  rw [indicator_of_mem (mem_image_of_mem _ hzE), hinv z hzE, hderiv, norm_inv]
  have h0 : χ z = 0 := by
    by_contra h
    exact hz.2 (interior_subset (hχs ▸ (h : z ∈ Function.support χ)))
  show _ * ((1 - χ z) * s.1 z * ‖deriv f z‖ ^ 2) = _
  rw [h0]
  field_simp
  ring

/-! ### The field of a lens -/

section Lens

variable {U V O : Window} {p : Seed} {θ φ : ℝ} {h : Fld U} {x y : Ray} {e : PlaneRay} {B : Ray} {g : PlaneField} {M : ℤ} {l : Lens}

/-- The field of the domain in the coordinate of the lens, on the window `O`. -/
def pull (l : Lens) (p : Seed) (φ : ℝ) (O : Window) (h : Fld U) : Fld O := pullAdd O l.project (corr p l φ) h

theorem corr_on (hv : l.valid) (p : Seed) (φ : ℝ) : ContinuousOn (corr p l φ) H := by
  have h1 := (N34_5FinDsk.lift_conf hv).1.continuousOn
  exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub (continuousOn_const.mul (N34_5FinDsk.arg_lens hv).1)

theorem proj_diff (hv : l.valid) : DifferentiableOn ℂ l.project H := (N34_5FinDsk.lift_conf hv).1.cexp

theorem proj_inj (hL : LiftOK l) (hj : InjOn Complex.exp (points l.dom)) : InjOn l.project H := fun _ hz _ hw h =>
  hL.inj (H_sub hz) (H_sub hw) (hj (hL.maps hz) (hL.maps hw) h)

/-- The additive term on another sheet. -/
theorem corr_dl (hL : LiftOK l) {z : ℂ} (hz : z ∈ H) (p : Seed) (φ : ℝ) (M : ℤ) : corr p l φ z = corr p (dl l (-M)) φ z - M * p.r := by
  have h1 : (dl l (-M)).argument z = l.argument z := rfl
  have h4 : (p.A + p.σ) * fullTurn = p.r := by
    have : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
    unfold Seed.A; field_simp; ring
  have h2 : ((dl l (-M)).liftMap z).re = (l.liftMap z).re := by rw [liftMap_dl hL (H_sub hz)]; simp [deck]
  have h3 : ((dl l (-M)).liftMap z).im = (l.liftMap z).im - fullTurn * M := by rw [liftMap_dl hL (H_sub hz)]; simp [deck]; ring
  unfold corr
  rw [h1, h2, h3, ← h4]; ring

/-- **The field of the domain in the coordinate of the lens is a part of the field of the plane twin.** -/
theorem pull_twin (tw : Twin p θ φ h x y V e B g M) (hv : l.valid) (hL : LiftOK l) (hj : InjOn Complex.exp (points l.dom))
    (hO : points O ⊆ H) (hm : MapsTo l.project (points O) (points V)) :
    pull l p φ O h = restrictField O ((dl l (-M)).field p φ g) := by
  have hv' := N36_2Fin.valid_dl hv hL (-M)
  have hd := proj_diff hv
  have hi := proj_inj hL hj
  have hOH : O ≤ hWin := hO
  obtain ⟨W, hWU, hVW, hfg⟩ := tw.fld
  have hc := (corr_on hv p φ).mono hO
  have hc' := (corr_on hv' p φ).mono hO
  have e1 : restrictField O ((dl l (-M)).field p φ g) = pullAdd O l.project (corr p (dl l (-M)) φ) g := by
    show restrictField O (pullAdd hWin (dl l (-M)).project (corr p (dl l (-M)) φ) g) = _
    rw [project_dl, ← N27_3Fin.pullAdd_self hOH]
    have q4 := N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := O) (f := l.project) (g := fun v => v)
      (a := corr p (dl l (-M)) φ) (b := fun _ => 0) hd hi (fun v _ => trivial) (corr_on hv' p φ) differentiableOn_id (injOn_id _)
      (fun v hv => hO hv) continuousOn_const g
    exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) g)
  rw [e1]
  unfold pull
  rw [pull_restrict (hd.mono hO) (hi.mono hO) hc hWU (fun z hz => hVW (hm hz)) h, hfg,
    ← pull_restrict (U := ⊤) (hd.mono hO) (hi.mono hO) hc le_top (fun z hz => hVW (hm hz)) (shift g (M * p.r)),
    PlaneTurn.pullAdd_shift (U := ⊤) (hd.mono hO) (hi.mono hO) (fun _ _ => trivial) hc' (M * p.r) (M * p.r) (fun z hz => corr_dl hL (hO hz) p φ M) g,
    sub_self, N25_2Pin.shift_zero]

end Lens

end IGBlueprint.Lib.N37_4Fin
