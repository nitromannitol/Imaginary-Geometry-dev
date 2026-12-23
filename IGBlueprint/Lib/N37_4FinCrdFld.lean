import IGBlueprint.Lib.N37_4FinCrdBas
import IGBlueprint.Lib.N37_4FinCrdRec
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N29_8FibCone

/-!
# Node 37.4, `LensStep`: the field in the coordinate of a lens

`LensFacts`: the projection of a lens is conformal, and its argument is a continuous argument of the derivative. `field_move`: the field of the
domain in a lens is the field of the plane in the moved lens. `push_law`: a free field in the lens with a harmonic mean becomes a free field on the
half-plane with a harmonic mean.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop

variable {l : Lens} {e : PlaneRay} {M : ℤ} {p : Seed} {θ φ : ℝ} {U W C : Window}

/-- The projection of the lens is conformal and the argument is an argument of the derivative. -/
structure LensFacts (l : Lens) : Prop where
  diff : DifferentiableOn ℂ l.project H
  bij : BijOn l.project H l.physical
  lift : DifferentiableOn ℂ l.liftMap H
  arg : ContinuousOn l.argument H
  argOf : ∀ z ∈ H, ArgOf (l.argument z) (deriv l.liftMap z)

theorem lensFacts (h : Ln e) (hb : l.based p θ e.sequence) : LensFacts l := by
  obtain ⟨hL, τ, σ, C⟩ := exists_cellmap h.fine p θ hb.1
  obtain ⟨Θ, hΘ⟩ := C.exists_diag
  have hsub : points l.dom ⊆ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
    obtain ⟨z, -, hz⟩ := hb.1.2.1
    rw [gap_sheets h.fine] at hz
    rw [hz]; exact connectedComponentIn_subset _ _
  have he : ∀ z ∈ H, l.argument z = Θ (z, z) := fun z hz => argument_eq rfl hΘ hz
  refine ⟨hL.diff.cexp, ⟨fun z hz => ⟨_, hL.maps hz, rfl⟩, fun z hz w hw h1 => ?_, ?_⟩, hL.diff, ?_, fun z hz => ?_⟩
  · exact hL.inj (H_sub hz) (H_sub hw) ((bijOn_gap h.fine.line h.below).injOn (hsub (hL.maps hz)) (hsub (hL.maps hw)) h1)
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hL.surj hw
    exact ⟨z, hz, rfl⟩
  · exact ContinuousOn.congr (hΘ.cont.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩) he
  · rw [he z hz, ← dslope_same]; exact hΘ.arg (z, z) ⟨hz, hz⟩

namespace LensFacts
variable (F : LensFacts l)
include F

theorem corr_cont (p : Seed) (φ : ℝ) : ContinuousOn (corr p l φ) H := by
  have h1 := F.lift.continuousOn
  unfold corr
  exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1))).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub (continuousOn_const.mul F.arg)

theorem corr_harm (p : Seed) (φ : ℝ) : Harmonic H (corr p l φ) := by
  have h1 : InnerProductSpace.HarmonicOnNhd l.argument H := N4_1.harmonicOnNhd_lift N1_1.isOpen_H F.lift ⟨F.arg, F.argOf⟩
  intro z hz
  have h2 : AnalyticAt ℂ l.liftMap z := F.lift.analyticAt (N1_1.isOpen_H.mem_nhds hz)
  have h3 := h2.harmonicAt_im.const_smul (c := -(p.A + p.σ))
  have h4 := h2.harmonicAt_re.const_smul (c := -p.b)
  have h5 := (h1 z hz).const_smul (c := -p.σ)
  have h6 := (((InnerProductSpace.harmonicAt_const (φ * p.σ) : InnerProductSpace.HarmonicAt (fun _ : ℂ => φ * p.σ) z).add h3).add h4).add h5
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).1 h6
  show φ * p.σ + -(p.A + p.σ) * (l.liftMap w).im + -p.b * (l.liftMap w).re + -p.σ * l.argument w = corr p l φ w
  unfold corr; ring

/-- **The field of the domain in a lens** is the field of the plane in the moved lens. -/
theorem field_move (ht : Tame l) (hWU : W ≤ U) (hlW : l.physical ⊆ points W) {h : Fld U} {g : PlaneField}
    (hfg : restrictField W h = restrictField W (shift g (M * p.r))) : l.field p φ h = (tl l (tn M)).field p φ g := by
  set c : ℂ := tn M with hcdef
  have hc : cexp c = 1 := exp_tn M
  have hcorr : ∀ z ∈ H, corr p (tl l c) φ z = corr p l φ z + M * p.r := fun z hz => by
    have h1 : (tl l c).argument z = l.argument z := rfl
    have h2 : c.re = 0 := tn_re M
    have h3 : c.im = fullTurn * M := by simp [hcdef, tn]
    have h4 : (p.A + p.σ) * fullTurn = p.r := by
      have : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
      unfold Seed.A; field_simp; ring
    unfold corr
    rw [ht.tl_lift (H_sub hz), Complex.sub_im, Complex.sub_re, h1, h2, h3, ← h4]; ring
  have hcl := F.corr_cont p φ
  have hcc : ContinuousOn (fun z => corr p l φ z + M * p.r) H := hcl.add continuousOn_const
  have e0 : (tl l c).field p φ g = pullAdd hWin l.project (fun z => corr p l φ z + M * p.r) g :=
    N14_1.pullAdd_congrOn (V := hWin) (fun z hz => ht.tl_project hc hz) (fun z hz => hcorr z hz) g
  have hmW : MapsTo l.project (points hWin) (points W) := fun z hz => hlW (F.bij.mapsTo hz)
  have hmU : MapsTo l.project (points hWin) (points U) := fun z hz => hWU (hmW hz)
  have hmT : MapsTo l.project (points hWin) (points (⊤ : Window)) := fun _ _ => by rw [N29_1.points_top]; trivial
  obtain ⟨P, hP, -, hP2⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := hWin) F.diff F.bij.injOn hmU
  obtain ⟨Q, hQ, -, -⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := hWin) F.diff F.bij.injOn hmW
  obtain ⟨R, hR, hR1, hR2⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := hWin) F.diff F.bij.injOn hmT
  rw [e0]
  refine N25_2Pin.fld_ext fun ψ => ?_
  show pullAdd hWin l.project (corr p l φ) h ψ = _
  rw [hP2 _ hcl, hR2 _ hcc]
  have e1 : h (P ψ) = g (R ψ) + M * p.r * mass ψ := by
    rw [← restrict_apply hWU h (ψ := Q ψ) fun z => by rw [hP, hQ], hfg,
      restrict_apply le_top (shift g (M * p.r)) (φ := R ψ) fun z => by rw [hR, hQ],
      N25_2Pin.shift_apply, hR1]
  have e2 : ∫ z, (corr p l φ z + M * p.r) * ψ z = (∫ z, corr p l φ z * ψ z) + M * p.r * mass ψ := by
    have : (fun z => (corr p l φ z + M * p.r) * ψ z) = fun z => corr p l φ z * ψ z + M * p.r * ψ z := by
      funext z; ring
    rw [this, integral_add (N4_6FieldCompose.integrable_mul_test hcl ψ)
      (N4_6FieldCompose.integrable_mul_test continuousOn_const ψ), integral_const_mul, mass]
  rw [e1, e2]; ring

/-- The field seen in the physical lens is enough. -/
theorem field_restrict (hC : points C = l.physical) (hCU : C ≤ U) (h : Fld U) : l.field p φ (restrictField C h) = l.field p φ h := by
  have hmC : MapsTo l.project (points hWin) (points C) := fun z hz => by rw [hC]; exact F.bij.mapsTo hz
  have hmU : MapsTo l.project (points hWin) (points U) := fun z hz => hCU (hmC hz)
  obtain ⟨P, hP, -, hP2⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := hWin) F.diff F.bij.injOn hmU
  obtain ⟨Q, hQ, -, hQ2⟩ := PlaneTurn.pullAdd_formula_with_testValues (V := hWin) F.diff F.bij.injOn hmC
  refine N25_2Pin.fld_ext fun ψ => ?_
  show pullAdd hWin l.project (corr p l φ) (restrictField C h) ψ = pullAdd hWin l.project (corr p l φ) h ψ
  rw [hP2 _ (F.corr_cont p φ), hQ2 _ (F.corr_cont p φ), restrict_apply hCU h (φ := P ψ) fun z => by rw [hP, hQ]]

/-- **The law of the field in the coordinate of the lens.** -/
theorem push_law (hC : points C = l.physical) (hZ : LQGMetric.ZBAdmissible C) {Mn : Fld C} (hM : HarmonicDist Mn (points C)) :
    Measurable (l.field p φ : Fld C → HField) ∧ ∃ m : ℂ → ℝ, Harmonic H m ∧ (gffLaw C (hvalue Mn)).map (l.field p φ) = gffLaw hWin m := by
  have hF : SupercriticalConformalCovariance.IsConformalBijection l.project hWin C := ⟨F.diff, by
    show BijOn l.project H (points C); rw [hC]; exact F.bij⟩
  obtain ⟨u, hu, hr⟩ := hM
  have hv : EqOn (hvalue Mn) u (points C) := fun z hz => N26_2.hvalue_eq C.isOpen subset_rfl hu hr hz
  have huc : ContinuousOn u (points C) := fun z hz => (hu z hz).1.continuousAt.continuousWithinAt
  have hcc := F.corr_cont p φ
  refine ⟨N9_5Fin.meas_pull hF hcc, fun z => u (l.project z) + corr p l φ z, fun z hz => ?_, ?_⟩
  · have h1 : l.project z ∈ points C := hF.2.mapsTo hz
    exact (N4_1.harmonicAt_comp (hu _ h1) (F.diff.analyticAt (N1_1.isOpen_H.mem_nhds hz))).add (F.corr_harm p φ z hz)
  · rw [N34_5FinDsk.gff_congr hZ (huc.congr hv) hv]
    exact N9_5Fin.pull_law hZ N4_1.hWin_adm' hF huc hcc

end LensFacts
end IGBlueprint.Lib.N37_4Fin
