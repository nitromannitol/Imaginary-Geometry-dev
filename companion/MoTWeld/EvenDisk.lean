import MoTWeld.AddContinuous
import MoT.Anc_3_1
import MoT.S03A3
import MoT.S03S2C

/-!
# The mixed boundary field of a half-disk, read by circles of its even extension

The mixed field is free on the diameter and zero on the half-circle; it is the even part of the zero boundary field of the whole disk.

* `unif_even`: the uniform test estimate passes to the even field.
* `chart_even`: the even field of the disk `B(x,r)` is the reflected field of the unit disk in the chart `z ↦ (z-x)/r`.
* `evenDisk`: circle averages and length of the even field along all radii, from Statement 76.1 on the unit disk, the rule for the added constant
  `Q log r`, and the existence of the circle averages at the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1Fin MoT.Anc MoT.S03A2
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.EvenDisk

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {x r : ℝ}

/-! ## The uniform estimate -/

theorem mem_ballW {z : ℂ} : z ∈ points (ballW x r) ↔ ‖z - x‖ < r := mem_ball_iff_norm

theorem norm_star_sub (z w : ℂ) : ‖star z - w‖ = ‖z - star w‖ := by
  rw [← norm_star (star z - w), star_sub, star_star]

theorem bump_star {z : ℂ} {s A : ℝ} {g : ℂ → ℝ} (H : S03A3.IsBump z s A g) :
    S03A3.IsBump (star z) s A fun w => g (star w) := by
  refine ⟨fun w hw => H.supp _ (by rwa [norm_star_sub]), fun w => H.bdd _, fun w w' => (H.lip _ _).trans (le_of_eq ?_)⟩
  rw [← star_sub, norm_star]

/-- The even field on a smaller window `ball x s` satisfies the uniform estimate there. -/
theorem unif_even {s : ℝ} (hs : s ≤ r) {Z : Fld (ballW x r)} (H : S03A3.UnifTest (ballW x r) Z) :
    S03A3.UnifTest (ballW x s) (restrictField (ballW x s) (S03F1.evenFld (ballW x r) Z)) := by
  have hle : ballW x s ≤ ballW x r := Metric.ball_subset_ball hs
  obtain ⟨C, hC, h1⟩ := H
  refine ⟨2 * C, by positivity, fun ψ z ρ A hρ hz hb => ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hb.bdd 0)
  have e1 : (asTest (ballW x r) ψ : ℂ → ℝ) = ψ := funext (S03F1.asTest_apply hle ψ)
  have hz1 : Metric.ball z (2 * ρ) ⊆ points (ballW x r) := hz.trans hle
  have hz2 : Metric.ball (star z) (2 * ρ) ⊆ points (ballW x r) := fun w hw => by
    have h2 : star w ∈ points (ballW x r) := hz1 (by rw [mem_ball_iff_norm] at hw ⊢; rwa [norm_star_sub])
    simpa using S03S2.ball_star h2
  have e2 : ((asTest (ballW x r) fun w => (asTest (ballW x r) ψ : ℂ → ℝ) (star w) : Test (ballW x r)) : ℂ → ℝ) =
      fun w => ψ (star w) := by
    funext w
    rw [S03F1.exists_flip S03S2.ball_star le_rfl, e1]
  have k1 := h1 (asTest (ballW x r) ψ) z ρ A hρ hz1 (by rw [e1]; exact hb)
  have k2 := h1 (asTest (ballW x r) fun w => (asTest (ballW x r) ψ : ℂ → ℝ) (star w)) (star z) ρ A hρ hz2
    (by rw [e2]; exact bump_star hb)
  have k0 : 0 ≤ C * A * ρ ^ (3 / 2 : ℝ) := by positivity
  have k3 : (√2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  have e3 : asTest (ballW x r) (asTest (ballW x r) ψ : ℂ → ℝ) = asTest (ballW x r) ψ := by rw [e1]
  rw [Lib.N2_3R.restrictField_apply hle, S03F1.evenFld_eval S03S2.ball_star le_rfl, S03F1.evenTest, map_smul, map_add, e3,
    smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√2)⁻¹)]
  calc (√2)⁻¹ * |_ + _| ≤ 1 * (C * A * ρ ^ (3 / 2 : ℝ) + C * A * ρ ^ (3 / 2 : ℝ)) :=
        mul_le_mul k3 ((abs_add_le _ _).trans (add_le_add k1 k2)) (abs_nonneg _) zero_le_one
    _ = 2 * C * A * ρ ^ (3 / 2 : ℝ) := by ring

/-! ## The chart -/

/-- The chart of the disk `B(x,r)` onto the unit disk, and its inverse. -/
def toD (x r : ℝ) (z : ℂ) : ℂ := (z - x) / r
def ofD (x r : ℝ) (z : ℂ) : ℂ := r * z + x

theorem ofD_toD (hr : 0 < r) (z : ℂ) : ofD x r (toD x r z) = z := by
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold ofD toD; field_simp; ring

theorem toD_ofD (hr : 0 < r) (z : ℂ) : toD x r (ofD x r z) = z := by
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold ofD toD; field_simp; ring

theorem hasDeriv_toD (z : ℂ) : HasDerivAt (toD x r) (1 / r) z := ((hasDerivAt_id z).sub_const _).div_const _

theorem hasDeriv_ofD (z : ℂ) : HasDerivAt (ofD x r) r z := by
  have h := ((hasDerivAt_id z).const_mul (r : ℂ)).add_const (x : ℂ)
  rwa [mul_one] at h

theorem norm_deriv_toD (hr : 0 < r) (z : ℂ) : ‖deriv (toD x r) z‖ = r⁻¹ := by
  rw [(hasDeriv_toD z).deriv, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem norm_deriv_ofD (hr : 0 < r) (z : ℂ) : ‖deriv (ofD x r) z‖ = r := by
  rw [(hasDeriv_ofD z).deriv, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem toD_mem (hr : 0 < r) {z : ℂ} : toD x r z ∈ points dWin ↔ z ∈ points (ballW x r) := by
  rw [S03F1.mem_disk, mem_ballW, toD, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]

theorem ofD_mem (hr : 0 < r) {z : ℂ} : ofD x r z ∈ points (ballW x r) ↔ z ∈ points dWin := by
  rw [← toD_mem hr, toD_ofD hr]

theorem ofD_star (z : ℂ) : ofD x r (star z) = star (ofD x r z) := by
  simp [ofD]

theorem diff_toD (S : Set ℂ) : DifferentiableOn ℂ (toD x r) S := fun z _ => (hasDeriv_toD z).differentiableAt.differentiableWithinAt
theorem diff_ofD (S : Set ℂ) : DifferentiableOn ℂ (ofD x r) S := fun z _ => (hasDeriv_ofD z).differentiableAt.differentiableWithinAt
theorem inj_toD (hr : 0 < r) (S : Set ℂ) : InjOn (toD x r) S := (Function.LeftInverse.injective (ofD_toD hr)).injOn
theorem inj_ofD (hr : 0 < r) (S : Set ℂ) : InjOn (ofD x r) S := (Function.LeftInverse.injective (toD_ofD hr)).injOn

/-- The field moved to the unit disk. -/
def moved (x r : ℝ) (Z : Fld (ballW x r)) : Fld dWin := pullAdd dWin (ofD x r) (fun _ => 0) Z

theorem moved_law (hr : 0 < r) {Z : Ω → Fld (ballW x r)} (hZ : GFF P Z fun _ => 0) :
    AEMeasurable (fun ω => moved x r (Z ω)) P ∧ P.map (fun ω => moved x r (Z ω)) = gffLaw dWin 0 := by
  have hz := (S03S2.gff_iff_zb.1 hZ).2
  have hU : LQGMetric.ZBAdmissible (ballW x r) := LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball
  have hD : LQGMetric.ZBAdmissible dWin := LQGMetric.zbAdmissible_of_isBounded
    (Metric.isBounded_ball.subset fun z hz => mem_ball_zero_iff.2 (S03F1.mem_disk.1 hz))
  have h1 := Lib.N35_3.hasLawOn_pullAdd (U := ballW x r) (V := dWin) hU hD (f := ofD x r) (fInv := toD x r) (m := 0) (g := fun _ => 0)
    ⟨diff_ofD _, fun z hz => (ofD_mem hr).2 hz, inj_ofD hr _, fun z hz => ⟨toD x r z, (toD_mem hr).2 hz, ofD_toD hr z⟩⟩
    (fun z _ => by rw [(hasDeriv_ofD z).deriv]; exact_mod_cast hr.ne')
    (fun z hz => (toD_mem hr).2 hz) (fun z _ => toD_ofD hr z) (fun z _ => ofD_toD hr z)
    (fun z _ => (hasDeriv_ofD z).differentiableAt) (fun z _ => (hasDeriv_toD z).differentiableAt) continuousOn_const continuousOn_const
  have e : P.map Z = gffLaw (ballW x r) 0 := Lib.N25_2.map_eq_gffLaw_zero hU hz
  rw [← e] at h1
  refine ⟨h1.1.comp_measurable hz.measurable, ?_⟩
  have h2 := h1.2
  rw [AEMeasurable.map_map_of_aemeasurable h1.1 hz.measurable.aemeasurable] at h2
  refine h2.trans (congrArg _ (funext fun z => ?_))
  simp

/-- **The even field of the disk is the reflected field of 76.1 in the chart**, up to the additive constant. -/
theorem chart_even (hr : 0 < r) (Z : Fld (ballW x r)) (c : ℝ) :
    pullAdd (ballW x r) (toD x r) (fun _ => c) (reflectedDisk (moved x r Z)) =
      S03F1.evenFld (ballW x r) Z + regular (ballW x r) fun _ => c := by
  obtain ⟨Q, hQs, hQe, -, hQj⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := ballW x r) (V := dWin) (f := ofD x r) (b := fun _ => 0)
    (diff_ofD _) (inj_ofD hr _) (fun z hz => (ofD_mem hr).2 hz) continuousOn_const
  obtain ⟨T, hTs, hTe, -, hTj⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := ballW x r) (f := toD x r) (b := fun _ => c)
    (diff_toD _) (inj_toD hr _) (fun z hz => (toD_mem hr).2 hz) continuousOn_const
  have hr2 : r ^ 2 ≠ 0 := by positivity
  -- the two transports in formulas
  have vT : ∀ (φ : Test (ballW x r)) (w : ℂ), T φ w = r ^ 2 * φ (ofD x r w) := fun φ w => by
    by_cases hw : w ∈ points dWin
    · have h1 := hTj φ _ ((ofD_mem hr).2 hw)
      rw [toD_ofD hr, norm_deriv_toD hr] at h1
      rw [← h1]; field_simp
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw ((T φ).tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h => hw ((ofD_mem hr).1 (φ.tsupport_subset h)), mul_zero]
  have vQ : ∀ (ψ : Test dWin) (z : ℂ), Q ψ z * r ^ 2 = ψ (toD x r z) := fun ψ z => by
    by_cases hz : z ∈ points (ballW x r)
    · have h1 := hQj ψ _ ((toD_mem hr).2 hz)
      rwa [ofD_toD hr, norm_deriv_ofD hr] at h1
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz ((Q ψ).tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h => hz ((toD_mem hr).1 (ψ.tsupport_subset h)), zero_mul]
  have hm : ∀ ψ : Test dWin, moved x r Z ψ = Z (Q ψ) := fun ψ => by
    unfold moved; rw [hQe]; simp
  refine ContinuousLinearMap.ext fun φ => ?_
  have e1 : Q (T φ) = asTest (ballW x r) φ := by
    ext z
    rw [S03F1.asTest_apply le_rfl φ]
    refine mul_right_cancel₀ hr2 ?_
    rw [vQ, vT, ofD_toD hr]; ring
  have e2 : Q (Lib.N76_1Reflection.conjTest Lib.N76_1Reflection.disk_conj (T φ)) = asTest (ballW x r) fun z => φ (star z) := by
    ext z
    rw [S03F1.exists_flip S03S2.ball_star le_rfl]
    refine mul_right_cancel₀ hr2 ?_
    rw [vQ, show Lib.N76_1Reflection.conjTest Lib.N76_1Reflection.disk_conj (T φ) (toD x r z) = T φ (star (toD x r z)) from rfl, vT, ofD_star, ofD_toD hr]
    ring
  have hc : LocallyIntegrableOn (fun _ : ℂ => c) (points (ballW x r)) := (locallyIntegrable_const c).locallyIntegrableOn _
  refine (hTe _ φ).trans ?_
  rw [reflectedDisk_apply, hm, hm, e1, e2]
  show _ = S03F1.evenFld (ballW x r) Z φ + regular (ballW x r) (fun _ => c) φ
  rw [S03F1.evenFld_eval S03S2.ball_star le_rfl, S03F1.evenTest, map_smul, map_add, Lib.N25_2.regular_apply hc, smul_eq_mul]
  ring

/-! ## The limits -/

/-- A limit of lengths along all radii is the chosen dyadic limit. -/
theorem lengthLimit_eq {U : Window} {h : Fld U} {γ : ℝ} {I : Set ℝ} (hI : IsOpen I) (hp : CirclePatch h (Complex.ofReal '' I))
    {ν : Measure ℝ} (H : LengthLimit γ I h ν) : lengthLimit γ I h = ν := by
  refine dyadicMeasure_eq hI ⟨H.1, H.2.1, fun B hB hBc => ?_, fun f h1 h2 h3 => (H.2.2 f h1 h2 h3).comp tendsto_dyadic⟩
  have hc := hBc.image Complex.continuous_ofReal
  have hev := AllRadii.patch_ev hp (image_mono hB) hc
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), localLength γ I h ε B < ⊤ := by
    filter_upwards [hev.1, hev.2] with ε h1 h2
    rw [AllRadii.localLength_eq]
    exact AllRadii.apx_fin hBc (fun t ht => ⟨hB ht, h2 _ (mem_image_of_mem _ ht)⟩)
      (h1.comp Complex.continuous_ofReal.continuousOn (mapsTo_image _ _))
  exact tendsto_dyadic.eventually key

/-- The window of clause 3 of 76.1 is the disk. -/
theorem window_eq (hr : 0 < r) : win (points (ballW x r) ∩ toD x r ⁻¹' points dWin) = ballW x r := by
  have e : points (ballW x r) ∩ toD x r ⁻¹' points dWin = points (ballW x r) :=
    inter_eq_left.2 fun z hz => (toD_mem hr).2 hz
  rw [e]
  exact TopologicalSpace.Opens.ext (ballW x r).isOpen.interior_eq

/-- 76.1 on the disk `B(x,r)`: circles and length of the even field, along all radii. -/
theorem even_limits {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hr : 0 < r) {Z : Ω → Fld (ballW x r)} (hZ : GFF P Z fun _ => 0) :
    ∀ᵐ ω ∂P, CirclePatch (S03F1.evenFld (ballW x r) (Z ω)) (Complex.ofReal '' Ioo (x - r) (x + r)) ∧
      ∃ ν, LengthLimit γ (Ioo (x - r) (x + r)) (S03F1.evenFld (ballW x r) (Z ω)) ν := by
  obtain ⟨m1, m2⟩ := moved_law hr hZ
  have h0 := (IGBlueprint.n76_1 γ hγ).2.2
  rw [← m2] at h0
  have hball : ∀ t ∈ Ioo (x - r) (x + r), (t : ℂ) ∈ points (ballW x r) := fun t ht => by
    rw [mem_ballW, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  filter_upwards [ae_of_ae_map m1 h0] with ω hω
  have h1 := hω.2.2.2 (Ioo (x - r) (x + r)) (fun t => (t - x) / r) (toD x r) (ballW x r) isOpen_Ioo
    (fun t ht => ⟨hball t ht, by simp [toD]⟩) (diff_toD _) (inj_toD hr _) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨by rw [lt_div_iff₀ hr]; linarith [ht.1], by rw [div_lt_iff₀ hr]; linarith [ht.2]⟩)
  rw [window_eq hr] at h1
  simp only [norm_deriv_toD hr] at h1
  rw [chart_even hr] at h1
  obtain ⟨h2, h3, -⟩ := h1
  have h4 := AllRadii.lengthAdd (u := fun _ => -(quantumQ γ * Real.log r⁻¹)) γ isOpen_Ioo (image_subset_iff.2 hball) continuousOn_const h2 h3
  have e : S03F1.evenFld (ballW x r) (Z ω) + regular (ballW x r) (fun _ => quantumQ γ * Real.log r⁻¹) +
      regular (ballW x r) (fun _ => -(quantumQ γ * Real.log r⁻¹)) = S03F1.evenFld (ballW x r) (Z ω) := by
    refine ContinuousLinearMap.ext fun φ => ?_
    have hc : ∀ c : ℝ, LocallyIntegrableOn (fun _ : ℂ => c) (points (ballW x r)) := fun c => (locallyIntegrable_const c).locallyIntegrableOn _
    show S03F1.evenFld (ballW x r) (Z ω) φ + regular (ballW x r) _ φ + regular (ballW x r) _ φ = _
    rw [Lib.N25_2.regular_apply (hc _), Lib.N25_2.regular_apply (hc _), integral_const_mul, integral_const_mul, neg_mul]
    exact add_neg_cancel_right _ _
  rw [e] at h4
  exact ⟨h4.1, _, h4.2⟩

/-- **The mixed field of a half-disk, read by circles of its even extension**: the uniform test estimate, the circle averages at the diameter, and
the length along all radii. -/
theorem evenDisk :
    ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ (x r : ℝ), 0 < r →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW x r)), GFF P Z (fun _ => 0) →
      ∀ᵐ ω ∂P, let E := S03F1.evenFld (ballW x r) (Z ω)
        S03A3.UnifTest (ballW x (r / 2)) (restrictField (ballW x (r / 2)) E) ∧
        CirclePatch E (Complex.ofReal '' Ioo (x - r) (x + r)) ∧
        LengthLimit γ (Ioo (x - r) (x + r)) E (edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) (Z ω))) := by
  intro γ hγ x r hr Ω _ P Z hZ
  filter_upwards [S03A3.uniform_test (U := ballW x r) Metric.isBounded_ball (S03S2.gff_iff_zb.1 hZ).2, even_limits hγ hr hZ,
    (anc_3_1 hγ).2.2.2.2.2.1 x r hr Ω _ P Z hZ] with ω h1 h2 h3
  obtain ⟨hp, ν, hν⟩ := h2
  refine ⟨unif_even (by linarith) h1, hp, ?_⟩
  rw [h3, lengthLimit_eq isOpen_Ioo hp hν]
  exact hν

end MoT.Weld.EvenDisk
