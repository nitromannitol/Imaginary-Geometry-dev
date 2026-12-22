import IGBlueprint.Lib.N27_1Q4Ker

/-!
# Node 27.1, piece Q4: fields seen from a seed, and a conditional law given more

`move_cut`, `move_inv`, `move_shift`: the plane field seen from `z`, on a window. `given_local`: a conditional
law given `Q (h x)` is the conditional law given `h x`, if the conditional probabilities given `h` are
functions of `Q (h x)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_1Q4

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin
open N21_2Fin (GivenL)

/-! ### Moved fields -/

section Move

variable {O O₀ : Window} {z : ℂ} {c : ℝ}

theorem move_cut (h1 : ∀ w ∈ points O, w + z ∈ points O₀) (h : PlaneField) :
    restrictField O (moveField ⊤ z c h) = moveField O z c (restrictField O₀ h) := by
  refine N25_2.fld_ext fun φ => ?_
  have ht : ∀ w ∈ points (⊤ : Window), w + z ∈ points (⊤ : Window) := fun _ _ => trivial
  rw [N2_3R.restrictField_apply le_top, moveField_apply ht, moveField_apply h1,
    N2_3R.restrictField_apply le_top]
  have e1 : bk z ht (asTest ⊤ φ) = asTest ⊤ (bk z h1 φ) := DFunLike.ext _ _ fun w => by
    rw [bk_apply, N4_7.asTest_apply le_top, N4_7.asTest_apply le_top, bk_apply]
  have e2 : mass (asTest ⊤ φ : Test ⊤) = mass φ := by
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun w => N4_7.asTest_apply le_top φ w)
  rw [e1, e2]

theorem move_inv (h1 : ∀ w ∈ points O, w + z ∈ points O₀) (h2 : ∀ w ∈ points O₀, w + -z ∈ points O)
    (g : Fld O₀) : moveField O₀ (-z) (-c) (moveField O z c g) = g := by
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply h2, moveField_apply h1, mass_bk]
  have e1 : bk z h1 (bk (-z) h2 φ) = φ := DFunLike.ext _ _ fun w => by
    rw [bk_apply, bk_apply]; congr 1; ring
  rw [e1]; ring

theorem move_shift (h1 : ∀ w ∈ points O, w + z ∈ points O₀) (g : Fld O₀) (a : ℝ) :
    moveField O z c (shift g a) = shift (moveField O z c g) a := by
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply h1, N25_2Pin.shift_apply, N25_2Pin.shift_apply, moveField_apply h1, mass_bk]
  ring

end Move

/-! ### Conditional laws given more -/

theorem given_local {Ω X Y E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → X} (hh : Measurable h) {Q : X → Y} (hQ : Measurable Q) {C : Ω → E} (hC : Measurable C)
    {κ : Kernel Y E} [IsMarkovKernel κ] (hG : GivenL P (fun x => Q (h x)) C κ)
    (hloc : ∀ D, MeasurableSet D →
      AEStronglyMeasurable[observed fun x => Q (h x)] (cp (observed h) P (C ⁻¹' D)) P) :
    GivenL P h C (κ.comap Q hQ) := by
  have hq : Measurable fun x => Q (h x) := hQ.comp hh
  have le1 : observed (fun x => Q (h x)) ≤ observed h := (hQ.comp (comap_measurable h)).comap_le
  have hκ := ae_of_ae_map hq.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd hq.aemeasurable hC.aemeasurable hG.map_eq)
  refine N21_2Fin.givenL_of_given (K₀ := κ.comap Q hQ) ⟨hh.aemeasurable, hC.aemeasurable,
    (κ.comap Q hQ).measurable.aemeasurable, ae_of_all _ fun x => inferInstance, fun A B hA hB => ?_⟩
    (ae_of_all _ fun _ => rfl)
  have h1 : cp (observed h) P (C ⁻¹' B) =ᵐ[P] fun x => (κ (Q (h x))).real B := by
    have h2 := (condExp_condExp_of_le le1 hh.comap_le).symm.trans
      (condExp_of_aestronglyMeasurable' (le1.trans hh.comap_le) (hloc B hB) integrable_condExp)
    have h3 := condDistrib_ae_eq_condExp (μ := P) hq hC hB
    filter_upwards [h2, h3, hκ] with x x2 x3 x4
    exact x2.symm.trans (x3.symm.trans (by rw [x4]))
  have h2 := setIntegral_condExp (m := observed h) (μ := P) hh.comap_le
    (ind_int (P := P) (hC hB)) ⟨A, hA, rfl⟩
  rw [setIntegral_indicator (hC hB)] at h2
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, smul_eq_mul,
    mul_one] at h2
  have h3 : ∫ x in h ⁻¹' A, cp (observed h) P (C ⁻¹' B) x ∂P = ∫ x in h ⁻¹' A, (κ (Q (h x))).real B ∂P :=
    integral_congr_ae (ae_restrict_of_ae h1)
  have h4 : P.real (h ⁻¹' A ∩ C ⁻¹' B) = ∫ x in h ⁻¹' A, (κ (Q (h x))).real B ∂P := h2.symm.trans h3
  have hm : Measurable fun x => κ (Q (h x)) B := (κ.measurable_coe hB).comp hq
  have h5 : ∫ x in h ⁻¹' A, (κ (Q (h x))).real B ∂P = (∫⁻ x in h ⁻¹' A, κ (Q (h x)) B ∂P).toReal :=
    integral_toReal hm.aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)
  have hfin : ∫⁻ x in h ⁻¹' A, κ (Q (h x)) B ∂P ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x => prob_le_one) ?_)
    rw [lintegral_one]; exact measure_lt_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin).1 (h4.trans h5)

/-- A ray sample of the plane does not see null sets of the field. -/
theorem sample_congr {p : Seed} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℂ} {θ : ℝ}
    {h h' : Ω → PlaneField} {γ : Ω → Ray} (hs : RaySample (.plane p.r) p P z θ h γ) (he : h =ᵐ[P] h') :
    RaySample (.plane p.r) p P z θ h' γ := by
  obtain ⟨hz, hγ, hs⟩ := hs
  obtain ⟨e, he', hal⟩ := (ite_eq_left rfl ▸ hs : ∃ e : Ω → PlaneRay, _)
  refine ⟨hz, hγ, (ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)).symm ▸
    (⟨e, ⟨he'.1.congr (he.mono fun x hx => ?_), ?_⟩, ?_⟩ : ∃ e : Ω → PlaneRay, _)⟩
  · show (e x, reduceField p.r (moveField ⊤ z (θ * p.σ) (h x))) = _
    rw [hx]; rfl
  · rw [← he'.2]
    exact Measure.map_congr (he.mono fun x hx => by
      show _ = (e x, reduceField p.r (moveField ⊤ z (θ * p.σ) (h x)))
      rw [hx]; rfl)
  · filter_upwards [hal, he] with x x1 x2
    rw [← x2]; exact x1

end IGBlueprint.Lib.N27_1Q4
