import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N24_3FinSrc
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N25_1FinMove

/-!
# Node 27.3, piece K1: Gaussian conditional laws on another sample space and in moved coordinates

`green_pull`: a Green conditional law on the space of a sample holds for the sample. `green_back`: moving the
coordinate back to the window of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N27_1Fin LQGMetric

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [mY : MeasurableSpace Y] {P : Measure Ω}
  [IsProbabilityMeasure P] {J : Measure Y} {Φ : Ω → Y} {F : Y → X}

omit [IsProbabilityMeasure P] in
theorem known_pull (hΦ : AEMeasurable Φ P) (hJ : P.map Φ = J) {S : Set Y}
    (h : Known J (readSigma J F) S) : Known P (readSigma P fun x => F (Φ x)) (Φ ⁻¹' S) := by
  obtain ⟨B, hB, h1⟩ := h
  obtain ⟨hBm, C, hC, h2⟩ := N22_1Fin.mem_readSigma.1 hB
  refine ⟨hΦ.mk Φ ⁻¹' B, N22_1Fin.mem_readSigma.2 ⟨hΦ.measurable_mk hBm, C, hC, ?_⟩, ?_⟩
  · rw [← hJ] at h2
    filter_upwards [ae_of_ae_map hΦ h2, hΦ.ae_eq_mk] with x h3 h4
    rw [mem_preimage, ← h4, h3]
  · rw [← hJ] at h1
    filter_upwards [ae_of_ae_map hΦ h1, hΦ.ae_eq_mk] with x h3 h4
    rw [mem_preimage, mem_preimage, ← h4, h3]

omit [IsProbabilityMeasure P] in
/-- The completed record of the sample reads what the completed record of its law reads. -/
theorem measurable_pull (hΦ : AEMeasurable Φ P) (hJ : P.map Φ = J) :
    @Measurable Ω Y (readSigma P fun x => F (Φ x)) (readSigma J F) (hΦ.mk Φ) := by
  intro B hB
  obtain ⟨hBm, C, hC, h2⟩ := N22_1Fin.mem_readSigma.1 hB
  refine N22_1Fin.mem_readSigma.2 ⟨hΦ.measurable_mk hBm, C, hC, ?_⟩
  rw [← hJ] at h2
  filter_upwards [ae_of_ae_map hΦ h2, hΦ.ae_eq_mk] with x h3 h4
  rw [mem_preimage, ← h4, h3]

/-- **A Green conditional law on the space of a sample holds for the sample.** -/
theorem green_pull (hΦ : AEMeasurable Φ P) (hJ : P.map Φ = J) (hF : AEMeasurable F J) {V : Window}
    {h N : Y → Fld V} (hh : Measurable h) {A : Y → Set ℂ} (hg : GreenGiven J (readSigma J F) h N A) :
    GreenGiven P (readSigma P fun x => F (Φ x)) (fun x => h (Φ x)) (fun x => N (Φ x)) (fun x => A (Φ x)) := by
  subst hJ
  set J := P.map Φ with hJ
  have hJp : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hΦ).2 inferInstance
  refine ⟨hg.1.comp_aemeasurable hΦ, fun B hB => known_pull hΦ rfl (hg.2.1 B hB), fun φ => ?_⟩
  have hfm : Measurable fun y => cis (h y φ) := cis_cont.measurable.comp ((measurable_distOn_apply φ).comp hh)
  have hfi : Integrable (fun y => cis (h y φ)) J :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun x => (norm_cis_one _).le)
  set v : Y → ℂ := J[fun y => cis (h y φ) | readSigma J F]
  have hvm : StronglyMeasurable[readSigma J F] v := stronglyMeasurable_condExp
  have hvi : Integrable v J := integrable_condExp
  have hle := N42_1Fin.readSigma_le (P := P) fun x => F (Φ x)
  have hleJ := N42_1Fin.readSigma_le (P := J) F
  have hi1 : Integrable (fun x => cis (h (Φ x) φ)) P :=
    Integrable.of_bound (hfm.comp_aemeasurable hΦ).aestronglyMeasurable 1 (ae_of_all _ fun x => (norm_cis_one _).le)
  have hi2 : Integrable (fun x => v (Φ x)) P := by
    exact (integrable_map_measure hvi.1 hΦ).1 hvi
  have key : (fun x => v (Φ x)) =ᵐ[P] P[fun x => cis (h (Φ x) φ) | readSigma P fun x => F (Φ x)] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hi1 (fun s _ _ => hi2.integrableOn) ?_ ?_
    · intro s hs _
      obtain ⟨-, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hs
      set C' : Set Y := toMeasurable J (F ⁻¹' C)
      have hC'm : MeasurableSet C' := measurableSet_toMeasurable _ _
      have hC' : ∀ᵐ y ∂J, y ∈ C' ↔ F y ∈ C := by
        have h5 : NullMeasurableSet (F ⁻¹' C) J := hF.nullMeasurableSet_preimage hC
        filter_upwards [h5.toMeasurable_ae_eq] with y hy
        exact iff_of_eq hy
      have hC'r : MeasurableSet[readSigma J F] C' := N22_1Fin.mem_readSigma.2 ⟨hC'm, C, hC, hC'⟩
      have h4 : s =ᵐ[P] Φ ⁻¹' C' := by
        filter_upwards [h3, ae_of_ae_map hΦ hC'] with x h5 h6
        exact propext (h5.trans h6.symm)
      rw [setIntegral_congr_set h4, setIntegral_congr_set h4]
      have e1 : ∫ x in Φ ⁻¹' C', v (Φ x) ∂P = ∫ y in C', v y ∂J := by
        rw [setIntegral_map hC'm hvi.1 hΦ]
      have e2 : ∫ x in Φ ⁻¹' C', cis (h (Φ x) φ) ∂P = ∫ y in C', cis (h y φ) ∂J := by
        rw [setIntegral_map hC'm hfm.aestronglyMeasurable hΦ]
      rw [e1, e2]
      exact setIntegral_condExp hleJ hfi hC'r
    · refine ⟨fun x => v (hΦ.mk Φ x), hvm.comp_measurable (measurable_pull hΦ rfl), ?_⟩
      filter_upwards [hΦ.ae_eq_mk] with x hx
      show v _ = v _
      rw [hx]
  refine key.symm.trans ?_
  exact ae_of_ae_map hΦ (hg.2.2 φ)

/-! ### Moving back -/

section Back

open IGBlueprint.Lib.N28_2Fin

variable {U : Window} {z : ℂ} {c : ℝ}

/-- The Green form off a moved closed set. -/
theorem green_moved {K : Set ℂ} (hK : IsClosed K) (χ : Test U) :
    greenCov (points (around U z) \ K) (bk (-z) maps_around χ) (bk (-z) maps_around χ) =
      greenCov (points U \ (· + z) '' K) χ χ := by
  have hb : BijOn (fun w : ℂ => w + z) (points (around U z)) (points U) :=
    ⟨fun w hw => around_maps w hw, fun a _ b _ h => add_right_cancel h, fun w hw =>
      ⟨w + -z, maps_around w hw, by ring⟩⟩
  have hK' : IsClosed ((· + z) '' K) := (Homeomorph.addRight z).isClosedMap _ hK
  have hd : ∀ w : ℂ, deriv (fun w : ℂ => w + z) w = 1 := fun w => by simp
  have hp : N21_2Fin.IsPush (fun w : ℂ => w + z) (around U z) (bk (-z) maps_around χ) χ := by
    refine ⟨fun y hy => ?_, fun w _ => ?_⟩
    · rw [hb.image_eq] at hy
      exact image_eq_zero_of_notMem_tsupport fun h => hy (χ.tsupport_subset h)
    · rw [hd, bk_apply]; simp
  refine (N24_3Fin.green_push (by fun_prop) hb hK' hK (fun w _ => ?_) hp hp).symm
  exact ⟨fun ⟨a, ha, e⟩ => by rwa [← add_right_cancel e], fun h => ⟨w, h, rfl⟩⟩

theorem back_apply (N : Fld (around U z)) (χ : Test U) :
    moveField U (-z) (-c) N χ = N (bk (-z) maps_around χ) + -c * mass χ :=
  moveField_apply maps_around N χ

theorem measurable_back : Measurable (moveField U (-z) (-c) : Fld (around U z) → Fld U) :=
  measurable_moveField maps_around

/-- **A Green conditional law in moved coordinates.** -/
theorem green_back {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fld U} {N : Ω → Fld (around U z)} {K : Ω → Set ℂ} (hK : ∀ᵐ x ∂P, IsClosed (K x))
    (hg : GreenGiven P G (fun x => moveField (around U z) z c (h x)) N fun x => points (around U z) \ K x) :
    GreenGiven P G h (fun x => moveField U (-z) (-c) (N x)) fun x => points U \ (· + z) '' K x := by
  refine ⟨measurable_back.comp_aemeasurable hg.1, fun B hB => hg.2.1 _ (measurable_back hB), fun χ => ?_⟩
  set d : ℂ := cis (-c * mass χ)
  have e1 : (fun x => cis (h x χ)) = d • fun x => cis (moveField (around U z) z c (h x) (bk (-z) maps_around χ)) := by
    funext x
    have h1 : h x χ = moveField (around U z) z c (h x) (bk (-z) maps_around χ) + -c * mass χ := by
      rw [← back_apply, move_back_self]
    rw [Pi.smul_apply, smul_eq_mul, h1]
    simp only [d]
    unfold cis
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1]
  refine (condExp_smul (μ := P) d (fun x => cis (moveField (around U z) z c (h x) (bk (-z) maps_around χ))) G).trans ?_
  filter_upwards [hg.2.2 (bk (-z) maps_around χ), hK] with x h2 h3
  rw [Pi.smul_apply, h2, green_moved h3, back_apply, smul_eq_mul]
  simp only [d]
  rw [charG_eq (N x _), charG_eq (N x _ + _)]
  unfold cis
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

end Back

end IGBlueprint.Lib.N27_3K1
