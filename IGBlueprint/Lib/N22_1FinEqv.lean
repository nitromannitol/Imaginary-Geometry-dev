import IGBlueprint.Lib.N22_1FinFlatCM
import IGBlueprint.Lib.N22_1FinRsQ

/-!
# Node 22.1, uniqueness: the lifted law is comparable with the exit law

The flat plane field and the proper field have equivalent laws on a window compactly inside `U`
(`flat_equiv`). Hence every almost sure property of the pair (ray, field on `O`) under an exit law
holds under `flatLift` (`ae_lift`, `ae_lift_ray`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB QuantumZipper  InteractingSLE.GFF IGBlueprint.Lib.N25_2

theorem lintegral_pair0_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld ⊤}
    (hh : IsWholePlaneGFF h P) {H : (TestC0 → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H (pair0 x) ∂wpLaw = ∫⁻ ω, H (pair0 (h ω)) ∂P := by
  have e := GFFLaw.map_pairProc_eq wpLaw_spec.2 hh
  have e1 : wpLaw.map (fun x : Fld ⊤ => pair0 x) = P.map fun ω => pair0 (h ω) := e
  have hm : Measurable fun ω => pair0 (h ω) := measurable_pair0.comp hh.measurable
  rw [← lintegral_map hH measurable_pair0, e1, lintegral_map hH hm]

/-- The flat field does not depend on the normalisation. -/
theorem lintegral_flat_of {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld ⊤}
    (hh : IsWholePlaneGFF h P) {F : Fld ⊤ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂flat = ∫⁻ ω, ∫⁻ c, F (shift (h ω) c) ∂(volume : Measure ℝ) ∂P := by
  obtain ⟨G, hG, hFG⟩ := exists_coords hF
  have h1 := lintegral_flat_coords hG 0
  simp only [add_zero] at h1
  have hGm : Measurable fun ξ : TestC0 → ℝ => ∫⁻ c, G (ξ, c) := hG.lintegral_prod_right'
  simp only [hFG]
  rw [h1, lintegral_pair0_eq hh hGm]
  refine lintegral_congr fun ω => ?_
  simp only [coords_shift]
  exact (lintegral_add_left_eq_self (fun c => G (pair0 (h ω), c)) _).symm

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

/-- **The flat field and the proper field are comparable inside `U`.** -/
theorem flat_equiv (hU : properData U m) (hOU : insideCompactly O U) (h0 : (0 : ℂ) ∈ points O) :
    Equivalent (flat.map (restrictField O)) ((gffLaw U m).map (restrictField O)) := by
  obtain ⟨hOc, hOUs⟩ := hOU
  obtain ⟨W0, hW0o, hOW0, hW0U, hW0c⟩ :=
    exists_open_between_and_isCompact_closure hOc U.isOpen hOUs
  set W : Window := ⟨W0, hW0o⟩
  have hOW : closure (points O) ⊆ points W := hOW0
  have hWU : W ≤ U := fun z hz => hW0U (subset_closure hz)
  have hWb : Bornology.IsBounded (points W) := hW0c.isBounded.subset subset_closure
  have hW : ZBAdmissible W := zbAdmissible_of_isBounded hWb
  have hWne : (points W).Nonempty := ⟨0, hOW (subset_closure h0)⟩
  have hOW' : O ≤ W := fun z hz => hOW (subset_closure hz)
  have := N25_2.isProbabilityMeasure_gffLaw hW (m := fun _ => 0)
    ((locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _)
  set ref := (gffLaw W fun _ => 0).map (restrictDist (D := W) O) with href
  have h1 : Equivalent ((gffLaw U m).map (restrictField O)) ref := by
    have h1 := N25_2.proper_equiv_ref hU.1.2 hU.2.2.2.2 hWU hOc hOW hWne
    have e1 : (gffLaw W fun _ => 0).map (restrictField (U := W) O) = ref := by
      rw [href]
      congr 1
      funext T
      exact restrictField_eq hOW' T
    rwa [e1] at h1
  obtain ⟨Ω, mΩ, P, hP, h, Z, K, hh, hZ, hK, hZg, hind, hharm, hsplit⟩ :=
    N25_2.exists_plane_split hWb
  have hres : Measurable (restrictField (U := ⊤) O) := N2_3R.measurable_restrictField le_top
  have hRV : Measurable fun ω => restrictField O (h ω) := hres.comp hh.measurable
  have h2 : Equivalent (P.map fun ω => restrictField O (h ω)) ref := by
    have h2 := N25_2.split_equiv_ref hW hWne hOc hOW hZ hK hZg hind hharm
    have e1 : (fun ω => restrictField O (h ω)) = fun ω => restrictDist O (Z ω + K ω) := by
      funext ω
      rw [← hsplit ω, N25_2.restrictDist_restrictDist hOW' le_top, restrictField_eq le_top]
    rw [e1]; exact h2
  have h3 : ∀ c : ℝ, Equivalent (P.map fun ω => shift (restrictField O (h ω)) c) ref := fun c => by
    have hs : Measurable fun f : Fld O => shift f c :=
      N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
    have e1 : (P.map fun ω => shift (restrictField O (h ω)) c) =
        (P.map fun ω => restrictField O (h ω)).map fun f => shift f c :=
      (Measure.map_map hs hRV).symm
    rw [e1]
    exact N25_2.equivalent_trans (N25_2.equivalent_map hs h2)
      (N25_2.ref_shift_equiv hW hWne hOc hOW c)
  have h4 : Equivalent (flat.map (restrictField O)) ref := by
    have key : ∀ A : Set (Fld O), MeasurableSet A → flat.map (restrictField O) A =
        ∫⁻ c : ℝ, (P.map fun ω => shift (restrictField O (h ω)) c) A := fun A hA => by
      have hi : Measurable fun x : Fld ⊤ => (restrictField O ⁻¹' A).indicator (1 : Fld ⊤ → ℝ≥0∞) x :=
        measurable_one.indicator (hres hA)
      rw [Measure.map_apply hres hA, ← lintegral_indicator_one (hres hA), lintegral_flat_of hh hi,
        lintegral_lintegral_swap]
      · refine lintegral_congr fun c => ?_
        have hs : Measurable fun ω => shift (restrictField O (h ω)) c :=
          N25_2.measurable_shiftMap.comp (hRV.prodMk measurable_const)
        rw [Measure.map_apply hs hA, ← lintegral_indicator_one (hs hA)]
        refine lintegral_congr fun ω => ?_
        exact congrArg (A.indicator (1 : Fld O → ℝ≥0∞)) (N25_2.restrictField_shift (h ω) c)
      · exact (hi.comp (N25_2.measurable_shiftMap.comp ((hh.measurable.comp measurable_fst).prodMk
          measurable_snd))).aemeasurable
    refine ⟨Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_,
      Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
    · rw [key A hA]
      simp only [fun c => (h3 c).1 h0, lintegral_zero]
    · rw [key A hA] at h0
      have hs2 : Measurable fun x : ℝ × Ω => shift (restrictField O (h x.2)) x.1 :=
        N25_2.measurable_shiftMap.comp ((hRV.comp measurable_snd).prodMk measurable_fst)
      have hm : Measurable fun c : ℝ => (P.map fun ω => shift (restrictField O (h ω)) c) A := by
        have e : (fun c : ℝ => (P.map fun ω => shift (restrictField O (h ω)) c) A) =
            fun c => P (Prod.mk c ⁻¹' ((fun x : ℝ × Ω => shift (restrictField O (h x.2)) x.1) ⁻¹' A)) :=
          funext fun c => Measure.map_apply (hs2.comp measurable_prodMk_left) hA
        rw [e]
        exact measurable_measure_prodMk_left (hs2 hA)
      obtain ⟨c, hc⟩ := ((lintegral_eq_zero_iff hm).1 h0).exists
      exact (h3 c).2 hc
  exact N25_2.equivalent_trans h4 (N25_2.equivalent_symm h1)

/-- the pair (ray, field on `O`) under the lifted law -/
theorem ac_lift (hU : properData U m) (hO : exitWindow O U) {J : Measure (ExitPair U)}
    [IsProbabilityMeasure J] (hJ : ExitPrescription p m V J) :
    (flatLift J O).map (fun y => (y.1, restrictField O y.2)) ≪
      J.map (fun x => (rayCode x.1, restrictField O x.2)) := by
  have hOU : O ≤ U := fun z hz => hO.2.2.2 (subset_closure hz)
  have hr : Measurable (restrictField (U := ⊤) O) := N2_3R.measurable_restrictField le_top
  have hrU : Measurable (restrictField (U := U) O) := N2_3R.measurable_restrictField hOU
  have hR : Measurable fun x : ExitPair U => restrictField O x.2 := hrU.comp measurable_snd
  have hC : Measurable fun x : ExitPair U => rayCode x.1 := measurable_rayCode.comp measurable_fst
  have h1 : (flatLift J O).map (fun y => (y.1, restrictField O y.2)) =
      ((flat.map (restrictField O)) ⊗ₘ rayCond J O).map Prod.swap := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hF1 : Measurable fun y : RayPath × Fld ⊤ => F (y.1, restrictField O y.2) :=
      hF.comp (measurable_fst.prodMk (hr.comp measurable_snd))
    have hp : Measurable fun y : RayPath × Fld ⊤ => (y.1, restrictField O y.2) :=
      measurable_fst.prodMk (hr.comp measurable_snd)
    rw [lintegral_map hF hp,
      lintegral_flatLift J O hF1, lintegral_map hF measurable_swap,
      Measure.lintegral_compProd (f := fun a : Fld O × RayPath => F a.swap)
        (hF.comp measurable_swap), lintegral_map _ hr]
    · rfl
    · exact (Measurable.lintegral_kernel_prod_right' (κ := rayCond J O)
        (f := fun a : Fld O × RayPath => F a.swap) (hF.comp measurable_swap))
  have h2 : J.map (fun x => (rayCode x.1, restrictField O x.2)) =
      ((J.map fun x : ExitPair U => restrictField O x.2) ⊗ₘ rayCond J O).map Prod.swap := by
    have e := compProd_map_condDistrib (μ := J) (X := fun x : ExitPair U => restrictField O x.2)
      (Y := fun x : ExitPair U => rayCode x.1) hR.aemeasurable hC.aemeasurable
    unfold rayCond
    rw [e, Measure.map_map measurable_swap (hR.prodMk hC)]
    rfl
  have h3 : (J.map fun x : ExitPair U => restrictField O x.2) =
      (gffLaw U m).map (restrictField O) := by
    rw [← gff_map_eq hU hJ.1, Measure.map_map hrU measurable_snd]; rfl
  have := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (locallyIntegrableOn_of_proper hU)
  rw [h1, h2, h3]
  exact ((flat_equiv hU hO.2.2 hO.1).1.compProd_left _).map measurable_swap

theorem ae_lift (hU : properData U m) (hO : exitWindow O U) {J : Measure (ExitPair U)}
    [IsProbabilityMeasure J] (hJ : ExitPrescription p m V J) {q : RayPath → Fld O → Prop}
    (h : ∀ᵐ x ∂J, q (rayCode x.1) (restrictField O x.2)) :
    ∀ᵐ y ∂flatLift J O, q y.1 (restrictField O y.2) := by
  have hOU : O ≤ U := fun z hz => hO.2.2.2 (subset_closure hz)
  have hR : Measurable fun x : ExitPair U => (rayCode x.1, restrictField O x.2) :=
    (measurable_rayCode.comp measurable_fst).prodMk
      ((N2_3R.measurable_restrictField hOU).comp measurable_snd)
  have h1 : ∀ᵐ z ∂J.map (fun x => (rayCode x.1, restrictField O x.2)), q z.1 z.2 :=
    ae_map_of_ae' hR (stdAe_pair (ae_good hJ))
      ⟨_, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩ h
  exact ae_of_ae_map (measurable_fst.prodMk ((N2_3R.measurable_restrictField le_top).comp
    measurable_snd)).aemeasurable ((ac_lift hU hO hJ).ae_le h1)

theorem ae_lift_ray (hU : properData U m) (hO : exitWindow O U) {J : Measure (ExitPair U)}
    [IsProbabilityMeasure J] (hJ : ExitPrescription p m V J) {q : PlaneRay → Prop}
    (h : ∀ᵐ x ∂J, q x.1) : ∀ᵐ y ∂flatLift J O, q (rayDecode y.1) :=
  ae_lift hU hO hJ (q := fun s _ => q (rayDecode s)) (by
    filter_upwards [h, ae_good hJ] with x h1 h2
    rwa [rayDecode_rayCode h2])

/-- The field marginal of the lifted law. -/
theorem lift_snd (J : Measure (ExitPair U)) [IsFiniteMeasure J] :
    (flatLift J O).map Prod.snd = flat := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF1 : Measurable fun y : RayPath × Fld ⊤ => F y.2 := hF.comp measurable_snd
  rw [lintegral_map hF measurable_snd, lintegral_flatLift J O hF1]
  exact lintegral_congr fun h => by simp

theorem ae_lift_fld (J : Measure (ExitPair U)) [IsFiniteMeasure J] {q : Fld ⊤ → Prop}
    (h : ∀ᵐ x ∂flat, q x) : ∀ᵐ y ∂flatLift J O, q y.2 := by
  rw [← lift_snd (O := O) J] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

end IGBlueprint.Lib.N22_1Fin
