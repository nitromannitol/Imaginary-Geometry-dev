import IGBlueprint.Lib.N22_1AbsoluteGraphCollapse
import IGBlueprint.Lib.N22_1ProperRetainedReconstruct
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.S22

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N27_1.Q025.Marked
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 N22_1

/-- A disintegration given by a kernel, from its rectangle identities. -/
theorem given_of_kernel {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G)
    (K : Kernel X Y) [IsMarkovKernel K]
    (h : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      μ {ω | F ω ∈ A ∧ G ω ∈ B} = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂μ) :
    Given μ F G K :=
  ⟨hF.aemeasurable, hG.aemeasurable, K.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, h⟩

/-- The weighted form of the rectangle identities of a disintegration. -/
theorem given_lintegral {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure Ω} {F : Ω → X} {G : Ω → Y}
    (hF : Measurable F) (hG : Measurable G) (K : Kernel X Y) (hK : Given μ F G K)
    {B : Set Y} (hB : MeasurableSet B) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω in G ⁻¹' B, φ (F ω) ∂μ = ∫⁻ ω, K (F ω) B * φ (F ω) ∂μ := by
  have hm : (μ.restrict (G ⁻¹' B)).map F = (μ.map F).withDensity (fun a => K a B) := by
    ext A hA
    rw [Measure.map_apply hF hA, Measure.restrict_apply (hF hA), withDensity_apply _ hA,
      setLIntegral_map hA (K.measurable_coe hB) hF]
    exact hK.2.2.2.2 A B hA hB
  rw [← lintegral_map hφ hF, hm,
    lintegral_withDensity_eq_lintegral_mul _ (K.measurable_coe hB) hφ,
    lintegral_map ((K.measurable_coe hB).mul hφ) hF]
  rfl

/-- A density on the observed coordinate does not change the conditional kernel. -/
theorem tiltRetained {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (X × Y)} {K : Kernel Y X} [IsMarkovKernel K]
    (hK : Given μ Prod.snd Prod.fst K)
    {d : Y → ℝ≥0∞} (hd : Measurable d) :
    Given (μ.withDensity (d ∘ Prod.snd)) Prod.snd Prod.fst K := by
  refine given_of_kernel measurable_snd measurable_fst K ?_
  intro A B hA hB
  have hs : MeasurableSet {z : X × Y | z.2 ∈ A ∧ z.1 ∈ B} :=
    (measurable_snd hA).inter (measurable_fst hB)
  rw [withDensity_apply _ hs]
  refine Eq.trans ?_ (setLIntegral_withDensity_eq_setLIntegral_mul μ (f := d ∘ Prod.snd)
    (hd.comp measurable_snd) (g := fun z => K z.2 B)
    ((K.measurable_coe hB).comp measurable_snd) (measurable_snd hA)).symm
  have h := given_lintegral measurable_snd measurable_fst K hK hB (φ := A.indicator d)
    (hd.indicator hA)
  have h1 : ∫⁻ z in Prod.fst ⁻¹' B, A.indicator d z.2 ∂μ =
      ∫⁻ z in {z : X × Y | z.2 ∈ A ∧ z.1 ∈ B}, (d ∘ Prod.snd) z ∂μ := by
    rw [show {z : X × Y | z.2 ∈ A ∧ z.1 ∈ B} = Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' B from rfl,
      ← setLIntegral_indicator (measurable_snd hA)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z.2 ∈ A <;> simp [Set.indicator, hz]
  have h2 : ∫⁻ z, K z.2 B * A.indicator d z.2 ∂μ =
      ∫⁻ z in Prod.snd ⁻¹' A, ((d ∘ (Prod.snd : X × Y → Y)) * fun z : X × Y => K z.2 B) z ∂μ := by
    rw [← lintegral_indicator (measurable_snd hA)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z.2 ∈ A <;> simp [Set.indicator, hz, mul_comm]
  rw [← h1, h, h2]

/-- An exact joint identity extends the conditional law from the retained observation to the
full field. -/
theorem extendGiven {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] {J : Measure (X × Y)} [SFinite J]
    {f : Y → A} (hf : Measurable f) {K : Kernel A X} [IsMarkovKernel K]
    (hK : Given (J.map (fun x => (x.1, f x.2))) Prod.snd Prod.fst K)
    (L : Kernel A Y) [IsMarkovKernel L]
    (hj : J.map (fun x => ((x.1, f x.2), x.2)) =
      J.map (fun x => (x.1, f x.2)) ⊗ₘ L.comap Prod.snd measurable_snd) :
    Given J Prod.snd Prod.fst (fun y => K (f y)) := by
  change Given J Prod.snd Prod.fst (K.comap f hf)
  refine given_of_kernel measurable_snd measurable_fst _ ?_
  intro C B hC hB
  have hq : Measurable (fun x : X × Y => (x.1, f x.2)) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  have hT : Measurable (fun x : X × Y => ((x.1, f x.2), x.2)) := hq.prodMk measurable_snd
  have hB' : MeasurableSet (Prod.fst ⁻¹' B : Set (X × A)) := measurable_fst hB
  have hL : J {x : X × Y | x.2 ∈ C ∧ x.1 ∈ B} =
      ∫⁻ w, K w.2 B * L w.2 C ∂J.map (fun x => (x.1, f x.2)) := by
    have he : J {x : X × Y | x.2 ∈ C ∧ x.1 ∈ B} =
        (J.map (fun x => ((x.1, f x.2), x.2))) ((Prod.fst ⁻¹' B : Set (X × A)) ×ˢ C) := by
      rw [Measure.map_apply hT (hB'.prod hC)]
      congr 1
      ext x
      exact and_comm
    rw [he, hj, Measure.compProd_apply_prod hB' hC]
    exact given_lintegral measurable_snd measurable_fst K hK hB (φ := fun a => L a C)
      (L.measurable_coe hC)
  have hR : ∫⁻ y in Prod.snd ⁻¹' C, K (f y.2) B ∂J =
      ∫⁻ w, K w.2 B * L w.2 C ∂J.map (fun x => (x.1, f x.2)) := by
    have hg : Measurable (fun z : (X × A) × Y => K z.1.2 B) :=
      (K.measurable_coe hB).comp measurable_fst.snd
    have he : ∫⁻ y in Prod.snd ⁻¹' C, K (f y.2) B ∂J =
        ∫⁻ z in (univ : Set (X × A)) ×ˢ C, K z.1.2 B
          ∂(J.map (fun x => ((x.1, f x.2), x.2))) := by
      rw [setLIntegral_map (MeasurableSet.univ.prod hC) hg hT]
      congr 2
      ext x
      simp
    rw [he, hj, Measure.setLIntegral_compProd hg MeasurableSet.univ hC, setLIntegral_univ]
    refine lintegral_congr fun w => ?_
    show ∫⁻ _ in C, K w.2 B ∂(L w.2) = K w.2 B * L w.2 C
    exact setLIntegral_const _ _
  exact hL.trans hR.symm

/-- A kernel that reads only the second coordinate commutes with maps of the first. -/
theorem map_compProd_comap_snd {X X' A Y : Type} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace A] [MeasurableSpace Y] (M : Measure (X × A)) [SFinite M]
    {g : X → X'} (hg : Measurable g) (L : Kernel A Y) [IsMarkovKernel L] :
    (M ⊗ₘ L.comap Prod.snd measurable_snd).map (fun z => ((g z.1.1, z.1.2), z.2)) =
      M.map (fun w => (g w.1, w.2)) ⊗ₘ L.comap Prod.snd measurable_snd := by
  have hg' : Measurable (fun w : X × A => (g w.1, w.2)) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun z : (X × A) × Y => ((g z.1.1, z.1.2), z.2)) :=
    (hg'.comp measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hm hS, Measure.compProd_apply (hm hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hg']
  rfl

/-- Extend the fixed seam of `O` to a larger ambient domain. -/
theorem extendSeam {O U : Window} {C : Set ℂ} (G : ExitSeamSetup O O C) (h : O ≤ U) :
    ∃ G' : ExitSeamSetup U O C, G'.A = G.A := by
  exact ⟨{ G with
    WU := ⟨G.WU.1, G.WU.2.trans h⟩
    ψplateau := ⟨G.ψplateau.1, G.ψplateau.2.1, G.ψplateau.2.2.1.trans h, G.ψplateau.2.2.2⟩
    θplateau := ⟨G.θplateau.1, G.θplateau.2.1, G.θplateau.2.2.1.trans h, G.θplateau.2.2.2⟩ }, rfl⟩

/-- The conditional law of the exit record given the retained field. -/
theorem retainedKernel {p : Seed} {V A : Window} {S : Measure (PlaneRay × PlaneField)}
    (hS : AbsoluteExitLaw p V S)
    (hfin : SigmaFinite (S.map (fun x => restrictDist A x.2))) :
    ∃ K : Kernel (Fld A) PlaneRay, IsMarkovKernel K ∧
      Given (S.map (fun x => (x.1, restrictDist A x.2))) Prod.snd Prod.fst K := by
  letI := hS.1
  letI := hfin
  have hc : ∀ᵐ x ∂S, x.1 ∈ planeCont :=
    hS.2.1.mono fun x hx => continuous_stopped_plane hx.1 hx.2.1
  have hH : Measurable (fun x : PlaneRay × PlaneField => restrictDist A x.2) :=
    (measurable_restrictDist A).comp measurable_snd
  have hF : Measurable (fun x : PlaneRay × PlaneField => encodePlane x.1) :=
    measurable_encodePlane.comp measurable_fst
  obtain ⟨K₀, hK₀, hG⟩ := exists_sigmaFinite_given (P := S) hH hF
  letI := hK₀
  have hmk : IsMarkovKernel (K₀.map decodePlane) := Kernel.IsMarkovKernel.map _ measurable_decodePlane
  refine ⟨K₀.map decodePlane, hmk, ?_⟩
  letI := hmk
  have hq : Measurable (fun x : PlaneRay × PlaneField => (x.1, restrictDist A x.2)) :=
    measurable_fst.prodMk hH
  refine given_of_kernel measurable_snd measurable_fst _ ?_
  intro C B hC hB
  have hB' : MeasurableSet (decodePlane ⁻¹' B) := measurable_decodePlane hB
  have hs : MeasurableSet {z : PlaneRay × Fld A | z.2 ∈ C ∧ z.1 ∈ B} :=
    (measurable_snd hC).inter (measurable_fst hB)
  have hg : Measurable (fun z : PlaneRay × Fld A => (K₀.map decodePlane) z.2 B) :=
    ((K₀.map decodePlane).measurable_coe hB).comp measurable_snd
  rw [Measure.map_apply hq hs, setLIntegral_map (measurable_snd hC) hg hq]
  have he : S ((fun x : PlaneRay × PlaneField => (x.1, restrictDist A x.2)) ⁻¹'
        {z | z.2 ∈ C ∧ z.1 ∈ B}) =
      S {x | restrictDist A x.2 ∈ C ∧ encodePlane x.1 ∈ decodePlane ⁻¹' B} := by
    refine measure_congr (hc.mono fun x hx => ?_)
    change (restrictDist A x.2 ∈ C ∧ x.1 ∈ B) =
      (restrictDist A x.2 ∈ C ∧ decodePlane (encodePlane x.1) ∈ B)
    rw [decodePlane_encode hx]
  rw [he, hG.2.2.2.2 C _ hC hB']
  refine setLIntegral_congr_fun (hH hC) fun x _ => ?_
  exact (Kernel.map_apply' K₀ measurable_decodePlane _ hB).symm

/-- Forget the terminal time in the nested disintegration. -/
theorem forgetClock {U A : Window} {J : Measure (ExitPair U)}
    {R : ExitPair U → MarkedHistory} (hR : Measurable R) [SigmaFinite (J.map R)]
    (hread : ∀ᵐ x ∂J, (R x).2 = x.1)
    (K : Kernel MarkedHistory (Fld U)) [IsMarkovKernel K] (hK : Given J R Prod.snd K)
    (L : Kernel (Fld A) (Fld U)) [IsMarkovKernel L]
    (hL : ∀ᵐ x ∂J, Given (K (R x)) (restrictDist A) id L) :
    J.map (fun x => ((x.1, restrictDist A x.2), x.2)) =
      J.map (fun x => (x.1, restrictDist A x.2)) ⊗ₘ L.comap Prod.snd measurable_snd := by
  haveI : SigmaFinite J := SigmaFinite.of_map J hR.aemeasurable inferInstance
  have hN := nested_given_exterior_source hR measurable_snd K hK
    (measurable_restrictDist A) measurable_id L hL
  have hrA : Measurable (fun x : ExitPair U => restrictDist A x.2) :=
    (measurable_restrictDist A).comp measurable_snd
  have hM : Measurable (fun x : ExitPair U => (R x, restrictDist A x.2)) := hR.prodMk hrA
  have hT : Measurable (fun x : ExitPair U => ((R x, restrictDist A x.2), x.2)) :=
    hM.prodMk measurable_snd
  have hg : Measurable (fun z : (MarkedHistory × Fld A) × Fld U => ((z.1.1.2, z.1.2), z.2)) :=
    (measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd
  have h := congrArg (fun m => m.map
    (fun z : (MarkedHistory × Fld A) × Fld U => ((z.1.1.2, z.1.2), z.2))) hN
  change (J.map (fun x : ExitPair U => ((R x, restrictDist A x.2), x.2))).map
      (fun z => ((z.1.1.2, z.1.2), z.2)) =
    (J.map (fun x : ExitPair U => (R x, restrictDist A x.2)) ⊗ₘ
      L.comap Prod.snd measurable_snd).map (fun z => ((z.1.1.2, z.1.2), z.2)) at h
  rw [map_compProd_comap_snd _ measurable_snd L, Measure.map_map hg hT,
    Measure.map_map (measurable_fst.snd.prodMk measurable_snd) hM] at h
  have e1 : J.map ((fun z : (MarkedHistory × Fld A) × Fld U => ((z.1.1.2, z.1.2), z.2)) ∘
        fun x : ExitPair U => ((R x, restrictDist A x.2), x.2)) =
      J.map (fun x => ((x.1, restrictDist A x.2), x.2)) :=
    Measure.map_congr (hread.mono fun x hx => by
      change (((R x).2, restrictDist A x.2), x.2) = ((x.1, restrictDist A x.2), x.2)
      rw [hx])
  have e2 : J.map ((fun w : MarkedHistory × Fld A => (w.1.2, w.2)) ∘
        fun x : ExitPair U => (R x, restrictDist A x.2)) =
      J.map (fun x => (x.1, restrictDist A x.2)) :=
    Measure.map_congr (hread.mono fun x hx => by
      change ((R x).2, restrictDist A x.2) = (x.1, restrictDist A x.2)
      rw [hx])
  rw [e1, e2] at h
  exact h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → PlaneField} {p : Seed} {O V U : Window} {S : Measure (PlaneRay × PlaneField)}

/-- The plane terminal record is conditionally independent of the field given the collar. -/
theorem planeJoint (hh : IsNormalizedWPGFF h P) (hV : exitWindow V O)
    (hO : IsCompact (closure (points O))) (hS : AbsoluteExitLaw p V S)
    (G : ExitSeamSetup O O (closure (points V))) :
    ∃ L : Kernel (Fld G.A) PlaneField, IsMarkovKernel L ∧
      S.map (fun x => ((x.1, restrictDist G.A x.2), x.2)) =
      S.map (fun x => (x.1, restrictDist G.A x.2)) ⊗ₘ
        L.comap Prod.snd measurable_snd := by
  letI := hS.1
  have hadm : ZBAdmissible O :=
    LQGMetric.zbAdmissible_of_isBounded (hO.isBounded.subset subset_closure)
  have hUne : (points O).Nonempty := ⟨0, hV.2.2.2 (subset_closure hV.1)⟩
  have hm : Harmonic (points O) (fun _ => (0 : ℝ)) :=
    fun _ _ => InnerProductSpace.harmonicAt_const _
  have hSc : ∀ᵐ x ∂S, x.1 ∈ planeCont :=
    hS.2.1.mono fun x hx => continuous_stopped_plane hx.1 hx.2.1
  obtain ⟨Lw, hLw, Lp, hLp, hLwG, hLpG⟩ := exists_fixed_seam_kernels hh.1 G hadm hm
  letI := hLw
  letI := hLp
  let E (x : PlaneRay × PlaneField) : PlaneCode × PlaneField := (encodePlane x.1, x.2)
  let D (x : PlaneCode × PlaneField) : PlaneRay × PlaneField := (decodePlane x.1, x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := S.map E
  have hBD : B.map D = S := by
    have hDE : D ∘ E =ᵐ[S] id := hSc.mono fun x hx => by
      change (decodePlane (encodePlane x.1), x.2) = x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE, Measure.map_congr hDE, Measure.map_id]
  haveI : SigmaFinite B := by
    apply SigmaFinite.of_map _ hD.aemeasurable
    rw [hBD]
    infer_instance
  have hRay : B.map (Prod.fst ∘ D) = S.map Prod.fst := by
    rw [← Measure.map_map measurable_fst hD, hBD]
  have hGeom : ∀ᵐ e ∂S.map Prod.fst, e ∈ planeCont ∧ e.stoppedAt V := by
    rw [← hRay]
    exact ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hD).aemeasurable
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hSc))
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hSc.and (hS.2.1.mono fun x hx => hx.1))))
  let τ (e : PlaneRay) := e.exitTime V
  have hτ : RecordStop (S.map Prod.fst) PlaneRay.absolute τ := exit_time_recordStop hGeom
  obtain ⟨hFin, K, hK, hGiven, hCert⟩ := forward_exit_certificates hh G hV hadm hUne hm Lw hLwG
    Lp hLpG hS hτ (ae_of_all _ fun _ => le_rfl)
  letI := hK
  let H := markedObservation τ
  let R := hGiven.1.mk H
  have hR := hGiven.1.measurable_mk
  have hHR : H =ᵐ[S] R := hGiven.1.ae_eq_mk
  have hGiven' : Given S R Prod.snd K := RMk.given_congr hGiven hHR EventuallyEq.rfl
  haveI : SigmaFinite (S.map R) := (Measure.map_congr hHR) ▸ hFin
  have hL : ∀ᵐ x ∂S, Given (K (R x)) (restrictDist G.A) id (G.planeGlue Lw) := by
    filter_upwards [hCert, hHR] with x hx hr
    change H x = R x at hr
    rw [← hr]
    exact given_glued_field (U := ⊤) (A := G.A) (E := G.E) le_top le_top G.J.ψsmooth
      (inter_subset_right.trans (G.J.ψside.trans G.J.Binner))
      (inter_subset_right.trans G.J.ψcomplement) Lw hx.2.2.1
  have hread : ∀ᵐ x ∂S, (R x).2 = x.1 := by
    filter_upwards [hS.2.1, hHR] with x hx hr
    change H x = R x at hr
    rw [← hr]
    exact hx.1.2.2
  exact ⟨G.planeGlue Lw, inferInstance,
    forgetClock (U := ⊤) (J := S) hR hread K hGiven' (G.planeGlue Lw) hL⟩

/-- The proper terminal record is conditionally independent of the field given the collar. -/
theorem properJoint (hh : IsNormalizedWPGFF h P) {m : ℂ → ℝ}
    (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ L : Kernel (Fld G.A) (Fld U), IsMarkovKernel L ∧
      J.map (fun x => ((x.1, restrictDist G.A x.2), x.2)) =
      J.map (fun x => (x.1, restrictDist G.A x.2)) ⊗ₘ
        L.comap Prod.snd measurable_snd := by
  letI := hJ.1.1
  have hUne : (points U).Nonempty := ⟨0, hU.2.2.1⟩
  have hJc := exit_continuous hJ
  obtain ⟨Lw, hLw, Lp, hLp, hLwG, hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  let E (x : ExitPair U) : PlaneCode × Fld U := (encodePlane x.1, x.2)
  let D (x : PlaneCode × Fld U) : ExitPair U := (decodePlane x.1, x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := J.map E
  have hBD : B.map D = J := by
    have hDE : D ∘ E =ᵐ[J] id := hJc.mono fun x hx => by
      change (decodePlane (encodePlane x.1), x.2) = x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE, Measure.map_congr hDE, Measure.map_id]
  haveI : IsProbabilityMeasure B := inferInstance
  have hRay : B.map (Prod.fst ∘ D) = J.map Prod.fst := by
    rw [← Measure.map_map measurable_fst hD, hBD]
  have hGeom : ∀ᵐ e ∂J.map Prod.fst, e ∈ planeCont ∧ e.stoppedAt V := by
    rw [← hRay]
    exact ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hD).aemeasurable
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hJc))
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hJc.and (hJ.2.1.mono fun x hx => hx.1))))
  let τ (e : PlaneRay) := e.exitTime V
  have hτ : exitStop V J τ := ⟨exit_time_recordStop hGeom, ae_of_all _ fun _ => le_rfl⟩
  obtain ⟨R, hR, hRH, K, hK, hGiven, hCert⟩ := reverse_exit_certificates_with_proper hh G hV
    hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ hτ
  letI := hK
  have hL : ∀ᵐ x ∂J, Given (K (R x)) (restrictDist G.A) id (G.properGlue Lp) :=
    hCert.mono fun _ hx => hx.2.2.2.1
  have hRray : ∀ᵐ x ∂J, (R x).2 = x.1 := by
    filter_upwards [hRH, hJ.2.1] with x hx hg
    rw [hx]
    exact hg.1.2.2
  exact ⟨G.properGlue Lp, inferInstance,
    forgetClock hR hRray K hGiven (G.properGlue Lp) hL⟩

/-- Reverse transfer fixes the same retained kernel for each proper domain. -/
theorem properRetained (hh : IsNormalizedWPGFF h P) (hp : p.good)
    (hS : AbsoluteExitLaw p V S) (hF : S.map Prod.snd = (P.prod volume).map (model 1 h))
    {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J)
    {K : Kernel (Fld G.A) PlaneRay} [IsMarkovKernel K]
    (hK : Given (S.map (fun x => (x.1, restrictDist G.A x.2))) Prod.snd Prod.fst K) :
    Given (J.map (fun x => (x.1, restrictDist G.A x.2))) Prod.snd Prod.fst K := by
  obtain ⟨S', hS', hF', -, hden⟩ := reverse_absolute_exit_retained hh hU hV G hJ
  have e : S = S' := absolute_exit_unique hh.1 hp hV hS hS' hF hF'
  subst e
  have hd : Measurable ((((gffLaw U m).map (restrictDist G.A)).map (restrictDist G.Y)).rnDeriv
      ((((P.prod volume).map (model 1 h)).map (restrictDist G.A)).map (restrictDist G.Y)) ∘
      (restrictDist G.Y : Fld G.A → Fld G.Y)) :=
    (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist _)
  have h1 := tiltRetained hK hd
  have h2 : (S.map (fun z => (z.1, restrictDist G.A z.2))).withDensity
      (((((gffLaw U m).map (restrictDist G.A)).map (restrictDist G.Y)).rnDeriv
        ((((P.prod volume).map (model 1 h)).map (restrictDist G.A)).map (restrictDist G.Y)) ∘
        (restrictDist G.Y : Fld G.A → Fld G.Y)) ∘ Prod.snd) =
      J.map (fun z => (z.1, restrictDist G.A z.2)) := hden
  rw [h2] at h1
  exact h1

/-- A kernel of the collar field, read from the field on `O`. -/
theorem readOnO {A : Window} (hAO : A ≤ O) (hOU : O ≤ U)
    (K : Kernel (Fld A) PlaneRay) (T : Fld U) :
    (K.comap (restrictDist A : Fld O → Fld A) (measurable_restrictDist A))
      (restrictField O T) = K (restrictDist A T) := by
  change K (restrictDist A (restrictField O T)) = _
  rw [restrictField_eq hOU, InteractingSLE.GFF.restrictDist_restrictDist hAO hOU]

/-- One kernel of the field on `O` disintegrates the marked exit record for the plane field
and for every proper domain containing `O` compactly. -/
theorem commonMarkedExit (hh : IsNormalizedWPGFF h P) (hp : p.good)
    (hV : exitWindow V O) (hO : IsCompact (closure (points O)))
    (hS : AbsoluteExitLaw p V S) (hF : S.map Prod.snd = (P.prod volume).map (model 1 h)) :
    ∃ K : Kernel (Fld O) PlaneRay, IsMarkovKernel K ∧
      Given S Prod.snd Prod.fst (fun T => K (restrictField O T)) ∧
      ∀ (U : Window) (m : ℂ → ℝ), properData U m → insideCompactly O U →
        Given (exitJoint p m V U) Prod.snd Prod.fst (fun T => K (restrictField O T)) := by
  have hne : (closure (points V)).Nonempty := ⟨0, subset_closure hV.1⟩
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 hne hV.2.2.2 (le_refl O)
  have hfin : SigmaFinite (S.map (fun x => restrictDist G.A x.2)) := by
    rw [show (fun x : PlaneRay × PlaneField => restrictDist G.A x.2) =
      (restrictDist G.A : PlaneField → Fld G.A) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_restrictDist _) measurable_snd, hF]
    exact sigmaFinite_local_unpinned hh.1.measurable (G.A_nonempty hne)
  obtain ⟨K, hK, hread⟩ := retainedKernel hS hfin
  letI := hK
  refine ⟨K.comap (restrictDist G.A : Fld O → Fld G.A) (measurable_restrictDist _),
    inferInstance, ?_, ?_⟩
  · letI := hS.1
    obtain ⟨L, hL, hj⟩ := planeJoint hh hV hO hS G
    letI := hL
    simp only [readOnO G.A_U (le_top : O ≤ ⊤)]
    exact extendGiven (measurable_restrictDist G.A) hread L hj
  · intro U m hU hOU
    have hou : O ≤ U := fun _ hz => hOU.2 (subset_closure hz)
    have hv : exitWindow V U := ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.trans hou⟩
    have hJ : ExitPrescription p m V (exitJoint p m V U) :=
      Classical.epsilon_spec (((n22_1 p U m hp hU).1 V hv).1.exists)
    letI := hJ.1.1
    simp only [readOnO G.A_U hou]
    obtain ⟨G', he⟩ := extendSeam G hou
    obtain ⟨L, hL, hj⟩ := properJoint hh hU hv G' hJ
    letI := hL
    suffices aux : ∀ A : Window, A = G'.A →
        ∀ (K' : Kernel (Fld A) PlaneRay), IsMarkovKernel K' →
          Given (S.map (fun x => (x.1, restrictDist A x.2))) Prod.snd Prod.fst K' →
          Given (exitJoint p m V U) Prod.snd Prod.fst (fun T => K' (restrictDist A T)) from
      aux G.A he.symm K hK hread
    intro A ha K' hK' hr
    subst A
    letI := hK'
    exact extendGiven (measurable_restrictDist G'.A)
      (properRetained hh hp hS hF hU hv G' hJ hr) L hj

end IGBlueprint.Lib.N27_1.Q025.Marked
