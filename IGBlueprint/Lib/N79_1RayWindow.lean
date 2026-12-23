import IGBlueprint.Lib.N22_1LocalExistence
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteExitUnique
import IGBlueprint.Lib.CurveBorel

/-! A ray function of the field in `O` does not depend on the ambient window. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N79_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 N25_2

/-- The same seam collar inside a larger ambient window. -/
private def widen {O U : Window} {C : Set ℂ} (G : ExitSeamSetup O O C) (h : O ≤ U) :
    ExitSeamSetup U O C :=
  { G with
    WU := ⟨G.WU.1, G.WU.2.trans h⟩
    ψplateau := ⟨G.ψplateau.1, G.ψplateau.2.1, G.ψplateau.2.2.1.trans h, G.ψplateau.2.2.2⟩
    θplateau := ⟨G.θplateau.1, G.θplateau.2.1, G.θplateau.2.2.1.trans h, G.θplateau.2.2.2⟩ }

/-- A property of the ray and the local field which holds almost surely holds under their law. -/
private theorem ae_joint {U A : Window} {J : Measure (PlaneRay × Fld U)}
    [SigmaFinite (J.map (fun x => (x.1, restrictDist A x.2)))]
    (hc : ∀ᵐ x ∂J, x.1 ∈ planeCont) {q : PlaneRay × Fld A → Prop}
    (hq : ∀ᵐ x ∂J, q (x.1, restrictDist A x.2)) :
    ∀ᵐ y ∂J.map (fun x => (x.1, restrictDist A x.2)), q y := by
  let E (x : PlaneRay × Fld U) : PlaneCode × Fld U := (encodePlane x.1, x.2)
  let D (x : PlaneCode × Fld U) : PlaneRay × Fld U := (decodePlane x.1, x.2)
  let A₀ (x : PlaneRay × Fld U) : PlaneRay × Fld A := (x.1, restrictDist A x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A₀ := measurable_fst.prodMk ((measurable_restrictDist A).comp measurable_snd)
  have hBD : (J.map E).map D = J := by
    have hDE : D ∘ E =ᵐ[J] id := hc.mono fun x hx => by
      change (decodePlane (encodePlane x.1), x.2) = x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE, Measure.map_congr hDE, Measure.map_id]
  have hm : (J.map E).map (A₀ ∘ D) = J.map A₀ := by
    rw [← Measure.map_map hA hD, hBD]
  haveI : SigmaFinite ((J.map E).map (A₀ ∘ D)) := by
    rw [hm]; infer_instance
  have hc' : ∀ᵐ z ∂J.map E, ((A₀ ∘ D) z).1 ∈ planeCont :=
    ae_of_ae_map (p := fun x : PlaneRay × Fld U => x.1 ∈ planeCont) hD.aemeasurable
      (hBD.symm ▸ hc)
  have hq' : ∀ᵐ z ∂J.map E, q ((A₀ ∘ D) z) :=
    ae_of_ae_map (p := fun x : PlaneRay × Fld U => q (A₀ x)) hD.aemeasurable (hBD.symm ▸ hq)
  have h := ae_map_continuous_pair_sigmaFinite (hA.comp hD).aemeasurable hc' hq'
  rwa [hm] at h

/-- The exit law of a proper window and the law of the whole plane have the same null sets
for the ray and the field in the collar. -/
private theorem collar_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → PlaneField} (hh : IsNormalizedWPGFF h P) {p : Seed} {U V O : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hV : exitWindow V U) (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ S : Measure (PlaneRay × PlaneField), AbsoluteExitLaw p V S ∧
      S.map Prod.snd = (P.prod volume).map (model 1 h) ∧
      SigmaFinite (S.map (fun z => (z.1, restrictDist G.A z.2))) ∧
      J.map (fun z => (z.1, restrictDist G.A z.2)) ≪ S.map (fun z => (z.1, restrictDist G.A z.2)) ∧
      S.map (fun z => (z.1, restrictDist G.A z.2)) ≪ J.map (fun z => (z.1, restrictDist G.A z.2)) := by
  letI := hJ.1.1
  have hKne : (closure (points V)).Nonempty := ⟨0, subset_closure hV.1⟩
  obtain ⟨S, hS, hF, _, hR⟩ := reverse_absolute_exit_retained hh hU hV G hJ
  obtain ⟨d, hd, hR'⟩ : ∃ d : Fld G.A → ℝ≥0∞, Measurable d ∧
      (S.map (fun z => (z.1, restrictDist G.A z.2))).withDensity (d ∘ Prod.snd) =
        J.map (fun z => (z.1, restrictDist G.A z.2)) :=
    ⟨_, (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist _), hR⟩
  have hm : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  have hField : J.map Prod.snd = gffLaw U m := proper_field_marginal hm hU.1.2 hJ.1
  have hA₀ : Measurable (fun z : PlaneRay × Fld U => (z.1, restrictDist G.A z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hA₁ : Measurable (fun z : PlaneRay × PlaneField => (z.1, restrictDist G.A z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hWne : (points G.W).Nonempty := (G.A_nonempty hKne).mono G.A_W
  have hEq₁ := proper_equiv_ref hU.1.2 hU.2.2.2.2
    (fun z hz => G.WU.2 (subset_closure hz)) G.AW.1 G.AW.2 hWne
  have hEq₂ := unpinned_local_equiv G.Wbounded hWne G.AW hh.1
  change Equivalent ((gffLaw U m).map (restrictField G.A))
    ((gffLaw G.W (fun _ => 0)).map (restrictField G.A)) at hEq₁
  rw [show (restrictField (U := U) G.A) = restrictDist G.A from
      funext (restrictField_eq G.A_U),
    show (restrictField (U := G.W) G.A) = restrictDist G.A from
      funext (restrictField_eq G.A_W)] at hEq₁
  have hWQ : ((P.prod volume).map (model 1 h)).map (restrictDist G.A) ≪
      (gffLaw U m).map (restrictDist G.A) := hEq₂.1.trans hEq₁.2
  have hμW : (S.map (fun z => (z.1, restrictDist G.A z.2))).map Prod.snd =
      ((P.prod volume).map (model 1 h)).map (restrictDist G.A) := by
    rw [Measure.map_map measurable_snd hA₁, ← hF,
      Measure.map_map (measurable_restrictDist G.A) measurable_snd]
    rfl
  have hνQ : (J.map (fun z => (z.1, restrictDist G.A z.2))).map Prod.snd =
      (gffLaw U m).map (restrictDist G.A) := by
    rw [Measure.map_map measurable_snd hA₀, ← hField,
      Measure.map_map (measurable_restrictDist G.A) measurable_snd]
    rfl
  haveI : SigmaFinite (((P.prod volume).map (model 1 h)).map (restrictDist G.A)) :=
    sigmaFinite_local_unpinned hh.1.measurable (G.A_nonempty hKne)
  have hsf : SigmaFinite (S.map (fun z => (z.1, restrictDist G.A z.2))) := by
    apply SigmaFinite.of_map _ measurable_snd.aemeasurable
    rw [hμW]; infer_instance
  have hT : MeasurableSet {y : Fld G.A | d y = 0} := hd (measurableSet_singleton 0)
  have hQ0 : (gffLaw U m).map (restrictDist G.A) {y | d y = 0} = 0 := by
    rw [← hνQ, Measure.map_apply measurable_snd hT, ← hR',
      withDensity_apply _ (measurable_snd hT)]
    exact setLIntegral_eq_zero (measurable_snd hT) (fun z hz => hz)
  have hpos : ∀ᵐ y ∂((P.prod volume).map (model 1 h)).map (restrictDist G.A), d y ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hWQ hQ0
  have hpos' : ∀ᵐ z ∂S.map (fun z => (z.1, restrictDist G.A z.2)), (d ∘ Prod.snd) z ≠ 0 :=
    ae_of_ae_map (p := fun y => d y ≠ 0) measurable_snd.aemeasurable (hμW.symm ▸ hpos)
  refine ⟨S, hS, hF, hsf, ?_, ?_⟩
  · rw [← hR']
    exact withDensity_absolutelyContinuous _ _
  · rw [← hR']
    exact withDensity_absolutelyContinuous' (hd.comp measurable_snd).aemeasurable hpos'

/-- A function of the field in `O` which gives the exit path from `V` under one proper window
gives it under every proper window which contains `O` compactly. -/
theorem ray_window {p : Seed} (hp : p.good) {V O U U' : Window} {m m' : ℂ → ℝ}
    (hU : properData U m) (hU' : properData U' m') (hV : exitWindow V U)
    (hVO : insideCompactly V O) (hOU : insideCompactly O U) (hOU' : insideCompactly O U')
    (hG : ∀ A : Window, exitWindow A U → insideCompactly V A → ExitGraph p m V A U)
    {F : Fld O → Curve} (hF : Measurable F)
    (hlaw : ∀ᵐ x ∂exitJoint p m V U, F (restrictField O x.2) = x.1.exitPath V) :
    ∀ᵐ x ∂exitJoint p m' V U', F (restrictField O x.2) = x.1.exitPath V := by
  have hOsubU : O ≤ U := fun z hz => hOU.2 (subset_closure hz)
  have hOsubU' : O ≤ U' := fun z hz => hOU'.2 (subset_closure hz)
  have hV' : exitWindow V U' :=
    ⟨hV.1, hV.2.1, hVO.1, hVO.2.trans fun z hz => hOsubU' hz⟩
  have hJ : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec (exists_proper_exit p hp hU hV)
  have hJ' : ExitPrescription p m' V (exitJoint p m' V U') :=
    Classical.epsilon_spec (exists_proper_exit p hp hU' hV')
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  letI := hJ.1.1
  letI := hJ'.1.1
  obtain ⟨G₀⟩ := exists_exit_seam_setup (U := O) (O := O) (K := closure (points V))
    hV.2.2.1 ⟨0, subset_closure hV.1⟩ hVO.2 le_rfl
  let G := widen G₀ hOsubU
  let G' := widen G₀ hOsubU'
  let A := G.A
  have hKne : (closure (points V)).Nonempty := ⟨0, subset_closure hV.1⟩
  have hKA : closure (points V) ⊆ points A := G.KA
  have hAcon : IsConnected (points A) := by
    have hr : (0 : ℝ) < 7 * G.r := by have := G.pos; positivity
    have he : points A = (fun z : ℂ × ℂ => z.1 + z.2) ''
        (closure (points V) ×ˢ Metric.ball (0 : ℂ) (7 * G.r)) := by
      change Metric.thickening (7 * G.r) (closure (points V)) = _
      rw [← add_ball_zero, ← Set.image2_add, Set.image_prod]
    rw [he]
    exact (hV.2.1.closure.prod (Metric.isConnected_ball hr)).image _ continuous_add.continuousOn
  have hAU : insideCompactly A U :=
    ⟨G.AW.1, G.AW.2.trans (subset_closure.trans G.WU.2)⟩
  have hAO : A ≤ O := fun z hz => G₀.WU.2 (subset_closure (G.AW.2 (subset_closure hz)))
  obtain ⟨_, f, hfm, hf⟩ := hG A ⟨hKA (subset_closure hV.1), hAcon, hAU⟩ ⟨hV.2.2.1, hKA⟩
  have hred : Measurable (reduceField (U := A) p.r) := fun _ h => h
  have hrA : (restrictField (U := U) A) = restrictDist A := funext (restrictField_eq G.A_U)
  have hrA' : (restrictField (U := U') A) = restrictDist A := funext (restrictField_eq G'.A_U)
  -- The collar graph goes through the plane law.
  obtain ⟨S, hS, hSF, hSsf, hJS, hSJ⟩ := collar_law (p := p) hh hU hV G hJ
  obtain ⟨S', hS', hSF', _, hJS', _⟩ := collar_law (p := p) hh hU' hV' G' hJ'
  have hSS : S = S' := absolute_exit_unique hh.1 hp hV hS hS' hSF hSF'
  have h1 : ∀ᵐ x ∂exitJoint p m V U,
      f (reduceField p.r (restrictDist A x.2)) = x.1.exitPath V := by
    filter_upwards [hf] with x hx
    rwa [hrA] at hx
  have h2 := ae_joint (A := A) (exit_continuous hJ)
    (q := fun y => f (reduceField p.r y.2) = y.1.exitPath V) h1
  have h3 := hSJ.ae_le h2
  rw [hSS] at h3
  have h4 := hJS'.ae_le h3
  have hA₀ : Measurable (fun z : PlaneRay × Fld U' => (z.1, restrictDist A z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist A).comp measurable_snd)
  have h5 : ∀ᵐ x ∂exitJoint p m' V U',
      f (reduceField p.r (restrictDist A x.2)) = x.1.exitPath V :=
    ae_of_ae_map (p := fun y : PlaneRay × Fld A => f (reduceField p.r y.2) = y.1.exitPath V)
      hA₀.aemeasurable h4
  -- The function of the field in `O` agrees with the collar graph in every window.
  have hrO : (restrictField (U := U) O) = restrictDist O := funext (restrictField_eq hOsubU)
  have hrO' : (restrictField (U := U') O) = restrictDist O := funext (restrictField_eq hOsubU')
  have hrOA : ∀ k : Fld U, restrictDist A (restrictDist O k) = restrictDist A k :=
    fun k => N25_2.restrictDist_restrictDist hAO hOsubU k
  have hrOA' : ∀ k : Fld U', restrictDist A (restrictDist O k) = restrictDist A k :=
    fun k => N25_2.restrictDist_restrictDist hAO hOsubU' k
  let g (k : Fld O) : Curve := f (reduceField p.r (restrictDist A k))
  have hg : Measurable g := hfm.comp (hred.comp (measurable_restrictDist A))
  have hE : MeasurableSet {k : Fld O | F k = g k} := by
    have he : {k : Fld O | F k = g k} =
        (fun k => (F k, g k)) ⁻¹' Set.diagonal Curve := rfl
    rw [he]
    exact (hF.prodMk hg) measurableSet_diagonal
  have hmU : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  have hmU' : LocallyIntegrableOn m' (points U') :=
    (continuousOn_of_harmonic hU'.2.2.2.2).locallyIntegrableOn U'.isOpen.measurableSet
  have hField : (exitJoint p m V U).map Prod.snd = gffLaw U m :=
    proper_field_marginal hmU hU.1.2 hJ.1
  have hField' : (exitJoint p m' V U').map Prod.snd = gffLaw U' m' :=
    proper_field_marginal hmU' hU'.1.2 hJ'.1
  have h6 : ∀ᵐ k ∂(gffLaw U m).map (restrictDist O), F k = g k := by
    rw [← hField, Measure.map_map (measurable_restrictDist O) measurable_snd,
      ae_map_iff (f := restrictDist O ∘ Prod.snd)
        ((measurable_restrictDist O).comp measurable_snd).aemeasurable hE]
    filter_upwards [hlaw, h1] with x hx hy
    rw [hrO] at hx
    change F (restrictDist O x.2) = f (reduceField p.r (restrictDist A (restrictDist O x.2)))
    rw [hrOA, hx, hy]
  let W₂ : Window := U ⊓ U'
  have hOW : closure (points O) ⊆ points W₂ := fun z hz => ⟨hOU.2 hz, hOU'.2 hz⟩
  have hOne : (points O).Nonempty := ⟨0, hVO.2 (subset_closure hV.1)⟩
  have hW₂ne : (points W₂).Nonempty := hOne.mono (subset_closure.trans hOW)
  have hEqU := proper_equiv_ref (V := O) (W := W₂) hU.1.2 hU.2.2.2.2 inf_le_left hOU.1 hOW hW₂ne
  have hEqU' := proper_equiv_ref (V := O) (W := W₂) hU'.1.2 hU'.2.2.2.2 inf_le_right hOU'.1 hOW
    hW₂ne
  rw [hrO] at hEqU
  rw [hrO'] at hEqU'
  have h7 : ∀ᵐ k ∂(gffLaw U' m').map (restrictDist O), F k = g k :=
    (hEqU'.1.trans hEqU.2).ae_le h6
  have h8 : ∀ᵐ x ∂exitJoint p m' V U', F (restrictDist O x.2) = g (restrictDist O x.2) := by
    have h9 := ae_of_ae_map (measurable_restrictDist O).aemeasurable h7
    rw [← hField'] at h9
    exact ae_of_ae_map measurable_snd.aemeasurable h9
  filter_upwards [h8, h5] with x hx hy
  rw [hrO', hx]
  change f (reduceField p.r (restrictDist A (restrictDist O x.2))) = x.1.exitPath V
  rw [hrOA']
  exact hy

end IGBlueprint.Lib.N79_1
