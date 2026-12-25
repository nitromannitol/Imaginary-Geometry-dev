import IGBlueprint.Lib.PrintedP16ExhaustDefs
import IGBlueprint.Lib.PrintedP1Exhaust
import IGBlueprint.Lib.PrintedIV1_1UniqueMember
import IGBlueprint.Lib.PrintedP2dCurve

/-!
# Theorem 1.6 in a proper domain, up to the first hit of the boundary

The three statements of `PrintedP16ExhaustDefs` are the statements for flow lines, read for the
counter seed in the domain seen from the start, for the field with the opposite sign.

Each of the three asks that the domain `U` be Greenian.  At a general time `σ` before the
boundary the conditional law is given on the σ-algebra `readSigma J F`, read from the time and the
stopped line, and the mean is known to it.  No form of it as a mixture given the path alone is
stated or proved for such a `σ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N22_1 (liftRay)

namespace CounterExhaust

theorem measurable_neg_field (U : Window) : Measurable fun f : Fld U => -f := by
  rw [IGBlueprint.Lib.N25_2.measurable_fld_iff]
  intro φ
  exact (IGBlueprint.Lib.N25_2.measurable_eval φ).neg

def negField (U : Window) : Fld U ≃ᵐ Fld U where
  toFun f := -f
  invFun f := -f
  left_inv f := neg_neg f
  right_inv f := neg_neg f
  measurable_toFun := measurable_neg_field U
  measurable_invFun := measurable_neg_field U

theorem gff_neg {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fld U} {m : ℂ → ℝ} (hG : GFF P h (fun w => -m w)) : GFF P (fun ω => -h ω) m := by
  obtain ⟨hP, hh, hZ⟩ := hG
  have e : (fun (φ : Test U) ω => (-h ω) φ - ∫ w, m w * φ w) =
      fun φ ω => -(h ω φ - ∫ w, -m w * φ w) := by
    funext φ ω
    have e1 : (-h ω) φ = -(h ω φ) := rfl
    have e2 : ∫ w, -m w * φ w = -∫ w, m w * φ w := by
      simp only [neg_mul, integral_neg]
    rw [e1, e2]; ring
  refine ⟨hP, (measurable_neg_field U).comp hh, ?_⟩
  rw [e]
  refine ⟨fun φ => (hZ.measurable φ).neg, ?_, fun φ => ?_, fun φ ψ => ?_⟩
  · have h1 := hZ.gaussian.smul (fun _ => (-1 : ℝ))
    simpa only [neg_smul, one_smul] using h1
  · rw [integral_neg, hZ.centered, neg_zero]
  · rw [ProbabilityTheory.covariance_fun_neg_left, ProbabilityTheory.covariance_fun_neg_right,
      neg_neg]
    exact hZ.covariance_eq φ ψ

theorem counter_good {K α β : ℝ} (hK : 4 < K) (ha : α < chi K) :
    (Seed.counter K α β).good := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (by linarith)
  have h1 : chi K * Real.sqrt K = 2 - K / 2 := by
    change (2 / Real.sqrt K - Real.sqrt K / 2) * Real.sqrt K = _
    rw [sub_mul, div_mul_cancel₀ _ hs.ne', div_mul_eq_mul_div, hsq]
  have h2 : α * Real.sqrt K < 2 - K / 2 := h1 ▸ mul_lt_mul_of_pos_right ha hs
  have h3 : fullTurn * α / lam K = 2 * (α * Real.sqrt K) := by
    change 2 * Real.pi * α / (Real.pi / Real.sqrt K) = _
    field_simp
  refine ⟨show 0 < K by linarith, show -2 < 2 - K - fullTurn * α / lam K from ?_⟩
  rw [h3]
  linarith

theorem properData_seen {U : Window} {m : ℂ → ℝ} {z : ℂ} (hG : Greenian U) (hU : U ≠ ⊤)
    (hc : IsConnected (points U)) (hm : Harmonic (points U) m) (hz : z ∈ points U) :
    properData (around U z) (fun w => -m (w + z)) := by
  have hmn : Harmonic (points U) (fun w => -m w) := fun w hw => (hm w hw).neg
  have h := IGBlueprint.Lib.N30_2Around.properData_around (m := fun w => -m w) (z := z) 0
    hG hU hc hmn hz
  simpa only [add_zero] using h

theorem exhausts_seen {p : Seed} (hp : p.good) {D : Window} {m : ℂ → ℝ} (hD : properData D m) :
    Exhausts D (exhauster D) := by
  obtain ⟨-, hexh, -, -⟩ := n22_1 p D m hp hD
  exact Classical.epsilon_spec hexh

/-! ### The change of variables -/

/-- The path as it is, and the field with the opposite sign read from `z`. -/
def seenEquiv (U : Window) (z : ℂ) : (Ray × Fld U) ≃ᵐ MaxPair (around U z) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ray) (negField U)).trans (pairFrom U z).symm

theorem counterSeen_eq (U : Window) (z : ℂ) (J : Measure (Ray × Fld U)) :
    counterSeen U z J = J.map (seenEquiv U z) := by
  have h1 : Measurable (seenFromIn U z) := by
    rw [← coe_pairFrom_symm]; exact (pairFrom U z).symm.measurable
  have h2 : Measurable (flipIn U) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ray) (negField U)).measurable
  unfold counterSeen
  rw [Measure.map_map h1 h2]
  rfl

theorem moveField_neg (U : Window) (z : ℂ) (g : Fld U) :
    moveField (around U z) z 0 (-g) = -moveField (around U z) z 0 g := by
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  change moveField (around U z) z 0 (-g) φ = -(moveField (around U z) z 0 g φ)
  rw [IGBlueprint.Lib.N28_2Fin.moveField_apply IGBlueprint.Lib.N28_2Fin.around_maps,
    IGBlueprint.Lib.N28_2Fin.moveField_apply IGBlueprint.Lib.N28_2Fin.around_maps]
  change -(g _) + 0 * _ = -(g _ + 0 * _)
  ring

theorem seenEquiv_field (U : Window) (z : ℂ) (x : Ray × Fld U) :
    moveField (around U z) z 0 x.2 = -(seenEquiv U z x).2 := by
  change _ = -moveField (around U z) z 0 (-x.2)
  rw [moveField_neg, neg_neg]

/-! ### Conditioning under a change of variables -/

theorem readSigma_le {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] (P : Measure Ω)
    (F : Ω → H) : readSigma P F ≤ mΩ :=
  MeasurableSpace.generateFrom_le fun _ h => h.1

theorem readSigma_comp {Ω Ω' H : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace H] (P : Measure Ω) (e : Ω ≃ᵐ Ω') (F : Ω' → H) :
    readSigma P (fun x => F (e x)) = (readSigma (P.map e) F).comap e := by
  unfold readSigma
  rw [MeasurableSpace.comap_generateFrom]
  congr 1
  ext A
  constructor
  · rintro ⟨hA, B, ⟨C, hC, rfl⟩, hAB⟩
    refine ⟨e.symm ⁻¹' A, ⟨e.symm.measurable hA, F ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩, by ext; simp⟩
    refine e.measurableEmbedding.ae_map_iff.2 ?_
    filter_upwards [hAB] with x hx
    simpa using hx
  · rintro ⟨A', ⟨hA', B', ⟨C, hC, rfl⟩, h⟩, rfl⟩
    exact ⟨e.measurable hA', (fun x => F (e x)) ⁻¹' C, ⟨C, hC, rfl⟩,
      e.measurableEmbedding.ae_map_iff.1 h⟩

/-- The field given the path, carried back through the change of variables. -/
theorem green_back {H : Type} [MeasurableSpace H] {U : Window} {z : ℂ} (J : Measure (Ray × Fld U))
    [IsFiniteMeasure J] (F : MaxPair (around U z) → H) (M : MaxPair (around U z) → Fld (around U z))
    (A : MaxPair (around U z) → Set ℂ)
    (h : GreenGiven (J.map (seenEquiv U z)) (readSigma (J.map (seenEquiv U z)) F) Prod.snd M A) :
    GreenGiven J (readSigma J fun x => F (seenEquiv U z x))
      (fun x => moveField (around U z) z 0 x.2) (fun x => -M (seenEquiv U z x))
      (fun x => A (seenEquiv U z x)) := by
  obtain ⟨hM, hK, hcond⟩ := h
  set e := seenEquiv U z with he
  unfold GreenGiven
  rw [readSigma_comp J e F]
  refine ⟨(measurable_neg_field (around U z)).comp_aemeasurable
    (hM.comp_measurable e.measurable), fun B hB => ?_, fun φ => ?_⟩
  · exact known_comap_comp e.measurable.aemeasurable
      (hK _ (measurable_neg_field (around U z) hB))
  · have hint : Integrable (fun y : MaxPair (around U z) => cis (y.2 (-φ))) (J.map e) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y =>
        (IGBlueprint.Lib.N21_2Fin.norm_cis _).le)
      exact ((by unfold cis; fun_prop : Measurable cis).comp
        ((IGBlueprint.Lib.N25_2.measurable_eval (-φ)).comp measurable_snd)).aestronglyMeasurable
    have h1 := condExp_comap_comp (P := J) (f := e) e.measurable (readSigma_le (J.map e) F) hint
    have h2 := ae_of_ae_map e.measurable.aemeasurable (hcond (-φ))
    have e1 : (fun x : Ray × Fld U => cis (moveField (around U z) z 0 x.2 φ)) =
        (fun y : MaxPair (around U z) => cis (y.2 (-φ))) ∘ e := by
      funext x
      change cis (moveField (around U z) z 0 x.2 φ) = cis ((e x).2 (-φ))
      rw [seenEquiv_field U z x, map_neg]
      rfl
    rw [e1]
    filter_upwards [h1, h2] with x a b
    rw [a]
    change (J.map e)[fun y => cis (y.2 (-φ))|readSigma (J.map e) F] (e x) = _
    rw [b]
    have e2 : M (e x) (-φ) = (-M (e x)) φ := by
      rw [map_neg]; rfl
    have e3 : (⇑(-φ) : ℂ → ℝ) = -⇑φ := rfl
    rw [e2, e3, IGBlueprint.Lib.N21_2Fin.greenCov_neg]

/-! ### Regularity of the lifted stopped path -/

theorem trace_stop (e : PlaneRay) (t : ℝ) (n : ℤ) :
    (liftRay (e.noLift t) n).trace t = e.trace t := by
  have h : (liftRay (e.noLift t) n).η = e.η ∘ min t := rfl
  unfold PlaneRay.trace
  rw [h]
  congr 1
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨min t s, min_le_left t s, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, congrArg e.η (min_eq_right (mem_Iic.1 hs))⟩

end CounterExhaust

open CounterExhaust

theorem counter_member : CounterMemberStmt := by
  intro K α β hK ha U m z hG hU hc hm hz J hJ
  obtain ⟨hflip, hseen, hmax⟩ := hJ
  have hp : (Seed.counter K α β).good := counter_good hK ha
  have hD := properData_seen hG hU hc hm hz
  have hE := exhausts_seen hp hD
  refine ⟨hflip, hseen, hmax.1, hmax.2.1, fun i => ?_⟩
  have h := printed_member _ hp _ _ hD _ (hE.1 i).1
  rw [← (hmax.2.2 i).2] at h
  exact h

theorem counter_whole : CounterWholeStmt := by
  intro K α β hK ha U m z hG hU hc hm hz W hW
  set p := Seed.counter K α β with hpdef
  set D := around U z with hDdef
  set m' := fun w => -m (w + z) with hm'def
  have hp : p.good := counter_good hK ha
  have hD : properData D m' := properData_seen hG hU hc hm hz
  obtain ⟨hex, huni⟩ := Exhaust.printed_maximal p hp D m' hD W hW
  constructor
  · obtain ⟨J0, hJ0⟩ := hex
    have hprob : IsProbabilityMeasure J0 := hJ0.1
    set I := J0.map (pairFrom U z) with hI
    have hIprob : IsProbabilityMeasure I :=
      (Measure.isProbabilityMeasure_map_iff (pairFrom U z).measurable.aemeasurable).2 hprob
    set F : (Ray × Fld U) ≃ᵐ (Ray × Fld U) :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ray) (negField U) with hF
    set J := I.map F with hJ
    have hJprob : IsProbabilityMeasure J :=
      (Measure.isProbabilityMeasure_map_iff F.measurable.aemeasurable).2 hIprob
    have hback : J.map (seenEquiv U z) = J0 := by
      have hc1 : ⇑(seenEquiv U z) ∘ ⇑F ∘ ⇑(pairFrom U z) = id := by
        funext y
        have h1 : F (F (pairFrom U z y)) = pairFrom U z y :=
          Prod.ext rfl (neg_neg (pairFrom U z y).2)
        change (pairFrom U z).symm (F (F (pairFrom U z y))) = y
        rw [h1]
        exact (pairFrom U z).symm_apply_apply y
      rw [hJ, hI, Measure.map_map F.measurable (pairFrom U z).measurable,
        Measure.map_map (seenEquiv U z).measurable (F.measurable.comp (pairFrom U z).measurable),
        hc1, Measure.map_id]
    have hmc : ContinuousOn m (points U) := fun w hw =>
      (hm w hw).1.continuousAt.continuousWithinAt
    have hml : LocallyIntegrableOn m (points U) := hmc.locallyIntegrableOn U.isOpen.measurableSet
    have hGI : GFF I Prod.snd (fun w => -m w) := by
      have hm'l : LocallyIntegrableOn m' (points D) :=
        IGBlueprint.Lib.N22_1Fin.locallyIntegrableOn_of_proper hD
      have hV := (hJ0.2.2 0).1
      have hpm : Measurable fun x : MaxPair D => (x.1 0, x.2) :=
        ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
      have hsnd : (J0.map fun x => (x.1 0, x.2)).map Prod.snd = J0.map Prod.snd := by
        rw [Measure.map_map measurable_snd hpm]
        rfl
      have h0 : J0.map Prod.snd = gffLaw D m' := by
        rw [← hsnd]
        exact IGBlueprint.Lib.N27_4.link_gff_law hD.1.2 hm'l hV
      have h1 : (gffLaw U (fun w => -m w)).map (moveField D z 0) = gffLaw D m' := by
        have h := IGBlueprint.Lib.N28_2Fin.moveField_law (z := z) (c := 0) (m := fun w => -m w)
          hG hmc.neg
        simpa only [add_zero] using h
      have h2 : I.map Prod.snd = gffLaw U (fun w => -m w) := by
        have e : I.map Prod.snd = (J0.map Prod.snd).map (fieldFrom U z) := by
          rw [hI, Measure.map_map measurable_snd (pairFrom U z).measurable,
            Measure.map_map (fieldFrom U z).measurable measurable_snd]
          rfl
        rw [e, h0, ← h1]
        exact (fieldFrom U z).map_map_symm
      refine IGBlueprint.Lib.N22_1Fin.gff_map hml.neg
        (IGBlueprint.Lib.N25_2.gff_gffLaw hG.2 hml.neg) hIprob measurable_snd ?_
      rw [h2, Measure.map_id]
    have hGJ : GFF J Prod.snd m := by
      refine IGBlueprint.Lib.N22_1Fin.gff_map hml (gff_neg hGI) hJprob measurable_snd ?_
      rw [hJ, Measure.map_map measurable_snd F.measurable]
      rfl
    have hflipm : AEMeasurable (flipIn U) J := F.measurable.aemeasurable
    have hseenm : AEMeasurable (seenFromIn U z) (J.map (flipIn U)) := by
      rw [← coe_pairFrom_symm]; exact (pairFrom U z).symm.measurable.aemeasurable
    refine ⟨J, ⟨hflipm, hseenm, ?_⟩, hGJ⟩
    rw [counterSeen_eq, hback]
    exact hJ0
  · intro J J' hJ hJ'
    have h := huni _ _ hJ.2.2 hJ'.2.2
    dsimp only at h ⊢
    rw [counterSeen_eq, counterSeen_eq] at h
    obtain ⟨hq, hq', heq⟩ := h
    set e := seenEquiv U z with he
    set q0 := fun x : MaxPair (around U z) =>
      ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2) with hq0
    set T := fun a : Ray × Fld (around U z) => (a.1, fieldFrom U z (-a.2)) with hT
    have hTm : Measurable T := measurable_fst.prodMk
      ((fieldFrom U z).measurable.comp ((measurable_neg_field _).comp measurable_snd))
    have hfun : (fun x : Ray × Fld U => ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2))
        = T ∘ (q0 ∘ e) := by
      funext x
      refine Prod.ext rfl ?_
      change x.2 = fieldFrom U z (-(e x).2)
      rw [← seenEquiv_field U z x]
      exact ((fieldFrom U z).apply_symm_apply x.2).symm
    have key : ∀ Q : Measure (Ray × Fld U), AEMeasurable q0 (Q.map e) →
        AEMeasurable (T ∘ (q0 ∘ e)) Q ∧ Q.map (T ∘ (q0 ∘ e)) = ((Q.map e).map q0).map T := by
      intro Q hQ
      have h1 : AEMeasurable (q0 ∘ e) Q := hQ.comp_measurable e.measurable
      refine ⟨hTm.comp_aemeasurable h1, ?_⟩
      rw [hQ.map_map_of_aemeasurable e.measurable.aemeasurable,
        hTm.aemeasurable.map_map_of_aemeasurable h1]
    rw [hfun]
    refine ⟨(key J hq).1, (key J' hq').1, ?_⟩
    rw [(key J hq).2, (key J' hq').2, heq]

theorem counter_stop : CounterStopStmt := by
  intro K α β hK ha U m z hG hU hc hm hz W hW J hJ σ hσ
  set p := Seed.counter K α β with hpdef
  set D := around U z with hDdef
  set m' := fun w => -m (w + z) with hm'def
  have hp : p.good := counter_good hK ha
  have hD : properData D m' := properData_seen hG hU hc hm hz
  obtain ⟨-, -, hmax⟩ := hJ
  rw [counterSeen_eq] at hmax hσ
  set e := seenEquiv U z with he
  have hJp : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).1 hmax.1
  obtain ⟨F0, M0, hF0, hae, hGG⟩ := Exhaust.printed_stop p hp D m' hD W hW _ hmax σ hσ
  refine ⟨fun x => F0 (e x), fun x => M0 (e x), hF0.comp_measurable e.measurable, ?_,
    green_back J F0 M0 (fun y => points D \ (F0 y).2.trace (σ y.1)) hGG⟩
  have hae' := ae_of_ae_map e.measurable.aemeasurable hae
  have hbb := ae_of_ae_map e.measurable.aemeasurable hσ.2
  have hadm : ∀ i, ∀ᵐ x ∂J, IGBlueprint.Lib.N22_1Fin.Adm p (W i) (x.1 i) := by
    intro i
    have hpm : Measurable fun y : MaxPair D => (y.1 i, y.2) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    have h1 := (hmax.2.2 i).2.1
    have h2 := ae_of_ae_map hpm.aemeasurable h1
    exact ae_of_ae_map e.measurable.aemeasurable h2
  filter_upwards [hae', hbb, ae_all_iff.2 hadm] with x h1 h2 h3
  obtain ⟨hσx, hlift, hgr⟩ := h1
  refine ⟨hσx, hlift, hgr, ?_⟩
  obtain ⟨i, hi⟩ := h2
  obtain ⟨n, hn⟩ := hlift i hi
  change (F0 (e x)).2 = liftRay ((x.1 i).noLift (σ x.1)) n at hn
  have hg : (x.1 i).geometricTo (σ x.1) :=
    IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono (h3 i).2.1.1 (le_of_lt hi)
  have hFg : (F0 (e x)).2.geometricTo (σ x.1) := by
    rw [hn]
    exact IGBlueprint.Lib.N22_1.liftRay_geometric (IGBlueprint.Lib.N26_1.geometricTo_noLift hg) n
  have htr : (F0 (e x)).2.trace (σ x.1) ⊆ points D := by
    rw [hn, trace_stop]
    have h0 : (0 : ℂ) ∈ points (W i) := (hW.1 i).1.1
    exact (trace_sub_closure (h3 i) h0 (le_of_lt hi)).trans (hW.1 i).1.2.2.2
  exact curve_values_of_grounded p _ _ hFg hD.1 htr m' hD.2.2.2.2 _ hgr

end IGBlueprint.PrintedIV
