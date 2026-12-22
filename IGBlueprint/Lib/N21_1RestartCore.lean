import IGBlueprint.Lib.N21_1RestartCoreTest
import IGBlueprint.Lib.N21_1RestartCoreChar

/-!
# Node 21.1, Fact 7

`main`: `RestartMean q b C → RestartCore q b C`. At a record stop before the lifetime the recharted
field is the transport of `h - M τ` plus the harmonic mean of the word at the cut
(`rechart_split`). Given the path, `h` is Gaussian around the terminal mean `N` for all tests at once
(`exists_condChar`), in particular at the pushed test. The variance is moved by `termCov_sew`, and
the hypothesis `RestartMean` turns the transport of `M τ - N` into the restarted integral.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1RestartCore

open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts
open IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.RMk (Rec)
open InteractingSLE.Sec2.Assembly (PCode enc)

/-- The transport to the new disk, read from the coded driver and the time. -/
def sewRead (p : (PCode × ℝ≥0) × DiskField) : DiskField :=
  pullAdd dWin (radialInv (decodeAngle p.1.1) p.1.2) (fun _ => 0) p.2

theorem sewRead_eq {r : Radial} (hc : Continuous r.W) (s : ℝ≥0) (u : DiskField) :
    sewRead ((enc r.W, s), u) = pullAdd dWin (r.inv s) (fun _ => 0) u := by
  unfold sewRead
  rw [decodeAngle_enc hc]
  rfl

theorem measurable_sewRead : Measurable sewRead := by
  have hW (p : PCode × ℝ≥0) := contW (continuous_decodeAngle p.1) p.2
  have hbij (p : PCode × ℝ≥0) := RadGen.bijOn_radialInv (hW p)
  refine IGBlueprint.Lib.N4_6FieldRandom.measurable_pullAdd_family (U := dWin) (V := dWin)
    (F := fun p : PCode × ℝ≥0 => radialInv (decodeAngle p.1) p.2)
    (G := fun p z => diskMapRead (p.1, p.2, z)) (b := fun _ _ => 0)
    (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun p => continuousOn_const) (fun p z hz => ?_)
    (fun z => ?_) (fun z => ?_) measurable_const
  · rw [points_diskWin]; exact radialInv_differentiableOn (hW p)
  · rw [points_diskWin]; exact (hbij p).injOn
  · rw [points_diskWin]; exact fun z hz => radialDomain_subset_D ((hbij p).mapsTo hz)
  · rw [points_diskWin] at hz
    unfold diskMapRead
    rw [ite_eq_left (show radialInv (decodeAngle p.1) p.2 z ∈ radialDomain (decodeAngle p.1) p.2 from
      (hbij p).mapsTo hz)]
    exact (RadGen.invOn_radial (hW p)).1 hz
  · have e : {p : PCode × ℝ≥0 | z ∈ radialInv (decodeAngle p.1) p.2 '' points dWin} =
        (fun p : PCode × ℝ≥0 => ((p.1, p.2, z) : DiskFlowInput)) ⁻¹'
          {p : DiskFlowInput | p.2.2 ∈ radialDomain (decodeAngle p.1) p.2.1} := by
      ext p
      rw [mem_ofPred_eq, points_diskWin, (hbij p).image_eq]
      rfl
    rw [e]
    exact measurableSet_diskSurvives.preimage
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  · exact measurable_diskMapRead.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

theorem measurable_sub_fld : Measurable fun p : DiskField × DiskField => p.1 - p.2 :=
  LQGMetric.measurable_distOn_iff.2 fun φ =>
    ((LQGMetric.measurable_distOn_apply φ).comp measurable_fst).sub
      ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)

theorem measurable_add_fld₂ : Measurable fun p : DiskField × DiskField => p.1 + p.2 :=
  LQGMetric.measurable_distOn_iff.2 fun φ =>
    ((LQGMetric.measurable_distOn_apply φ).comp measurable_fst).add
      ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)

theorem measurable_harmonicFld (q C : ℝ) :
    Measurable fun a : CircleWord => regular dWin (a.harmonic q C) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h : Measurable fun a : CircleWord => ∫ z, a.harmonic q C z * φ z :=
    ((measurable_wordHarmonic q C).mul
      (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have e : (fun a : CircleWord => regular dWin (a.harmonic q C) φ) =
      fun a => ∫ z, a.harmonic q C z * φ z :=
    funext fun a => IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C) φ
  exact e ▸ h

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  rw [cis_eq, cis_eq, cis_eq, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem cis_mul_charGaussian (x m v : ℝ) : cis x * charGaussian m v = charGaussian (x + m) v := by
  unfold charGaussian
  rw [cis_eq, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The conditional character of the transported field, for one good path. -/
theorem char_sew {k : ℕ} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (hg : radialValidityEvent k r) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < r.life) {κ : Measure DiskField} {n : DiskField}
    (hκ : ∀ φ : DiskTest, ∫ u, cis (u φ) ∂κ = charGaussian (n φ) (termCov r φ))
    (m : DiskField) (φ : DiskTest) (c : ℝ) :
    ∫ u, cis (pullAdd dWin (r.inv s) (fun _ => 0) (u - m) φ + c) ∂κ =
      charGaussian (c - pullAdd dWin (r.inv s) (fun _ => 0) (m - n) φ) (termCov (r.rest s) φ) := by
  obtain ⟨Ψ, hsupp, he, hi, hG⟩ := exists_sewTest hc.1 s φ
  have hz (u : DiskField) : pullAdd dWin (r.inv s) (fun _ => 0) u φ = u Ψ := by
    rw [he _ continuousOn_const]
    simp only [zero_mul, integral_zero, add_zero]
  have hsub (u v : DiskField) : (u - v) Ψ = u Ψ - v Ψ := rfl
  have e (u : DiskField) : cis (pullAdd dWin (r.inv s) (fun _ => 0) (u - m) φ + c) =
      cis (c - m Ψ) * cis (u Ψ) := by
    rw [hz, hsub, ← cis_add]
    congr 1; ring
  simp_rw [e]
  rw [integral_const_mul, hκ, cis_mul_charGaussian, hz, hsub, termCov_sew hc hg hs hsupp hi hG]
  congr 1; ring

/-- **Fact 7 of node 21.1.** -/
theorem main (q b C : ℝ) (hq : 0 < q) : RestartMean q b C → RestartCore q b C := by
  intro hRM a ha hk P hP M hM hS N hN τ hτ ν R h
  set ρ := radial q (b/Real.sqrt q) a with hρ
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_radial hq ha
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure hq ha
  obtain ⟨κ, hκ, hPκ, hchar⟩ := exists_condChar hq ha hP hN
  rw [← hρ] at hPκ hchar
  -- a Borel version of the stop
  let τ' := hτ.1.mk τ
  have hτ'm : Measurable τ' := hτ.1.measurable_mk
  have hττ : ∀ᵐ r ∂ρ, τ r = τ' r := hτ.1.ae_eq_mk
  let s : Set Radial := {r | (τ r : ℝ≥0∞) < r.life}
  let s' : Set Radial := {r | (τ' r : ℝ≥0∞) < r.life}
  have hs' : MeasurableSet s' := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hτ'm)
    IGBlueprint.Lib.OneUnique.measurable_life
  have hss : s =ᵐ[ρ] s' := by
    filter_upwards [hττ] with r hr
    change ((τ r : ℝ≥0∞) < r.life) = ((τ' r : ℝ≥0∞) < r.life)
    rw [hr]
  have hsn : NullMeasurableSet s ρ := hs'.nullMeasurableSet.congr hss.symm
  have hRs : R = ρ.restrict s' := Measure.restrict_congr_set hss
  have hνR : ν.map Prod.fst = R := map_fst_restrict hP.1 hsn
  have hfst : AEMeasurable (Prod.fst : DiskPair → Radial) ν := measurable_fst.aemeasurable
  have hνs : ν = P.restrict (Prod.fst ⁻¹' s') := by
    refine Measure.restrict_congr_set ?_
    have h₁ : ∀ᵐ r ∂P.map Prod.fst, (r ∈ s) = (r ∈ s') := hP.1.symm ▸ hss
    exact (ae_of_ae_map measurable_fst.aemeasurable h₁).mono fun x hx => hx
  -- the good paths
  have hgood : ∀ᵐ r ∂R, (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧
      radialValidityEvent a.data.length r ∧ (τ r : ℝ≥0∞) < r.life ∧ τ r = τ' r ∧
      Represents (M r (τ r)) (r.dom (τ r)) (r.survivorMean a q b C (τ r)) := by
    filter_upwards [ae_restrict_of_ae (ae_cont_termRead (μ := b/Real.sqrt q) hq ha 0),
      ae_restrict_of_ae (ae_radialValidityEvent (μ := b/Real.sqrt q) hq ha), ae_restrict_mem₀ hsn,
      ae_restrict_of_ae hττ, ae_restrict_of_ae hS] with r h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁.1, h₂, h₃, h₄, (h₅ _ h₃).1⟩
  -- the harmonic mean at the cut
  let H (r : Radial) : DiskField := regular dWin ((r.atCut a (τ r)).harmonic q C)
  have hH : AEMeasurable H R := (measurable_harmonicFld q C).comp_aemeasurable
    (radialMarkov_given_all hq ha τ hτ).1.snd.snd
  let H' := hH.mk H
  have hH'm : Measurable H' := hH.measurable_mk
  have hHH : ∀ᵐ r ∂R, H' r = H r := hH.ae_eq_mk.symm
  -- a Borel version of the recharted field
  let T (x : DiskPair) : DiskField :=
    sewRead ((enc x.1.W, τ' x.1), x.2 - M x.1 (τ' x.1)) + H' x.1
  have henc : Measurable fun r : Radial => enc r.W := measurable_encodeRadial.fst
  have hMm : Measurable fun r : Radial => M r (τ' r) := hM.1.comp (measurable_id.prodMk hτ'm)
  have hTm : Measurable T := measurable_add_fld₂.comp ((measurable_sewRead.comp
    (((henc.prodMk hτ'm).comp measurable_fst).prodMk
      (measurable_sub_fld.comp (measurable_snd.prodMk (hMm.comp measurable_fst))))).prodMk
    (hH'm.comp measurable_fst))
  have hTr : ∀ᵐ r ∂R, ∀ u : DiskField, r.rechart (a.strength q) (chi q) b (τ r) u = T (r, u) := by
    filter_upwards [hgood, hHH] with r hr hrH
    intro u
    rw [rechart_split hr.1.1 a q b C (τ r) hr.2.2.2.2 u]
    change _ = sewRead ((enc r.W, τ' r), u - M r (τ' r)) + H' r
    rw [sewRead_eq hr.1.1, ← hr.2.2.2.1, hrH]
  have hTν : h =ᵐ[ν] T := by
    have h₁ := ae_of_ae_map hfst (hνR.symm ▸ hTr)
    exact h₁.mono fun x hx => hx x.2
  refine ⟨hTm.aemeasurable.congr hTν.symm, fun φ J hJ S hSm => ?_⟩
  have hRMφ := hRM a ha hk M hM N hN τ hτ φ J hJ
  -- the inner character
  have hin : ∀ᵐ r ∂R, ∫ u, cis (T (r, u) φ) ∂κ r = charGaussian
      (against ((r.atCut a (τ r)).harmonic q C) φ - J (r.record a (τ r), r.rest (τ r)))
      (termCov (r.rest (τ r)) φ) := by
    have hcR : ∀ᵐ r ∂R, ∀ φ : DiskTest,
        ∫ u, cis (u φ) ∂κ r = charGaussian (N r φ) (termCov r φ) := ae_restrict_of_ae hchar
    filter_upwards [hgood, hHH, hRMφ, hcR] with r hr hrH hrJ hrc
    have e (u : DiskField) : T (r, u) φ =
        pullAdd dWin (r.inv (τ r)) (fun _ => 0) (u - M r (τ r)) φ +
          against ((r.atCut a (τ r)).harmonic q C) φ := by
      have h₁ : T (r, u) = pullAdd dWin (r.inv (τ r)) (fun _ => 0) (u - M r (τ r)) + H r := by
        change sewRead ((enc r.W, τ' r), u - M r (τ' r)) + H' r = _
        rw [sewRead_eq hr.1.1, ← hr.2.2.2.1, hrH]
      have h₂ : H r φ = against ((r.atCut a (τ r)).harmonic q C) φ :=
        IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic _ q C) φ
      rw [h₁, ← h₂]
      rfl
    simp_rw [e]
    rw [char_sew hr.1 hr.2.1 hr.2.2.1 hrc, hrJ]
  have hcm : Measurable fun x : DiskPair => cis (T x φ) := (measurable_cis_apply φ).comp hTm
  have hci : Integrable (fun x : DiskPair => cis (T x φ)) (ρ ⊗ₘ κ) :=
    (integrable_const (1 : ℝ)).mono' hcm.aestronglyMeasurable (ae_of_all _ fun x => (norm_cis _).le)
  calc ∫ x in Prod.fst ⁻¹' S, cis (h x φ) ∂ν
      = ∫ x in Prod.fst ⁻¹' S, cis (T x φ) ∂ν :=
        integral_congr_ae (ae_restrict_of_ae (hTν.mono fun x hx => by simp only [hx]))
    _ = ∫ x in (S ∩ s') ×ˢ univ, cis (T x φ) ∂(ρ ⊗ₘ κ) := by
        rw [hνs, Measure.restrict_restrict (measurable_fst hSm), ← preimage_inter, ← prod_univ, hPκ]
    _ = ∫ r in S ∩ s', ∫ u, cis (T (r, u) φ) ∂κ r ∂ρ := by
        rw [Measure.setIntegral_compProd (hSm.inter hs') .univ hci.integrableOn]
        simp only [Measure.restrict_univ]
    _ = ∫ r in S, ∫ u, cis (T (r, u) φ) ∂κ r ∂R := by
        rw [hRs, Measure.restrict_restrict hSm]
    _ = _ := integral_congr_ae (ae_restrict_of_ae hin)

end IGBlueprint.Lib.N21_1RestartCore
