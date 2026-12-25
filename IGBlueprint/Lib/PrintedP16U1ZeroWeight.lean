import IGBlueprint.Lib.PrintedP16U1Assembly
import IGBlueprint.Lib.N21_3Markless
import IGBlueprint.Lib.N21_3AngleLaw
import IGBlueprint.Lib.N21_3Cut
import IGBlueprint.Lib.N22_1Factor
import IGBlueprint.Lib.N22_1FinRelift
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N29_7TerminalLimit

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

/-! # Zero weight

The mark does not enter the mean, so it may be put on the driver. -/

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

theorem condExp_map_comap {Ω Ω' H : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace H] {P : Measure Ω} [IsFiniteMeasure P] {m : Ω → Ω'} (hm : Measurable m)
    {F : Ω' → H} (hF : Measurable F) {f : Ω' → ℂ} (hf : Integrable f (P.map m)) :
    (fun x => (condExp (MeasurableSpace.comap F inferInstance) (P.map m) f) (m x))
      =ᵐ[P] condExp (MeasurableSpace.comap (fun x => F (m x)) inferInstance) P (fun x => f (m x)) := by
  set g := condExp (MeasurableSpace.comap F inferInstance) (P.map m) f with hg
  have hle : MeasurableSpace.comap (fun x => F (m x)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hF.comp hm).comap_le
  have hgi : Integrable g (P.map m) := integrable_condExp
  have hsm : StronglyMeasurable[MeasurableSpace.comap F inferInstance] g := stronglyMeasurable_condExp
  have hmm : @Measurable Ω Ω' (MeasurableSpace.comap (fun x => F (m x)) inferInstance)
      (MeasurableSpace.comap F inferInstance) m := by
    rintro s ⟨S, hS, rfl⟩
    exact ⟨S, hS, rfl⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hle
    ((integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).1 hf)
    (fun _ _ _ => ((integrable_map_measure hgi.aestronglyMeasurable
      hm.aemeasurable).1 hgi).integrableOn) (fun s hs _ => ?_)
    (hsm.comp_measurable hmm).aestronglyMeasurable
  obtain ⟨S, hS, rfl⟩ := hs
  have key : ∫ y in F ⁻¹' S, g y ∂P.map m = ∫ y in F ⁻¹' S, f y ∂P.map m :=
    setIntegral_condExp hF.comap_le hf ⟨S, hS, rfl⟩
  rw [setIntegral_map (hF hS) hgi.aestronglyMeasurable hm.aemeasurable,
    setIntegral_map (hF hS) hf.aestronglyMeasurable hm.aemeasurable] at key
  exact key

theorem forget_extMean {p : Seed} (h0 : p.ρ = 0) (e : PlaneRay) (s : ℝ) (z : ℂ) :
    e.forget.extMean p s z = e.extMean p s z := by
  change (e.forget.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + e.chartTerm p s z
    = (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + e.chartTerm p s z
  unfold PlaneRay.lifted
  rw [N26_1Fin.harmonic_reciprocal, N26_1Fin.harmonic_reciprocal, h0]
  simp [PlaneRay.forget]

theorem forget_mean {p : Seed} (h0 : p.ρ = 0) (e : PlaneRay) (s : ℝ) :
    e.forget.mean p s = e.mean p s := by
  have h : ∀ t, e.forget.extMean p t = e.extMean p t := fun t => funext (forget_extMean h0 e t)
  funext z
  unfold PlaneRay.mean
  simp only [h]
  rfl

theorem forget_hasBanks {p : Seed} (h0 : p.ρ = 0) (e : PlaneRay) (s : ℝ) :
    e.forget.hasBanks p s ↔ e.hasBanks p s := by
  have h : ∀ t, e.forget.extMean p t = e.extMean p t := fun t => funext (forget_extMean h0 e t)
  unfold PlaneRay.hasBanks
  rw [forget_mean h0]
  simp only [h]
  rfl

theorem forget_admissible {e : PlaneRay} (h : e.admissible) : e.forget.admissible := by
  refine ⟨h.1, fun T => ⟨N21_3.forget_generated (fun T => (h.2 T).1) T, ?_⟩⟩
  intro s t hst _ x y hxy
  obtain ⟨g, hxs, hy, hg⟩ := hxy
  have hcut : ∀ u, e.forget.cut u = fullTurn := fun u => by
    simp [PlaneRay.cut, PlaneRay.forget]
  rw [hcut, hcut]
  have hs := hg s ⟨le_rfl, hst.le⟩
  have ht := hg t ⟨hst.le, le_rfl⟩
  have hx : x < fullTurn := by
    rw [← hxs]
    exact hs.1.2
  exact ⟨fun _ => by rw [← hy]; exact ht.1.2, fun h => absurd (hx.trans h) (lt_irrefl _)⟩

/-- **Zero weight:** the law with the mark put on the driver has the Markov property too. -/
theorem curve_markless {p : Seed} (hr : 0 < p.r) (h0 : p.ρ = 0) {J : Measure (PlanePair p)}
    (hJ : CurvePrescription p J) : CurvePrescription p (J.map (markless p)) := by
  have := hJ.1
  have hm := N21_3Fin.measurable_markless p
  have hadm := hJ.2.2.1
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun _ h => good_of_admissible h
  have hgood' : ∀ᵐ y ∂J.map (markless p), y.1 ∈ Good :=
    (ae_map_iff hm.aemeasurable (measurable_fst measurableSet_good)).2
      (hadm.mono fun _ h => good_of_admissible (forget_admissible h))
  have htrans : ∀ q : PlanePair p → Prop, (∀ᵐ x ∂J, q (markless p x)) →
      ∀ᵐ y ∂J.map (markless p), q y := fun q h =>
    ae_map_of_ae' hm (stdAe_plane hr hgood) (stdAe_plane hr hgood') h
  have hfst : (J.map (markless p)).map Prod.fst = (J.map Prod.fst).map PlaneRay.forget := by
    rw [Measure.map_map measurable_fst hm, Measure.map_map N21_3Fin.measurable_forget
      measurable_fst]
    rfl
  have hsnd : (J.map (markless p)).map Prod.snd = J.map Prod.snd := by
    rw [Measure.map_map measurable_snd hm]
    rfl
  have : IsProbabilityMeasure (J.map (markless p)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hJ.1
  refine ⟨this, hsnd ▸ hJ.2.1, htrans _ (hadm.mono fun _ h => forget_admissible h),
    fun τ hτ hstop => ?_⟩
  rw [hfst] at hτ hstop
  set τ' : PlaneRay → ℝ := fun e => τ e.forget with hτ'def
  have hτ' : AEMeasurable τ' (J.map Prod.fst) := hτ.comp_measurable N21_3Fin.measurable_forget
  have hstop' : ∀ t : ℝ, Known (J.map Prod.fst) (observed fun e : PlaneRay => e.prefixTo t)
      {e | τ' e ≤ t} := by
    intro t
    obtain ⟨B, ⟨C, hC, rfl⟩, hAB⟩ := hstop t
    exact ⟨(fun e : PlaneRay => e.prefixTo t) ⁻¹' C, ⟨C, hC, rfl⟩,
      ae_of_ae_map N21_3Fin.measurable_forget.aemeasurable hAB⟩
  obtain ⟨M, hM, hG⟩ := hJ.2.2.2 τ' hτ' hstop'
  -- the stopped curve as a variable
  have hstarts : ∀ᵐ x ∂J, x.1 ∈ Starts := by
    filter_upwards [hadm, hgood] with x h1 h2
    exact starts_of h2 (h1.2 0).1.1
  have hτm : AEMeasurable τ (J.map (markless p) |>.map Prod.fst) := hfst ▸ hτ
  set F₀ : PlanePair p → Curve := fun x => prefCurve (hτm.mk τ) x.1 with hF₀def
  have hF₀ : Measurable F₀ := (measurable_prefCurve hτm.measurable_mk).comp measurable_fst
  have hgoodm : ∀ᵐ y ∂J.map (markless p), y.1 ∈ Starts :=
    htrans _ (hadm.mono fun _ h =>
      starts_of (good_of_admissible (forget_admissible h)) (h.2 0).1.1)
  have hF : ∀ᵐ y ∂J.map (markless p), y.1.prefixTo (τ y.1) = F₀ y := by
    filter_upwards [hgoodm, ae_of_ae_map measurable_fst.aemeasurable hτm.ae_eq_mk] with y h1 h2
    change _ = prefCurve (hτm.mk τ) y.1
    rw [prefCurve_eq _ h1, ← h2]
  have hFJ : ∀ᵐ x ∂J, x.1.prefixTo (τ' x.1) = F₀ (markless p x) :=
    (ae_of_ae_map hm.aemeasurable hF).mono fun x h => h
  have hFm : AEMeasurable (fun x : PlanePair p => x.1.prefixTo (τ' x.1)) J :=
    ⟨fun x => F₀ (markless p x), hF₀.comp hm, hFJ⟩
  obtain ⟨b, hb, hMb⟩ := N22_1.factor_known hFm hG.1 hG.2.1
  set M' : PlanePair p → PlaneField := fun y => b (y.1.prefixTo (τ y.1)) with hM'def
  have hF' : AEMeasurable (fun y : PlanePair p => y.1.prefixTo (τ y.1)) (J.map (markless p)) :=
    ⟨F₀, hF₀, hF⟩
  refine ⟨M', htrans _ ?_, hb.comp_aemeasurable hF',
    fun B hB => known_of_factor hF' hb (ae_of_all _ fun _ => rfl) hB, fun φ hφ => ?_⟩
  · filter_upwards [hM, hMb] with x hx hxb
    obtain ⟨hbank, n, hn⟩ := hx
    have hM'x : M' (markless p x) = M x := hxb.symm
    refine ⟨(forget_hasBanks h0 x.1 _).2 hbank, n, ?_⟩
    rw [hM'x]
    change Represents (M x) (x.1.outside (τ' x.1))
      (fun w => x.1.forget.mean p (τ' x.1) w + n * p.r)
    rw [forget_mean h0]
    exact hn
  · set f : PlanePair p → ℂ := fun y => y.2.character φ with hfdef
    have hfm : Measurable f := (N21_2.measurable_character hr hφ).comp measurable_snd
    have hfi : Integrable f (J.map (markless p)) :=
      (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable
        (ae_of_all _ fun y => (N21_3.norm_character y.2 φ).le)
    have hfiJ : Integrable (fun x => f (markless p x)) J :=
      (integrable_map_measure hfm.aestronglyMeasurable hm.aemeasurable).1 hfi
    have h1 : condExp (readSigma (J.map (markless p)) fun y => y.1.prefixTo (τ y.1))
        (J.map (markless p)) f
          =ᵐ[J.map (markless p)] condExp (MeasurableSpace.comap F₀ inferInstance)
            (J.map (markless p)) f := by
      have hs : readSigma (J.map (markless p)) (fun y => y.1.prefixTo (τ y.1))
          = readSigma (J.map (markless p)) F₀ :=
        N26_1.readSigma_eq_of_mutual_factor id measurable_id hF id measurable_id
          (hF.mono fun _ h => h.symm)
      rw [hs]
      exact N29_7.Limit.condExp_readSigma_comap hF₀ f hfi
    have h2 : condExp (readSigma J fun x => x.1.prefixTo (τ' x.1)) J (fun x => f (markless p x))
          =ᵐ[J] condExp (MeasurableSpace.comap (fun x => F₀ (markless p x)) inferInstance) J
            (fun x => f (markless p x)) := by
      have hs : readSigma J (fun x => x.1.prefixTo (τ' x.1))
          = readSigma J (fun x => F₀ (markless p x)) :=
        N26_1.readSigma_eq_of_mutual_factor id measurable_id hFJ id measurable_id
          (hFJ.mono fun _ h => h.symm)
      rw [hs]
      exact N29_7.Limit.condExp_readSigma_comap (hF₀.comp hm) _ hfiJ
    have h3 := condExp_map_comap (P := J) hm hF₀ hfi
    refine h1.trans (htrans _ ?_)
    filter_upwards [h3, h2, hG.2.2 φ hφ, hMb] with x e3 e2 eG eb
    have hM'x : M' (markless p x) = M x := eb.symm
    change (condExp (MeasurableSpace.comap F₀ inferInstance) (J.map (markless p)) f) (markless p x)
      = charGaussian (M' (markless p x) φ) (greenCov (x.1.outside (τ' x.1)) φ φ)
    rw [e3, ← e2, hM'x]
    exact eG

end IGBlueprint.PrintedIV
