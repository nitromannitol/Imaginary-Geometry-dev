import IGBlueprint.Lib.N21_2FinCondB

/-! # Node 21.2: the conditional mean at a stopping time, read from the record -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0

theorem CE.of_map {Ω Ω' X : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
    {P : Measure Ω} {T : Ω → Ω'} (hT : AEMeasurable T P) {H : Ω' → X} (hH : Measurable H)
    {f : Ω' → ℂ} (hf : Measurable f) {g : X → ℂ} (hg : Measurable g) (h : CE (P.map T) H f g) :
    CE P (fun x => H (T x)) (fun x => f (T x)) g := fun A hA => by
  have h1 := h A hA
  have h2 : Measurable fun x => g (H x) := hg.comp hH
  rw [setIntegral_map (hH hA) hf.aestronglyMeasurable hT,
    setIntegral_map (hH hA) h2.aestronglyMeasurable hT] at h1
  exact h1

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]
variable {τ : PlaneRay → ℝ} {g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ}

theorem ae_base_of {s : ℝ} {S : Set (PlaneRecord × DiskPair)} (hS : MeasurableSet S)
    (h : ∀ᵐ e₀ ∂p.rayLaw, ∀ᵐ x ∂K (e₀.initial p.ρ s), (e₀.record p.ρ s, x) ∈ S) :
    ∀ᵐ x ∂baseLaw K p s, x ∈ S := by
  have h1 : MeasurableSet {z : PlaneRecord | ∀ᵐ x ∂wordK K z, (z, x) ∈ S} := by
    have h2 : Measurable fun z : PlaneRecord => wordK K z (Prod.mk z ⁻¹' Sᶜ) :=
      Kernel.measurable_kernel_prodMk_left hS.compl
    exact h2 (measurableSet_singleton 0)
  have h3 : ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ s), ∀ᵐ x ∂wordK K z, (z, x) ∈ S :=
    (ae_map_iff (aem_record hg.out aemeasurable_const) h1).2 h
  exact (Measure.ae_compProd_iff hS).2 h3

/-- The inverse reading: the record at `s` and the observations from the record at the stop. -/
def cutAt (p : Seed) (s : ℝ) (z : PlaneRecord) : PlaneRecord × Obs := (stopRec p.ρ s z, decObs s z)

omit hg in
theorem measurable_cutAt (s : ℝ) : Measurable (cutAt p s) :=
  (measurable_stopRec p.ρ s).prodMk (measurable_decObs s)

omit hg in
theorem cutAt_eq {e : PlaneRay} (he : FineRay e) {s t : ℝ} (hst : s ≤ t) :
    cutAt p s (e.record p.ρ t) = (e.record p.ρ s, obs (t - s).toNNReal (e.inward s)) :=
  Prod.ext (stopRec_eq e p.ρ hst) (decObs_eq he.contU p.ρ hst)

omit hg in
theorem recAt_cutAt {e : PlaneRay} (he : FineRay e) (hc : e ∈ planeCont) {s t : ℝ} (hst : s ≤ t) :
    recAt p s (cutAt p s (e.record p.ρ t)) = e.record p.ρ t := by
  rw [cutAt_eq he hst, recAt_eq he hc hst]

/-- Conditional characters over the base law, moved to the ray and its field. -/
theorem base_to_jt (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    {s : ℝ} {W : Window} [Fact (points W).Nonempty] (hW : ∀ e : PlaneRay, e.generated → points W ⊆ e.exterior s)
    (hs : ∀ᵐ e ∂p.rayLaw, s ≤ τ e) (hgm : Measurable g)
    (hgτ : ∀ᵐ e ∂p.rayLaw, τ e = g (e.U, e.X, e.η)) {R : PlaneRay → PlaneRay} (hR : Measurable R)
    (hRf : ∀ e, FineRay (R e)) (hRe : ∀ᵐ e ∂p.rayLaw, R e = e) (φ : Test W) {G : PlaneRecord × Obs → ℂ}
    (hG : Measurable G) (hCE : CE (baseLaw K p s) (fun x => (x.1, obsAt g s x)) (fun x => cis (baseField W R p s x φ)) G) :
    CE (jt K p s) (fun x => x.1.record p.ρ (τ x.1)) (fun x => cis (planeField W x.1 p s x.2 φ))
      fun z => G (cutAt p s z) := by
  have hH : Measurable fun x : PlaneRecord × DiskPair => (x.1, obsAt g s x) :=
    measurable_fst.prodMk (measurable_obsAt hgm s)
  have hf : Measurable fun x : PlaneRecord × DiskPair => cis (baseField W R p s x φ) :=
    N21_2FinK.measurable_test (measurable_baseField hW hR hRf) φ
  rw [← jt_base K hL hK s] at hCE
  have h1 := CE.of_map (aem_toBase K s) hH hf hG hCE
  have hgood : ∀ᵐ x ∂jt K p s, (FineRay x.1 ∧ x.1 ∈ planeCont) ∧ s ≤ τ x.1 ∧ τ x.1 = g (x.1.U, x.1.X, x.1.η) ∧
      R x.1 = x.1 := ae_jt K s (((ae_fine hg.out).and (ae_cont hg.out)).and (hs.and (hgτ.and hRe)))
  have hobs : ∀ᵐ x ∂jt K p s, ((toBase p s x).1, obsAt g s (toBase p s x)) = cutAt p s (x.1.record p.ρ (τ x.1)) :=
    hgood.mono fun x hx => by
      rw [cutAt_eq hx.1.1 hx.2.1, obsAt_toBase hx.1.1 hx.1.2 hx.2.2.1]; rfl
  have h2 := h1.recode (D := recAt p s) (S := cutAt p s) (measurable_recAt s) (by
    filter_upwards [hgood, hobs] with x hx ho
    rw [ho, recAt_cutAt hx.1.1 hx.1.2 hx.2.1])
  refine h2.congr ?_ ?_
  · filter_upwards [hgood, hobs] with x hx ho
    rw [ho, recAt_cutAt hx.1.1 hx.1.2 hx.2.1]
  · filter_upwards [hgood] with x hx
    have h : baseField W R p s (toBase p s x) = planeField W x.1 p s x.2 := by
      show planeField W (R (glueRay s (x.1.record p.ρ s, x.1.inward s))) p s x.2 = _
      rw [glueRay_eq hx.1.1 hx.1.2, hx.2.2.2]
    show cis (baseField W R p s (toBase p s x) φ) = _
    rw [h]

/-- **The conditional mean of the plane field at a stopping time is a Borel function of the
record, and it inherits every Borel property which the disk means have over almost every record.** -/
theorem exists_mean (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    {s : ℝ} {W : Window} [Fact (points W).Nonempty] (hW : ∀ e : PlaneRay, e.generated → points W ⊆ e.exterior s)
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) (hs : ∀ᵐ e ∂p.rayLaw, s ≤ τ e) :
    ∃ μ : PlaneRecord → Fld W, Measurable μ ∧
      (∀ φ : Test W, CE (jt K p s) (fun x => x.1.record p.ρ (τ x.1)) (fun x => cis (planeField W x.1 p s x.2 φ))
        fun z => charGaussian (μ z φ) (greenCov (outR z) φ φ)) ∧
      ∀ S : Set (PlaneRay × Fld W), MeasurableSet S →
        (∀ᵐ e₀ ∂p.rayLaw, ∀ M, PathData p.q p.b p.C L (e₀.initial p.ρ s) M → ∀ᵐ x ∂K (e₀.initial p.ρ s),
          (glueRay s (e₀.record p.ρ s, x.1), planeField W (glueRay s (e₀.record p.ρ s, x.1)) p s
            (M x.1 (τ (glueRay s (e₀.record p.ρ s, x.1)) - s).toNNReal)) ∈ S) →
        ∀ᵐ e ∂p.rayLaw, (e, μ (e.record p.ρ (τ e))) ∈ S := by
  obtain ⟨g, hgm, hgτ⟩ := exists_stopRead hτ.1
  obtain ⟨R, hR, hRf, hRe⟩ := exists_fine_version (p := p)
  have hH : Measurable fun x : PlaneRecord × DiskPair => (x.1, obsAt g s x) :=
    measurable_fst.prodMk (measurable_obsAt hgm s)
  have hf : ∀ φ : Test W, Measurable fun x : PlaneRecord × DiskPair => cis (baseField W R p s x φ) := fun φ =>
    N21_2FinK.measurable_test (measurable_baseField hW hR hRf) φ
  choose G hG hGb hGC using fun φ : Test W => exists_CE (P := baseLaw K p s) hH.aemeasurable (hf φ).aemeasurable
    (Eventually.of_forall fun x => (Lib.norm_cis _).le)
  have hread := fun φ : Test W => fibre_reading hL hK hW hτ hs hgm hgτ hR hRf hRe φ (hG φ) (hGb φ) (hGC φ)
  obtain ⟨D, hD, hDe⟩ := exists_decode W
  let μ' : PlaneRecord × Obs → Fld W := fun x =>
    D (fun i => G (codeTest W i) x, fun i => varAt p s (codeTest W i) x)
  have hμ' : Measurable μ' := hD.comp ((Measurable.of_eval fun i => hG _).prodMk
    (Measurable.of_eval fun i => measurable_varAt s _))
  have F1 : ∀ᵐ e₀ ∂p.rayLaw, ∀ M, PathData p.q p.b p.C L (e₀.initial p.ρ s) M →
      ∀ᵐ x ∂K (e₀.initial p.ρ s), μ' (e₀.record p.ρ s, obsAt g s (e₀.record p.ρ s, x)) =
        planeField W (glueRay s (e₀.record p.ρ s, x.1)) p s
          (M x.1 (τ (glueRay s (e₀.record p.ρ s, x.1)) - s).toNNReal) := by
    filter_upwards [ae_all_iff.2 fun i : CodeIx => hread (codeTest W i)] with e₀ h M hM
    filter_upwards [ae_all_iff.2 fun i : CodeIx => h i M hM] with x hx
    show D (fun i => G (codeTest W i) _, fun i => varAt p s (codeTest W i) _) = _
    rw [← hDe (planeField W (glueRay s (e₀.record p.ρ s, x.1)) p s
          (M x.1 (τ (glueRay s (e₀.record p.ρ s, x.1)) - s).toNNReal))
      (fun i => varAt p s (codeTest W i) (e₀.record p.ρ s, obsAt g s (e₀.record p.ρ s, x)))]
    unfold codeMap
    simp only [hx]
  have hdata : ∀ᵐ e₀ ∂p.rayLaw, ∃ M, PathData p.q p.b p.C L (e₀.initial p.ρ s) M := by
    filter_upwards [ae_fine hg.out] with e₀ he₀
    exact exists_pathData_of_legal hg.out.1 hL hg.out.2 (legal_initial he₀.1 p.ρ s)
  refine ⟨fun z => μ' (cutAt p s z), hμ'.comp (measurable_cutAt s), fun φ => ?_, fun S hS h => ?_⟩
  · have hγ : Measurable fun x : PlaneRecord × Obs => charGaussian (μ' x φ) (varAt p s φ x) :=
      N21_2FinK.continuous_charGaussian.measurable.comp
        (((LQGMetric.measurable_distOn_apply φ).comp hμ').prodMk (measurable_varAt s φ))
    have F2 : ∀ᵐ x ∂baseLaw K p s, G φ (x.1, obsAt g s x) =
        charGaussian (μ' (x.1, obsAt g s x) φ) (varAt p s φ (x.1, obsAt g s x)) := by
      refine ae_base_of K (S := {x | G φ (x.1, obsAt g s x) =
        charGaussian (μ' (x.1, obsAt g s x) φ) (varAt p s φ (x.1, obsAt g s x))})
        (measurableSet_eq_fun ((hG φ).comp hH) (hγ.comp hH)) ?_
      filter_upwards [F1, hread φ, hdata] with e₀ h1 h2 ⟨M, hM⟩
      filter_upwards [h1 M hM, h2 M hM] with x h1 h2
      show G φ (e₀.record p.ρ s, obsAt g s (e₀.record p.ρ s, x)) = _
      rw [h2, ← h1]
    have h3 := base_to_jt K hL hK hW hs hgm hgτ hR hRf hRe φ hγ ((hGC φ).congr_right F2)
    refine h3.congr_right ?_
    filter_upwards [ae_jt K s (((ae_fine hg.out).and (ae_cont hg.out)).and hs)] with x hx
    show charGaussian _ (greenCov (outR (recAt p s (cutAt p s _))) φ φ) = _
    rw [recAt_cutAt hx.1.1 hx.1.2 hx.2]
  · have hm : Measurable fun x : PlaneRecord × DiskPair => (glueRay s (x.1, x.2.1), μ' (x.1, obsAt g s x)) :=
      ((measurable_glueRay s).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk (hμ'.comp hH)
    have h1 : ∀ᵐ x ∂baseLaw K p s, (glueRay s (x.1, x.2.1), μ' (x.1, obsAt g s x)) ∈ S := by
      refine ae_base_of K (S := {x | (glueRay s (x.1, x.2.1), μ' (x.1, obsAt g s x)) ∈ S}) (hm hS) ?_
      filter_upwards [F1, h, hdata] with e₀ h1 h2 ⟨M, hM⟩
      filter_upwards [h1 M hM, h2 M hM] with x h1 h2
      show (glueRay s (e₀.record p.ρ s, x.1), μ' (e₀.record p.ρ s, obsAt g s (e₀.record p.ρ s, x))) ∈ S
      rw [h1]; exact h2
    rw [← jt_base K hL hK s] at h1
    have h2 := ae_of_ae_map (aem_toBase K s) h1
    have hF : AEMeasurable (fun e : PlaneRay => (e, μ' (cutAt p s (e.record p.ρ (τ e))))) p.rayLaw :=
      aemeasurable_id.prodMk ((hμ'.comp (measurable_cutAt s)).comp_aemeasurable (aem_record hg.out hτ.1))
    have h3 : ∀ᵐ x ∂jt K p s, (x.1, μ' (cutAt p s (x.1.record p.ρ (τ x.1)))) ∈ S := by
      filter_upwards [h2, ae_jt K s (((ae_fine hg.out).and (ae_cont hg.out)).and (hs.and hgτ))] with x h2 hx
      have h4 : (glueRay s (x.1.record p.ρ s, x.1.inward s),
          μ' (x.1.record p.ρ s, obsAt g s (toBase p s (x.1, x.2)))) ∈ S := h2
      rw [glueRay_eq hx.1.1 hx.1.2, obsAt_toBase hx.1.1 hx.1.2 hx.2.2, ← cutAt_eq hx.1.1 hx.2.1] at h4
      exact h4
    have h5 := jt_map_fst K s hF
    have h6 : ∀ᵐ y ∂(jt K p s).map (fun x => (x.1, μ' (cutAt p s (x.1.record p.ρ (τ x.1))))), y ∈ S :=
      (ae_map_iff (aem_fst K s hF) hS).2 h3
    rw [h5] at h6
    exact ae_of_ae_map hF h6

end IGBlueprint.Lib.N21_2Fin
