import IGBlueprint.Lib.N21_2FinCondA
import IGBlueprint.Lib.N21_2FinRay
import IGBlueprint.Lib.N21_2FinField

/-! # Node 21.2: the conditional mean of the plane field as a Borel function of the record -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]
variable {τ : PlaneRay → ℝ} {g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ}

/-- The observations at the delay. -/
def obsAt (g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ) (s : ℝ) (x : PlaneRecord × DiskPair) : Obs :=
  obs (delay g s (x.1, x.2.1)) (radC x.2.1)

theorem measurable_obsAt (hgm : Measurable g) (s : ℝ) : Measurable (obsAt g s) := by
  have h1 : Measurable fun x : PlaneRecord × DiskPair => delay g s (x.1, x.2.1) :=
    (measurable_delay hgm s).comp (measurable_fst.prodMk measurable_snd.fst)
  exact h1.prodMk ((Measurable.of_eval fun j =>
    measurable_radC_W.comp ((h1.min measurable_const).prodMk measurable_snd.fst)).prodMk
    (Measurable.of_eval fun j =>
      (measurable_radC_V 0).comp ((h1.min measurable_const).prodMk measurable_snd.fst)))

/-- The record at the stop from the record at `s` and the observations. -/
def recAt (p : Seed) (s : ℝ) (x : PlaneRecord × Obs) : PlaneRecord := recGlue p.ρ s (x.1, recOf p.ρ x.2)

omit hg in
theorem measurable_recAt (s : ℝ) : Measurable (recAt p s) :=
  (measurable_recGlue p.ρ s).comp (measurable_fst.prodMk ((measurable_recOf p.ρ).comp measurable_snd))

def varAt (p : Seed) (s : ℝ) (φ : ℂ → ℝ) (x : PlaneRecord × Obs) : ℝ := greenCov (outR (recAt p s x)) φ φ

omit hg in
theorem measurable_varAt (s : ℝ) (φ : ℂ → ℝ) : Measurable (varAt p s φ) :=
  (measurable_greenCov_outR φ φ).comp (measurable_recAt s)

omit hg in
/-- What the observations say for a ray cut at `s`. -/
theorem obsAt_toBase {e : PlaneRay} (he : FineRay e) (hc : e ∈ planeCont) (hgτ : τ e = g (e.U, e.X, e.η))
    (s : ℝ) (k : DiskField) :
    obsAt g s (toBase p s (e, k)) = obs (τ e - s).toNNReal (e.inward s) := by
  show obs (delay g s (cutPair p s e)) (radC (e.inward s)) = _
  rw [delay_eq he hgτ, radC_of_mem (inward_mem_Cset hc s)]

omit hg in
theorem recAt_eq {e : PlaneRay} (he : FineRay e) (hc : e ∈ planeCont) {s t : ℝ} (hst : s ≤ t) :
    recAt p s (e.record p.ρ s, obs (t - s).toNNReal (e.inward s)) = e.record p.ρ t :=
  recGlue_obs he hc p.ρ hst

/-- The plane field over the record, with a generated ray. -/
def baseField (W : Window) (R : PlaneRay → PlaneRay) (p : Seed) (s : ℝ) (x : PlaneRecord × DiskPair) : Fld W :=
  planeField W (R (glueRay s (x.1, x.2.1))) p s x.2.2

omit hg in
theorem measurable_baseField {s : ℝ} {W : Window} [Fact (points W).Nonempty]
    (hW : ∀ e : PlaneRay, e.generated → points W ⊆ e.exterior s) {R : PlaneRay → PlaneRay} (hR : Measurable R)
    (hRf : ∀ e, FineRay (R e)) : Measurable (baseField W R p s) := by
  have h1 : Measurable fun x : PlaneRecord × DiskPair => (x.2.2, glueRay s (x.1, x.2.1)) :=
    measurable_snd.snd.prodMk ((measurable_glueRay s).comp (measurable_fst.prodMk measurable_snd.fst))
  have h2 : Measurable fun x : DiskField × PlaneRay => planeField W (R x.2) p s x.1 :=
    measurable_planeField_version hR (fun e => (hRf e).1) p (hW := fun e => hW _ (hRf e).1)
  exact Measurable.comp (g := fun x : DiskField × PlaneRay => planeField W (R x.2) p s x.1)
    (f := fun x : PlaneRecord × DiskPair => (x.2.2, glueRay s (x.1, x.2.1))) h2 h1

variable {K}

/-- **Over almost every record the reading of the characters is Gaussian with the disk mean.** -/
theorem fibre_reading (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    {s : ℝ} {W : Window} [Fact (points W).Nonempty] (hW : ∀ e : PlaneRay, e.generated → points W ⊆ e.exterior s)
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) (hs : ∀ᵐ e ∂p.rayLaw, s ≤ τ e) (hgm : Measurable g)
    (hgτ : ∀ᵐ e ∂p.rayLaw, τ e = g (e.U, e.X, e.η)) {R : PlaneRay → PlaneRay} (hR : Measurable R)
    (hRf : ∀ e, FineRay (R e)) (hRe : ∀ᵐ e ∂p.rayLaw, R e = e) (φ : Test W) {G : PlaneRecord × Obs → ℂ}
    (hG : Measurable G) (hGb : ∀ x, ‖G x‖ ≤ 1)
    (hCE : CE (baseLaw K p s) (fun x => (x.1, obsAt g s x))
      (fun x => cis (baseField W R p s x φ)) G) :
    ∀ᵐ e₀ ∂p.rayLaw, ∀ M, PathData p.q p.b p.C L (e₀.initial p.ρ s) M →
      ∀ᵐ x ∂K (e₀.initial p.ρ s), G (e₀.record p.ρ s, obsAt g s (e₀.record p.ρ s, x)) =
        charGaussian (planeField W (glueRay s (e₀.record p.ρ s, x.1)) p s
          (M x.1 (τ (glueRay s (e₀.record p.ρ s, x.1)) - s).toNNReal) φ)
          (varAt p s φ (e₀.record p.ρ s, obsAt g s (e₀.record p.ρ s, x))) := by
  have hf : Measurable fun x : PlaneRecord × DiskPair => cis (baseField W R p s x φ) :=
    N21_2FinK.measurable_test (measurable_baseField hW hR hRf) φ
  have h1 := CE.fiber (measurable_obsAt hgm s) hf (fun x => (Lib.norm_cis _).le) hG hGb hCE
  have h2 := ae_of_ae_map (aem_record hg.out aemeasurable_const) h1
  have h3 := ae_of_ae_map (aem_record hg.out aemeasurable_const) (ae_recordStop_delay K hL hK hτ hs hgm hgτ)
  have h4 := ae_fibre K hL hK s (ae_jt K s (hs.and (hgτ.and hRe)))
  filter_upwards [h2, h3, h4] with e₀ h2 h3 ⟨he₀, hc₀, h4⟩ M hM
  have ha := (legal_initial he₀.1 p.ρ s).ordered
  have hKL := hK _ ha
  have := hM.prob
  have h4' := h4
  rw [hKL] at h4'
  have h5 := fibre_char hW he₀ hM (θ := fun r => delay g s (e₀.record p.ρ s, r)) h3
    (h4'.mono fun x hx => ⟨hx.1.1, hx.2.2.2.2, hx.2.2.2.1⟩) φ
  have hfe : ∀ x : DiskPair, R (glueRay s (e₀.record p.ρ s, x.1)) = glueRay s (e₀.record p.ρ s, x.1) →
      (∀ t ≤ s, (glueRay s (e₀.record p.ρ s, x.1)).η t = e₀.η t) →
      cis (baseField W R p s (e₀.record p.ρ s, x) φ) = cis (planeField W e₀ p s x.2 φ) := fun x h1 h2 => by
    have h : baseField W R p s (e₀.record p.ρ s, x) = planeField W e₀ p s x.2 := by
      unfold baseField
      rw [h1, planeField_past (trace_past h2)]
    rw [h]
  have h6 : CE (L (e₀.initial p.ρ s)) (fun x => obsAt g s (e₀.record p.ρ s, x))
      (fun x => cis (planeField W e₀ p s x.2 φ)) fun x => G (e₀.record p.ρ s, x) := by
    have h7 : CE (K (e₀.initial p.ρ s)) (fun x => obsAt g s (e₀.record p.ρ s, x))
        (fun x => cis (baseField W R p s (e₀.record p.ρ s, x) φ))
        fun x => G (e₀.record p.ρ s, x) := h2
    rw [hKL] at h7
    exact h7.congr (Eventually.of_forall fun _ => rfl)
      (h4'.mono fun x hx => hfe x hx.2.1.2.2 hx.2.2.2.1)
  have hfi : Integrable (fun x : DiskPair => cis (planeField W e₀ p s x.2 φ)) (L (e₀.initial p.ρ s)) := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun x => (Lib.norm_cis _).le)
    have h8 : Measurable fun x : DiskPair => cis (baseField W R p s (e₀.record p.ρ s, x) φ) :=
      Measurable.comp (g := fun x : PlaneRecord × DiskPair => cis (baseField W R p s x φ))
        (f := fun x : DiskPair => (e₀.record p.ρ s, x)) hf measurable_prodMk_left
    exact h8.aestronglyMeasurable.congr (h4'.mono fun x hx => hfe x hx.2.1.2.2 hx.2.2.2.1)
  have hGz : Measurable fun o : Obs => G (e₀.record p.ρ s, o) := hG.comp measurable_prodMk_left
  have hoz : Measurable fun x : DiskPair => obsAt g s (e₀.record p.ρ s, x) :=
    (measurable_obsAt hgm s).comp measurable_prodMk_left
  have h9 := h6.condExp hoz.aemeasurable hfi hGz
    (Integrable.of_bound (hGz.comp hoz).aestronglyMeasurable 1 (Eventually.of_forall fun x => hGb _))
  rw [hKL]
  filter_upwards [h5, h9, h4'] with x h5 h9 hx
  obtain ⟨hf', ⟨hsτ, hge, -⟩, hrec, hη, hin⟩ := hx
  have h10 := h9.symm.trans h5
  have hcut : (e₀.record p.ρ s, x.1) = cutPair p s (glueRay s (e₀.record p.ρ s, x.1)) :=
    Prod.ext hrec.symm hin.symm
  have hdel : delay g s (e₀.record p.ρ s, x.1) = (τ (glueRay s (e₀.record p.ρ s, x.1)) - s).toNNReal := by
    conv_lhs => rw [hcut]
    exact delay_eq hf' hge s
  have hrecAt : recAt p s (e₀.record p.ρ s, obsAt g s (e₀.record p.ρ s, x)) =
      (glueRay s (e₀.record p.ρ s, x.1)).record p.ρ (τ (glueRay s (e₀.record p.ρ s, x.1))) := by
    rw [← recAt_eq hf' (glueRay_cont _ _) hsτ, hrec]
    congr 2
    show obs (delay g s (e₀.record p.ρ s, x.1)) (radC x.1) = _
    rw [hdel, hin, radC_of_mem (hin ▸ inward_mem_Cset (glueRay_cont s (e₀.record p.ρ s, x.1)) s)]
  rw [h10]
  unfold varAt
  rw [hrecAt, outR_record hf'.1, hdel, planeField_past (trace_past hη)]
  congr 3
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hsτ)]; ring

end IGBlueprint.Lib.N21_2Fin
