import MoT.S15A52J
import MoT.S15A52K
import MoT.S15A52M

/-!
# 15.A52, part L: the integral over the contacts

By part K the contact `x`, the arm `c` (in the chart `1 - x/z`), the field `h` and the height `b` are independent. The field in the chart of the
contact is a Borel function of `(h, x)` (5.M6). So the mean of a function of the record is the integral over `x` of the means at a fixed contact,
which have the limit of part J.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15

variable {γ w x θ L C : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0}

/-- The field in the chart of the contact. -/
def ff (γ x : ℝ) (h : HField) : HField := chg γ hWin (fromContact (ps x)) h

theorem ff_meas (γ : ℝ) : Measurable fun q : HField × ℝ => ff γ q.2 q.1 := by
  refine S05M6.measurable_chg_family γ (F := fun x : ℝ => fromContact (ps x)) (fun x => conf_from (ps_pos x)) fun z _ => ?_
  exact (Complex.measurable_ofReal.comp ps_meas).div_const _

/-- The function of the record, of `((x, c), h)` and `b`. -/
def PP (γ L : ℝ) (f : Chain (Bead γ) → ℝ) (q : ((ℝ × Curve) × HField) × ℝ) : ℝ := TT γ L f ((ff γ q.1.1.1 q.1.2, q.1.1.2), q.2)

/-- **The record at the contact**, in these variables. -/
theorem tall_eq {f : Chain (Bead γ) → ℝ} {q : ((ℝ≥0 × Stage) × HField) × ℝ} (h0 : 0 < cX ℓ q.1.1.2 q.1.1.1) :
    f (tall γ ℓ L q) = PP γ L f ((AA (XX ℓ q.1.1), q.1.2), q.2) := by
  have hc := conf_from h0
  have e : chg γ hWin (fromContact (cX ℓ q.1.1.2 q.1.1.1)) (shift q.1.2 q.2) = shift (chg γ hWin (fromContact (cX ℓ q.1.1.2 q.1.1.1)) q.1.2) q.2 :=
    S03S2.chg_add γ hc q.1.2 continuousOn_const
  unfold tall contactChain PP TT AA XX ff
  simp only
  rw [e, ps_eq h0]

variable {D : Measure ℝ} {lm : Measure Curve} {M : Measure HField} {H : Measure ℝ}

theorem aem_PP (_hγ : γ ∈ Ioo 0 2) {f : Chain (Bead γ) → ℝ} (hf : Measurable f) [SFinite D] [SFinite lm] [SFinite M] [SFinite H]
    (hl : ∀ᵐ c ∂lm, ArmGood c) : AEStronglyMeasurable (PP γ L f) (((D.prod lm).prod M).prod H) := by
  obtain ⟨T, hT, hTe⟩ := borel_sector γ hl
  have m1 : Measurable fun q : ((ℝ × Curve) × HField) × ℝ => ((ff γ q.1.1.1 q.1.2, q.1.1.2), q.2) :=
    (((ff_meas γ).comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp (measurable_fst.comp measurable_fst)))).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd
  have h1 : Measurable fun q : ((ℝ × Curve) × HField) × ℝ => f (record γ L (T (shift (ff γ q.1.1.1 q.1.2) q.2, q.1.1.2))) :=
    hf.comp ((S15A4.meas_record γ L).comp (hT.comp (measurable_sh.comp m1)))
  refine h1.aestronglyMeasurable.congr ?_
  have h2 : ∀ᵐ q ∂((D.prod lm).prod M).prod H, ∀ h, T (h, q.1.1.2) = sector γ 0 (one h q.1.1.2) :=
    (Measure.quasiMeasurePreserving_snd.comp (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)).ae hTe
  filter_upwards [h2] with q hq
  show f _ = f _
  rw [hq]

theorem ff_one (γ x : ℝ) : Measurable (ff γ x) := by
  have h : Measurable fun h : HField => (h, x) := measurable_id.prodMk measurable_const
  have h2 := Measurable.comp (g := fun q : HField × ℝ => ff γ q.2 q.1) (f := fun h : HField => (h, x)) (ff_meas γ) h
  exact h2

/-- **The integral over the contacts.** -/
theorem int_PP (hγ : γ ∈ Ioo 0 2) {f : Chain (Bead γ) → ℝ} (hf : Measurable f) (hfC : ∀ x, |f x| ≤ C) [IsFiniteMeasure D] [IsFiniteMeasure lm]
    [IsFiniteMeasure M] [IsFiniteMeasure H] (hl : ∀ᵐ c ∂lm, ArmGood c) :
    Integrable (fun x => ∫ q, TT γ L f q ∂((M.map (ff γ x)).prod lm).prod H) D ∧
    ∫ q, PP γ L f q ∂((D.prod lm).prod M).prod H = ∫ x, ∫ q, TT γ L f q ∂((M.map (ff γ x)).prod lm).prod H ∂D :=
  int_reord (t := TT γ L f) (fun _ => hfC _) (ff_meas γ) (aem_PP hγ hf hl) fun _ => aem_TT hγ hf hl H

/-- The limit of the integral over the contacts. -/
theorem lim_PP (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hL : 0 < L) {f : Chain (Bead γ) → ℝ} (hf : Measurable f) (hC : 0 < C)
    (hfC : ∀ x, |f x| ≤ C) (K : ℝ) :
    Tendsto (fun N : ℝ => ∫ x, ∫ q, TT γ L f q ∂(((modelH θ).map (ff γ x)).prod (lam γ w)).prod (heightLaw N) ∂DD γ w K) atTop
      (𝓝 ((DD γ w K).real univ * ∫ C, f (record γ L C) ∂auxLaw γ w)) := by
  have pl := prob_lam hγ hw hw'
  have pD := DD_fin hγ hw' K
  have hgood : ∀ᵐ c ∂lam γ w, ArmGood c := (lam_facts hγ hw hw').mono fun c hc => hc.1
  set l := ∫ C, f (record γ L C) ∂auxLaw γ w
  have e : (DD γ w K).real univ * l = ∫ _, l ∂DD γ w K := by rw [integral_const, smul_eq_mul]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have := height_prob hN
    exact (int_PP hγ hf hfC hgood).1.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have := height_prob hN
    refine ae_of_all _ fun x => ?_
    have := (Measure.isProbabilityMeasure_map_iff (μ := modelH θ) (ff_one γ x).aemeasurable).2 inferInstance
    have h5 := abs_int_le ((((modelH θ).map (ff γ x)).prod (lam γ w)).prod (heightLaw N)) (g := TT γ L f) fun q => hfC _
    rwa [probReal_univ, mul_one] at h5
  · filter_upwards [DD_ae γ w K] with x hx
    have e : (modelH θ).map (ff γ x) = Mx γ θ x := by unfold ff; rw [ps_eq hx.1]
    simp only [e]
    exact arm_limit hγ hw hw' hx.1 hx.2 hL hf hC hfC

theorem arm_reads (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hℓ : ContactClock γ w ℓ) : Reads γ w ℓ (auxLaw γ w) := by
  intro L hL f hf ⟨C0, hC0⟩
  have hfC : ∀ x, |f x| ≤ |C0| + 1 := fun x => (hC0 x).trans ((le_abs_self C0).trans (by linarith))
  obtain ⟨K, hK⟩ := exists_joint hγ hw hw'
  obtain ⟨hA, hlaw⟩ := hK ℓ hℓ
  have pl := prob_lam hγ hw hw'
  have pD := DD_fin hγ hw' K
  have := prob_fwd hγ w
  have hsf : SFinite (contactLaw γ w ℓ) := by unfold contactLaw; infer_instance
  have hgood : ∀ᵐ c ∂lam γ w, ArmGood c := (lam_facts hγ hw hw').mono fun c hc => hc.1
  have hpos : ∀ᵐ q ∂contactLaw γ w ℓ, 0 < cX ℓ q.2 q.1 := by
    have h1 : ∀ᵐ p ∂(DD γ w K).prod (lam γ w), 0 < p.1 := Measure.quasiMeasurePreserving_fst.ae ((DD_ae γ w K).mono fun x hx => hx.1)
    rw [← hlaw] at h1
    exact ae_of_ae_map hA h1
  have hmass : (contactLaw γ w ℓ).real univ = (DD γ w K).real univ := by
    have h1 : ((contactLaw γ w ℓ).map fun q => AA (XX ℓ q)) univ = (contactLaw γ w ℓ) univ := by
      rw [Measure.map_apply_of_aemeasurable hA MeasurableSet.univ, preimage_univ]
    rw [hlaw, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := lam γ w), mul_one] at h1
    simp only [Measure.real, h1]
  rw [hmass]
  refine (lim_PP (θ := w / γ) hγ hw hw' hL hf (by positivity) hfC K).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := height_prob hN
  rw [← (int_PP hγ hf hfC hgood).2]
  exact (int_change (g := fun q => f (tall γ ℓ L q)) hA hlaw (aem_PP hγ hf hgood) (hpos.mono fun s hs h b => tall_eq (q := ((s, h), b)) hs)).symm

end MoT.S15A52
