import IGBlueprint.Lib.N21_1RestartMeanSum
import IGBlueprint.Lib.N21_1DiskJointStop

/-!
# Node 21.1, Fact 6: the restarted sums converge to the increment of the mean

`cutSum_tendsto`: for a fixed test of the old disk, the sums of the restarted path converge to the
mean at the record stop minus the terminal mean. This is the shift lemma on the coded experiment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1RestartMean

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts
open IGBlueprint.Lib.RMk (Rec hullFilt le_hullFilt)

/-- Convergence in measure under an image law is convergence of the composed functions. -/
theorem tendstoInMeasure_map_iff {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    {X : Ω → Y} (hX : AEMeasurable X P) {f : ℕ → Y → ℝ} {g : Y → ℝ}
    (hf : ∀ n, AEMeasurable (f n) (P.map X)) (hg : AEMeasurable g (P.map X)) :
    TendstoInMeasure (P.map X) f atTop g ↔
      TendstoInMeasure P (fun n ω => f n (X ω)) atTop (fun ω => g (X ω)) := by
  refine forall_congr' fun ε => imp_congr_right fun _ => ?_
  refine Eq.to_iff (congrArg (fun u : ℕ → ℝ≥0∞ => Tendsto u atTop (𝓝 0)) (funext fun n => ?_))
  rw [Measure.map_apply₀ hX (nullMeasurableSet_le aemeasurable_const ((hf n).edist hg))]
  rfl

/-- The easy direction, without measurability. -/
theorem tendstoInMeasure_comp {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    {X : Ω → Y} (hX : AEMeasurable X P) {f : ℕ → Y → ℝ} {g : Y → ℝ}
    (h : TendstoInMeasure (P.map X) f atTop g) :
    TendstoInMeasure P (fun n ω => f n (X ω)) atTop (fun ω => g (X ω)) := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => bot_le)
    fun n => Measure.le_map_apply hX {y | ε ≤ edist (f n y) (g y)}

theorem tendstoInMeasure_restrict {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ}
    {g : Ω → ℝ} (h : TendstoInMeasure P f atTop g) (S : Set Ω) :
    TendstoInMeasure (P.restrict S) f atTop g := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => bot_le)
    fun _ => Measure.restrict_apply_le _ _

/-- The frozen sums of a certified path are the block-average sums on the experiment, for stops
which agree at the sample and do not exceed the lifetime. -/
theorem radSum_eq_predSum {Ω : Type} {X : Ω → Radial} {q b : ℝ} (hq : 0 < q) {a : CircleWord}
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous (X ω).W)
    (hg : radialValidityEvent a.data.length (X ω))
    (hs : (X ω).solves q (b/Real.sqrt q) a (fun t => B t ω)) {τ₁ : Radial → ℝ≥0∞} {τ₂ : Ω → ℝ≥0∞}
    (hτ : τ₁ (X ω) = τ₂ ω) (hl : τ₂ ω ≤ (X ω).life) (ψ : DiskTest) (n : ℕ) :
    radSum q b a τ₁ ψ n (X ω) =
      predSum (stoppedProcess B τ₂) (diskIntegrand a.data.length X ψ) n ω := by
  unfold radSum
  refine predictableSum_eq_predSum_of_agree (ω₁ := X ω) (ω₂ := ω) hτ (fun t ht => ?_) (fun u _ hu => ?_) n
  · exact radial_innovation_eq hq hs (ht.trans hl)
  · exact (diskIntegrand_eq hc hg (hu.trans_le hl) ψ).symm

variable {q b C : ℝ} {a : CircleWord} {M : Radial → ℝ≥0 → DiskField} {N : Radial → DiskField}
  {τ : Radial → ℝ≥0}

theorem nullMeasurableSet_live (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ) :
    NullMeasurableSet {r : Radial | (τ r : ℝ≥0∞) < r.life} (radial q (b/Real.sqrt q) a) :=
  nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hτ.1)
    IGBlueprint.Lib.OneUnique.measurable_life.aemeasurable

/-- The increment of the mean from the record stop to the lifetime. -/
theorem aemeasurable_increment (hM : MeanPath q b C a M) (hN : EndMean q b C a N)
    (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ) (ψ : DiskTest) :
    AEMeasurable (fun r => (M r (τ r) - N r) ψ) (radial q (b/Real.sqrt q) a) := by
  have h1 : AEMeasurable (fun r => M r (τ r)) (radial q (b/Real.sqrt q) a) :=
    hM.1.comp_aemeasurable (aemeasurable_id.prodMk hτ.1)
  exact ((LQGMetric.measurable_distOn_apply ψ).comp_aemeasurable h1).sub
    ((LQGMetric.measurable_distOn_apply ψ).comp hN.1).aemeasurable

/-- **The restarted sums.** For a fixed test of the old disk they converge to the increment of the
mean from the record stop to the lifetime. -/
theorem cutSum_tendsto (hShift : ShiftLemma) (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed)
    (hM : MeanPath q b C a M) (hN : EndMean q b C a N)
    (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ) (ψ : DiskTest) :
    TendstoInMeasure ((radial q (b/Real.sqrt q) a).restrict {r | (τ r : ℝ≥0∞) < r.life})
      (fun n r => cutSum q b ψ n (r.record a (τ r), r.rest (τ r))) atTop
      (fun r => (M r (τ r) - N r) ψ) := by
  obtain ⟨P, hP, F, X, hs, hc, hL⟩ := exists_radialCode_experiment (μ := b/Real.sqrt q) hq ha hk
  let σ := hτ.1.mk τ
  have hσ : Measurable σ := hτ.1.measurable_mk
  have hτσ : τ =ᵐ[radial q (b/Real.sqrt q) a] σ := hτ.1.ae_eq_mk
  let G := hullFilt F P
  have hT : IsStoppingTime G (fun ω => (σ (X ω) : WithTop ℝ≥0)) :=
    isStoppingTime_radial_record hs.2.1 hs.2.2.2.1 (hL.symm ▸ hτ) hσ (hL.symm ▸ hτσ)
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X codeNoise :=
    ⟨hs.1, hs.2.1, filteredBrownian_hull hs.2.2.1,
      fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl, hs.2.2.2.2⟩
  have hTG : IsStoppingTime (filt G P) (fun ω => (σ (X ω) : ℝ≥0∞)) :=
    fun t => Ito.le_usualAugmentation G P t _ (hT t)
  have hℓ : IsStoppingTime (filt G P) (fun ω => (X ω).life) :=
    fun t => Ito.le_usualAugmentation G P t _ (isStoppingTime_radial_life hsG.2.2.2.1 t)
  have hmin : IsStoppingTime (filt G P) (fun ω => min (σ (X ω) : ℝ≥0∞) (X ω).life) := hTG.min hℓ
  obtain ⟨I, -, -, hI⟩ := exists_radial_predSum_limit hq ha hsG hL hc continuous_codeNoise hℓ ψ
  obtain ⟨J, -, -, hJ⟩ := exists_radial_predSum_limit hq ha hsG hL hc continuous_codeNoise hmin ψ
  have key := hShift _ P G codeNoise hsG.2.2.1 continuous_codeNoise (fun ω => (X ω).life)
    (fun ω => σ (X ω)) hℓ hTG _ _ (isIntegrand_radial hq ha hsG hL hc ψ) I J hI hJ
  have hg : ∀ᵐ ω ∂P, radialValidityEvent a.data.length (X ω) :=
    ae_of_ae_map hs.2.1.aemeasurable (hL.symm ▸ ae_radialValidityEvent hq ha)
  have hsol : ∀ᵐ ω ∂P, (X ω).solves q (b/Real.sqrt q) a (fun t => codeNoise t ω) := hs.2.2.2.2
  have hτX : ∀ᵐ ω ∂P, τ (X ω) = σ (X ω) := ae_of_ae_map hs.2.1.aemeasurable (hL.symm ▸ hτσ)
  -- the terminal integral
  have hIe : ∀ᵐ ω ∂P, I ω = against (a.harmonic q C) ψ - N (X ω) ψ := by
    have h := tendstoInMeasure_comp hs.2.1.aemeasurable (hL.symm ▸ hN.2 ψ)
    refine tendstoInMeasure_ae_unique hI (h.congr_left fun n => ?_)
    filter_upwards [hg, hsol] with ω hgω hsω
    exact radSum_eq_predSum hq (hc ω).1 hgω hsω (τ₂ := fun ω => (X ω).life) rfl le_rfl ψ n
  -- the integral up to the stop
  let S : Set Radial := {r | (τ r : ℝ≥0∞) < r.life}
  have hSn : NullMeasurableSet S (P.map X) := hL.symm ▸ nullMeasurableSet_live hτ
  have hmap : (P.restrict (X ⁻¹' S)).map X = (radial q (b/Real.sqrt q) a).restrict S := by
    obtain ⟨S', -, hS', he⟩ := hSn.exists_measurable_superset_ae_eq
    have he' : (X ⁻¹' S : Set _) =ᵐ[P] X ⁻¹' S' :=
      (ae_of_ae_map (p := fun r => (r ∈ S) = (r ∈ S')) hs.2.1.aemeasurable he.symm).mono fun x hx => hx
    rw [Measure.restrict_congr_set he', ← Measure.restrict_map hs.2.1 hS', Measure.restrict_congr_set he, hL]
  have hSX : NullMeasurableSet (X ⁻¹' S) P := hSn.preimage (hs.2.1.quasiMeasurePreserving P)
  have hJe : ∀ᵐ ω ∂P.restrict (X ⁻¹' S), J ω = against (a.harmonic q C) ψ - M (X ω) (τ (X ω)) ψ := by
    have h := tendstoInMeasure_comp (P := P.restrict (X ⁻¹' S)) hs.2.1.aemeasurable (hmap.symm ▸ hM.2.2 τ hτ ψ)
    refine tendstoInMeasure_ae_unique (tendstoInMeasure_restrict hJ _) (h.congr_left fun n => ?_)
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_of_ae hsol, ae_restrict_of_ae hτX,
      ae_restrict_mem₀ hSX] with ω hgω hsω ht hω
    refine radSum_eq_predSum hq (hc ω).1 hgω hsω
      (τ₂ := fun ω => min (σ (X ω) : ℝ≥0∞) (X ω).life) ?_ (min_le_right _ _) ψ n
    rw [← ht, min_eq_left (show (τ (X ω) : ℝ≥0∞) < (X ω).life from hω).le]
  -- back to the path law
  have hlim : TendstoInMeasure (P.restrict (X ⁻¹' S))
      (fun n ω => cutSum q b ψ n ((X ω).record a (τ (X ω)), (X ω).rest (τ (X ω)))) atTop
      (fun ω => (M (X ω) (τ (X ω)) - N (X ω)) ψ) := by
    refine (tendstoInMeasure_restrict key (X ⁻¹' S)).congr (fun n => ?_) ?_
    · filter_upwards [ae_restrict_of_ae hg, ae_restrict_of_ae hsol, ae_restrict_of_ae hτX,
        ae_restrict_mem₀ hSX] with ω hgω hsω ht hω
      have hω' : (σ (X ω) : ℝ≥0∞) < (X ω).life := ht ▸ hω
      rw [ht]
      exact (cutSum_eq_predSum hq (hc ω) hgω hsω (T := fun ω => σ (X ω)) hω' ψ n).symm
    · filter_upwards [ae_restrict_of_ae hIe, hJe] with ω h1 h2
      rw [h1, h2]
      change _ = M (X ω) (τ (X ω)) ψ - N (X ω) ψ
      ring
  have hGiven := radialMarkov_given_all (μ := b/Real.sqrt q) hq ha τ hτ
  rw [← hmap]
  refine (tendstoInMeasure_map_iff hs.2.1.aemeasurable (fun n => ?_) ?_).2 hlim
  · rw [hmap]
    exact (measurable_cutSum q b ψ n).comp_aemeasurable (hGiven.1.prodMk hGiven.2.1)
  · rw [hmap]
    exact (aemeasurable_increment hM hN hτ ψ).restrict

end IGBlueprint.Lib.N21_1RestartMean
