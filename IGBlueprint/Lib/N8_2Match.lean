import IGBlueprint.Lib.N8_2Split
import IGBlueprint.Lib.N8_2TV
import IGBlueprint.Lib.N8_2ReadMeas
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# 8.2: RecordNearTV from a TV record match and the downward match

This module splits `N8_2Split.RecordNearTV` (table row 6) into its two IG halves.

* `UpMatchTV k M` (C1 + C2): the changed record law is within total variation `ε` of the first
  marginal of a coupling with the original record law, and the coupling charges the complement of
  the tolerance set `M ρ` at most `ε`.
* `N8_2Split.DownMatch k K M` (C3-C6): the downward comparison at matched records.

`upMatchTV_of_lift` builds `UpMatchTV` from a measurable *lift* `Ψ` of original records. This is
IG's construction: the changed pass follows the far lift of the original records, and after the
last connector it adds the extra arc. The coupling is then `l ↦ (Ψ l, l)`.

The reading kernel is a probability kernel for every record (`isProbabilityMeasure_readKernel`,
from N1's `isProbabilityMeasure_word_field`). The final assembly `nearTop_of_matchTV` therefore asks
only for the a.e. reading, the three N1 word facts, `UpMatchTV` and `DownMatch`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Match
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down IGBlueprint.Lib.N8_2Split

/-- **Matched records in total variation (C1, C2).** -/
def UpMatchTV (k : ℝ) (M : ℝ → Set (UpData × UpData)) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    Tendsto c atTop atTop → ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ J : Measure (UpData × UpData), IsProbabilityMeasure J ∧
        N8_2TV.TVLe (upLaw k (w.changeTop (c n))) (J.map Prod.fst) (ENNReal.ofReal ε) ∧
        J.map Prod.snd = upLaw k w ∧ J (M ρ)ᶜ ≤ ENNReal.ofReal ε

theorem ofReal_eighth {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) = ENNReal.ofReal (ε / 4) := by
  have h8 : 0 ≤ ε / 8 := by linarith
  rw [← ENNReal.ofReal_add h8 h8]
  congr 1
  ring

/-- **RecordNearTV from the TV record match and the downward match.** -/
theorem recordNearTV_of_match {k : ℝ} {K : UpData → Measure Curve}
    {M : ℝ → Set (UpData × UpData)} (hM : ∀ ρ, MeasurableSet (M ρ))
    (hKp : ∀ l, IsProbabilityMeasure (K l)) (hup : UpMatchTV k M) (hdown : DownMatch k K M) :
    RecordNearTV k K := by
  intro w c hw ht hc hcl ε hε
  have hε8 : 0 < ε / 8 := by linarith
  obtain ⟨ρ, hρ, A, hA, hAc, hnear⟩ := hdown w hw ht (ε / 8) hε8
  filter_upwards [hup w c hw ht hc hcl ρ hρ (ε / 8) hε8] with n hn
  obtain ⟨J, hJ, htv, hJ2, hJM⟩ := hn
  have hsnd : J (Prod.snd ⁻¹' Aᶜ) = upLaw k w Aᶜ := by
    rw [← hJ2, Measure.map_apply measurable_snd hA.compl]
  refine ⟨J, M ρ ∩ Prod.snd ⁻¹' A, hJ, (hM ρ).inter (measurable_snd hA),
    Filter.Eventually.of_forall fun l => hKp l, ?_, hJ2, ?_, ?_⟩
  · intro f hf hf1
    exact (htv f hf hf1).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))
  · have e : (M ρ ∩ Prod.snd ⁻¹' A)ᶜ = (M ρ)ᶜ ∪ Prod.snd ⁻¹' Aᶜ := by
      rw [Set.compl_inter, Set.preimage_compl]
    calc J (M ρ ∩ Prod.snd ⁻¹' A)ᶜ = J ((M ρ)ᶜ ∪ Prod.snd ⁻¹' Aᶜ) := by rw [e]
      _ ≤ J (M ρ)ᶜ + J (Prod.snd ⁻¹' Aᶜ) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) :=
          add_le_add hJM (hsnd.le.trans hAc)
      _ = ENNReal.ofReal (ε / 4) := ofReal_eighth hε
  · rintro l ⟨hlM, hlA⟩
    exact N8_2Prox.near_mono (by linarith)
      (ENNReal.ofReal_le_ofReal (by linarith)) (hnear l hlM hlA)

/-- **UpMatchTV from a measurable lift of original records.** For each tolerance and accuracy,
eventually some measurable `Ψ` sends original records to records whose law is TV-close to the
changed record law, and matches `(Ψ l, l)` except on original mass at most `ε`. -/
theorem upMatchTV_of_lift (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    {M : ℝ → Set (UpData × UpData)} (hM : ∀ ρ, MeasurableSet (M ρ))
    (hlift : ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 →
      (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) → Tendsto c atTop atTop →
      ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∃ Ψ : UpData → UpData, Measurable Ψ ∧
          N8_2TV.TVLe (upLaw k (w.changeTop (c n))) ((upLaw k w).map Ψ) (ENNReal.ofReal ε) ∧
          upLaw k w {l | (Ψ l, l) ∉ M ρ} ≤ ENNReal.ofReal ε) :
    UpMatchTV k M := by
  intro w c hw ht hc hcl ρ hρ ε hε
  filter_upwards [hlift w c hw ht hc hcl ρ hρ ε hε] with n hn
  obtain ⟨Ψ, hΨ, htv, hbad⟩ := hn
  haveI : IsProbabilityMeasure ((passWord k .left w).field k) := (h73 k .left w hk hw).2.1
  haveI hprob : IsProbabilityMeasure (upLaw k w) := by
    unfold upLaw
    infer_instance
  have hpair : Measurable fun l : UpData => (Ψ l, l) := hΨ.prodMk measurable_id
  refine ⟨(upLaw k w).map fun l => (Ψ l, l), inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hpair]
    exact htv
  · have e : (Prod.snd ∘ fun l : UpData => (Ψ l, l)) = id := rfl
    rw [Measure.map_map measurable_snd hpair, e, Measure.map_id]
  · rw [Measure.map_apply hpair (hM ρ).compl]
    exact hbad

/-- **UpMatchTV from a kernel lift.** The changed pass follows the far lift of the original records
and then resumes with fresh noise (the extra arc). So the natural lift is a Markov kernel `Ψ` from
original records to changed records, and the coupling is the swapped composition-product. -/
theorem upMatchTV_of_kernelLift (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    {M : ℝ → Set (UpData × UpData)} (hM : ∀ ρ, MeasurableSet (M ρ))
    (hlift : ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 →
      (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) → Tendsto c atTop atTop →
      ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∃ Ψ : ProbabilityTheory.Kernel UpData UpData, ProbabilityTheory.IsMarkovKernel Ψ ∧
          N8_2TV.TVLe (upLaw k (w.changeTop (c n))) ((upLaw k w).bind Ψ) (ENNReal.ofReal ε) ∧
          ∫⁻ l, Ψ l {l' | (l', l) ∉ M ρ} ∂(upLaw k w) ≤ ENNReal.ofReal ε) :
    UpMatchTV k M := by
  intro w c hw ht hc hcl ρ hρ ε hε
  filter_upwards [hlift w c hw ht hc hcl ρ hρ ε hε] with n hn
  obtain ⟨Ψ, hΨ, htv, hbad⟩ := hn
  haveI := hΨ
  haveI : IsProbabilityMeasure ((passWord k .left w).field k) := (h73 k .left w hk hw).2.1
  haveI hprob : IsProbabilityMeasure (upLaw k w) := by
    unfold upLaw
    infer_instance
  refine ⟨((upLaw k w).compProd Ψ).map Prod.swap, inferInstance, ?_, ?_, ?_⟩
  · show N8_2TV.TVLe _ (Measure.fst (((upLaw k w).compProd Ψ).map Prod.swap)) _
    rw [Measure.fst_map_swap, Measure.snd_compProd]
    exact htv
  · show Measure.snd (((upLaw k w).compProd Ψ).map Prod.swap) = _
    rw [Measure.snd_map_swap, Measure.fst_compProd]
  · rw [Measure.map_apply measurable_swap (hM ρ).compl,
      Measure.compProd_apply (measurable_swap (hM ρ).compl)]
    exact hbad

/-- The reading kernel is a probability kernel at every record. -/
theorem isProbabilityMeasure_readKernel {k : ℝ}
    (hprob : ∀ w : Word, IsProbabilityMeasure (w.field k))
    {Φ : UpData × HField → Curve} (hΦ : Measurable Φ) (r : UpData) :
    IsProbabilityMeasure (readKernel k Φ r) := by
  haveI := hprob (passWord k r.2.2.1 r.2.2.2)
  unfold readKernel
  infer_instance

/-- **NearTop from the reading, N1's word facts, the TV record match and the downward match.** -/
theorem nearTop_of_matchTV (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    (hmeas : N8_2Root.PassesMeasurable k)
    (hPW : Measurable fun p : Side × Wall => passWord k p.1 p.2)
    (hF : Measurable fun w : Word => w.field k)
    (hprob : ∀ w : Word, IsProbabilityMeasure (w.field k))
    {Φ : UpData × HField → Curve} (hΦ : Measurable Φ)
    (hae : ∀ u : Wall, u.valid → ∀ᵐ h ∂(passWord k .left u).field k,
      (bothPasses k .left u h).2 = Φ (upData k u h, (upPass k .left u h).noise))
    {M : ℝ → Set (UpData × UpData)} (hM : ∀ ρ, MeasurableSet (M ρ))
    (hup : UpMatchTV k M) (hdown : DownMatch k (readKernel k Φ) M) :
    N8_2Root.NearTop k :=
  nearTop_of_readingTV h73 hk hmeas hΦ hae
    (N8_2ReadMeas.measurable_readKernel hPW hF hprob hΦ)
    (recordNearTV_of_match hM (isProbabilityMeasure_readKernel hprob hΦ) hup hdown)

end IGBlueprint.Lib.N8_2Match
