import IGBlueprint.Lib.N8_2Match
import IGBlueprint.Lib.N8_2DownCont

/-!
# Node 8.2: the downward match on a full set of records (C1 board draft)

`N8_2Match.recordNearTV_of_match` needs the downward kernels `Near` at every matched pair. Here
`Near` is needed only when the changed record `l.1` lies in a set `S` of full mass under every
changed record law. The mass of `l.1 ∉ S` under the coupling is paid for by the total-variation
bound between the coupling's first marginal and the changed record law.

* `DownMatchOn k K M S`, `FullOnChanged k S`.
* `recordNearTV_of_matchOn`, `nearTop_of_matchTVOn`: the `S`-versions of
  `recordNearTV_of_match` and `nearTop_of_matchTV`.
* `downMatchOn_of_ae_cont`: the weak-continuity route (`N8_2DownCont`) needs the factorization
  `K r = K' (e r)` only for `r ∈ S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2MatchOn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down IGBlueprint.Lib.N8_2Split
  IGBlueprint.Lib.N8_2Match

/-- The downward match, required only when the changed record lies in `S`. -/
def DownMatchOn (k : ℝ) (K : UpData → Measure Curve) (M : ℝ → Set (UpData × UpData))
    (S : Set UpData) : Prop :=
  ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Set UpData, MeasurableSet A ∧ upLaw k w Aᶜ ≤ ENNReal.ofReal ε ∧
      ∀ l ∈ M ρ, l.2 ∈ A → l.1 ∈ S → N8_2Prox.Near ε (ENNReal.ofReal ε) (K l.1) (K l.2)

/-- `S` has full mass under every changed record law. -/
def FullOnChanged (k : ℝ) (S : Set UpData) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    ∀ n, upLaw k (w.changeTop (c n)) S = 1

theorem ofReal_twelfths {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / 12) + ENNReal.ofReal (ε / 12) + ENNReal.ofReal (ε / 12) =
      ENNReal.ofReal (ε / 4) := by
  have h12 : 0 ≤ ε / 12 := by linarith
  rw [← ENNReal.ofReal_add h12 h12, ← ENNReal.ofReal_add (add_nonneg h12 h12) h12]
  congr 1
  ring

/-- **RecordNearTV from the TV record match and the downward match on a full set.** -/
theorem recordNearTV_of_matchOn {k : ℝ} {K : UpData → Measure Curve}
    {M : ℝ → Set (UpData × UpData)} (hM : ∀ ρ, MeasurableSet (M ρ)) {S : Set UpData}
    (hS : MeasurableSet S) (hKp : ∀ l, IsProbabilityMeasure (K l)) (hfull : FullOnChanged k S)
    (hup : UpMatchTV k M) (hdown : DownMatchOn k K M S) : RecordNearTV k K := by
  intro w c hw ht hc hcl ε hε
  have hε12 : 0 < ε / 12 := by linarith
  obtain ⟨ρ, hρ, A, hA, hAc, hnear⟩ := hdown w hw ht (ε / 12) hε12
  filter_upwards [hup w c hw ht hc hcl ρ hρ (ε / 12) hε12] with n hn
  obtain ⟨J, hJ, htv, hJ2, hJM⟩ := hn
  haveI := hJ
  have hsnd : J (Prod.snd ⁻¹' Aᶜ) = upLaw k w Aᶜ := by
    rw [← hJ2, Measure.map_apply measurable_snd hA.compl]
  have hfst : J (Prod.fst ⁻¹' Sᶜ) ≤ ENNReal.ofReal (ε / 12) := by
    have hle1 : ∀ x, S.indicator (1 : UpData → ℝ≥0∞) x ≤ 1 := fun x => by
      by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
    have h0 := htv (S.indicator 1) (measurable_one.indicator hS) hle1
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS, hfull w c hw ht hc n] at h0
    haveI : IsProbabilityMeasure (J.map Prod.fst) :=
      inferInstance
    rw [← Measure.map_apply (μ := J) measurable_fst hS.compl, prob_compl_eq_one_sub hS]
    exact tsub_le_iff_left.2 h0
  refine ⟨J, M ρ ∩ Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' S, hJ,
    ((hM ρ).inter (measurable_snd hA)).inter (measurable_fst hS),
    Filter.Eventually.of_forall fun l => hKp l, ?_, hJ2, ?_, ?_⟩
  · intro f hf hf1
    exact (htv f hf hf1).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))
  · have e : (M ρ ∩ Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' S)ᶜ =
        (M ρ)ᶜ ∪ Prod.snd ⁻¹' Aᶜ ∪ Prod.fst ⁻¹' Sᶜ := by
      rw [Set.compl_inter, Set.compl_inter, Set.preimage_compl, Set.preimage_compl]
    calc J (M ρ ∩ Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' S)ᶜ
        = J ((M ρ)ᶜ ∪ Prod.snd ⁻¹' Aᶜ ∪ Prod.fst ⁻¹' Sᶜ) := by rw [e]
      _ ≤ J ((M ρ)ᶜ ∪ Prod.snd ⁻¹' Aᶜ) + J (Prod.fst ⁻¹' Sᶜ) := measure_union_le _ _
      _ ≤ J (M ρ)ᶜ + J (Prod.snd ⁻¹' Aᶜ) + J (Prod.fst ⁻¹' Sᶜ) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal (ε / 12) + ENNReal.ofReal (ε / 12) + ENNReal.ofReal (ε / 12) :=
          add_le_add (add_le_add hJM (hsnd.le.trans hAc)) hfst
      _ = ENNReal.ofReal (ε / 4) := ofReal_twelfths hε
  · rintro l ⟨⟨hlM, hlA⟩, hlS⟩
    exact N8_2Prox.near_mono (by linarith)
      (ENNReal.ofReal_le_ofReal (by linarith)) (hnear l hlM hlA hlS)

/-- **NearTop from the TV record match and the downward match on a full set.** -/
theorem nearTop_of_matchTVOn (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    (hmeas : N8_2Root.PassesMeasurable k)
    (hPW : Measurable fun p : Side × Wall => passWord k p.1 p.2)
    (hF : Measurable fun w : Word => w.field k)
    (hprob : ∀ w : Word, IsProbabilityMeasure (w.field k))
    {Φ : UpData × HField → Curve} (hΦ : Measurable Φ)
    (hae : ∀ u : Wall, u.valid → ∀ᵐ h ∂(passWord k .left u).field k,
      (bothPasses k .left u h).2 = Φ (upData k u h, (upPass k .left u h).noise))
    {M : ℝ → Set (UpData × UpData)} (hM : ∀ ρ, MeasurableSet (M ρ)) {S : Set UpData}
    (hS : MeasurableSet S) (hfull : FullOnChanged k S)
    (hup : UpMatchTV k M) (hdown : DownMatchOn k (readKernel k Φ) M S) :
    N8_2Root.NearTop k :=
  nearTop_of_readingTV h73 hk hmeas hΦ hae
    (N8_2ReadMeas.measurable_readKernel hPW hF hprob hΦ)
    (recordNearTV_of_matchOn hM hS (isProbabilityMeasure_readKernel hprob hΦ) hfull hup hdown)

/-- **The weak-continuity route with the factorization only on `S`.** If `Kr r = K (e r)` for
`r ∈ S`, `S` has full mass under the original record laws, and `K` is weakly continuous on a
measurable set holding almost every coded record, then `DownMatchOn` holds along `codeClose e`. -/
theorem downMatchOn_of_ae_cont {k : ℝ} {Y : Type} [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (e : UpData → Y)
    (he : Measurable e) {K : Y → Measure Curve} (hK : ∀ y, IsProbabilityMeasure (K y))
    (hfin : ∀ w : Wall, w.valid → IsFiniteMeasure (upLaw k w)) {C : Set Y}
    (hC : MeasurableSet C) (hCc : ∀ y ∈ C, ContinuousAt (N8_2DownCont.toPM K hK) y)
    (hae : ∀ w : Wall, w.valid → w.top < 0 → ∀ᵐ r ∂upLaw k w, e r ∈ C)
    {Kr : UpData → Measure Curve} {S : Set UpData} (hS : MeasurableSet S)
    (hSw : ∀ w : Wall, w.valid → w.top < 0 → upLaw k w Sᶜ = 0)
    (hfac : ∀ r ∈ S, Kr r = K (e r)) :
    DownMatchOn k Kr (N8_2DownCont.codeClose e) S := by
  intro w hw ht ε hε
  obtain ⟨ρ, hρ, A, hA, hAc, hnear⟩ :=
    N8_2DownCont.downMatch_of_ae_cont e he hK hfin hC hCc hae w hw ht ε hε
  refine ⟨ρ, hρ, A ∩ S, hA.inter hS, ?_, fun l hl hl2 hl1 => ?_⟩
  · rw [Set.compl_inter]
    calc upLaw k w (Aᶜ ∪ Sᶜ) ≤ upLaw k w Aᶜ + upLaw k w Sᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε + 0 := add_le_add hAc (le_of_eq (hSw w hw ht))
      _ = ENNReal.ofReal ε := add_zero _
  · rw [hfac l.1 hl1, hfac l.2 hl2.2]
    exact hnear l hl hl2.1

end IGBlueprint.Lib.N8_2MatchOn
