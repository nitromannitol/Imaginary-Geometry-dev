import IGBlueprint.Lib.N8_2Down

/-!
# Node 8.2: matched records and the downward comparison (C1 board draft, not compiled)

`N8_2Down.RecordNear k` couples the upward end data of the changed and original walls and asks for
near downward kernels on a matched set. IG.tex 3263-3298 obtains it in two steps:

* matching the records ("bounded Girsanov ... match the records with probability tending to one";
  "the extra arc shrinks to the top in probability");
* comparing the downward laws "first for fixed common record and then by bounded convergence".

Here both steps are stated for an arbitrary family `M ρ` of measurable matched sets, indexed by a
tolerance `ρ > 0`:

* `UpMatch k M`: for every tolerance the end data couple with unmatched mass tending to zero.
* `DownMatch k M`: for every `ε` some tolerance makes matched kernels `ε`-near, for original records
  in a measurable set of mass `≥ 1 - ε`. This set lets the bound be uniform.
* `recordNear_of_match`: `UpMatch` and `DownMatch` give `RecordNearK` (for any kernel `K` of the
  downward arc given the end data: the literal `downKernel k` or a measurable reading
  `readKernel k Φ`).
* `downMatch_of_levels`: `DownMatch` from measurable increasing levels covering almost every
  original record. This is the "for fixed common record, then bounded convergence" step, which uses
  continuity of the (probability) record law from above.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Split

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Down

/-- The law of the upward end data along a wall. -/
def upLaw (k : ℝ) (u : Wall) : Measure UpData :=
  ((passWord k .left u).field k).map (upData k u)

/-- **Matched records (C1, C2).** For every tolerance `ρ`, the end data of the changed and the
original wall couple with unmatched mass eventually below any `ε`. -/
def UpMatch (k : ℝ) (M : ℝ → Set (UpData × UpData)) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    Tendsto c atTop atTop → ∀ ρ : ℝ, 0 < ρ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ J : Measure (UpData × UpData), IsProbabilityMeasure J ∧
        J.map Prod.fst = upLaw k (w.changeTop (c n)) ∧ J.map Prod.snd = upLaw k w ∧
        J (M ρ)ᶜ ≤ ENNReal.ofReal ε

/-- **The downward comparison at matched records (C3-C6).** For every `ε`, some tolerance makes the
downward kernels of matched pairs `ε`-near, for original records in a measurable set whose
complement has mass at most `ε`. -/
def DownMatch (k : ℝ) (K : UpData → Measure Curve) (M : ℝ → Set (UpData × UpData)) : Prop :=
  ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : Set UpData, MeasurableSet A ∧ upLaw k w Aᶜ ≤ ENNReal.ofReal ε ∧
      ∀ l ∈ M ρ, l.2 ∈ A →
        N8_2Prox.Near ε (ENNReal.ofReal ε) (K l.1) (K l.2)

theorem ofReal_quarter {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) = ENNReal.ofReal (ε / 2) := by
  have h4 : 0 ≤ ε / 4 := by linarith
  rw [← ENNReal.ofReal_add h4 h4]
  congr 1
  ring

/-- **RecordNear from matched records and the matched downward comparison.** -/
theorem recordNear_of_match {k : ℝ} {K : UpData → Measure Curve} {M : ℝ → Set (UpData × UpData)}
    (hM : ∀ ρ, MeasurableSet (M ρ)) (hup : UpMatch k M) (hdown : DownMatch k K M) :
    RecordNearK k K := by
  intro w c hw ht hc hcl ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨ρ, hρ, A, hA, hAc, hnear⟩ := hdown w hw ht (ε / 4) hε4
  filter_upwards [hup w c hw ht hc hcl ρ hρ (ε / 4) hε4] with n hn
  obtain ⟨J, hJ, hJ1, hJ2, hJM⟩ := hn
  have hsnd : J (Prod.snd ⁻¹' Aᶜ) = upLaw k w Aᶜ := by
    rw [← hJ2, Measure.map_apply measurable_snd hA.compl]
  refine ⟨J, M ρ ∩ Prod.snd ⁻¹' A, hJ, (hM ρ).inter (measurable_snd hA), hJ1, hJ2, ?_, ?_⟩
  · have e : (M ρ ∩ Prod.snd ⁻¹' A)ᶜ = (M ρ)ᶜ ∪ Prod.snd ⁻¹' Aᶜ := by
      rw [Set.compl_inter, Set.preimage_compl]
    calc J (M ρ ∩ Prod.snd ⁻¹' A)ᶜ = J ((M ρ)ᶜ ∪ Prod.snd ⁻¹' Aᶜ) := by rw [e]
      _ ≤ J (M ρ)ᶜ + J (Prod.snd ⁻¹' Aᶜ) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          add_le_add hJM (hsnd.le.trans hAc)
      _ = ENNReal.ofReal (ε / 2) := ofReal_quarter hε
  · rintro l ⟨hlM, hlA⟩
    exact N8_2Prox.near_mono (by linarith)
      (ENNReal.ofReal_le_ofReal (by linarith)) (hnear l hlM hlA)

/-- The record law along a valid wall is finite (7.3: the pass field is a probability). -/
theorem isFinite_upLaw (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) {w : Wall}
    (hw : w.valid) : IsFiniteMeasure (upLaw k w) := by
  haveI : IsProbabilityMeasure ((passWord k .left w).field k) := (h73 k .left w hk hw).2.1
  exact Measure.isFiniteMeasure_map _ _

/-- **The downward comparison from levels (for fixed common record, then bounded convergence).**
For each `ε`, measurable increasing levels `A m` of original records cover almost every record,
and at level `m` the tolerance `1/(m+1)` makes matched kernels `ε`-near. Continuity of the finite
record law from above then gives `DownMatch`. -/
theorem downMatch_of_levels (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    {K : UpData → Measure Curve} {M : ℝ → Set (UpData × UpData)}
    (hlev : ∀ w : Wall, w.valid → w.top < 0 → ∀ ε : ℝ, 0 < ε →
      ∃ A : ℕ → Set UpData, (∀ m, MeasurableSet (A m)) ∧ Monotone A ∧
        (∀ᵐ l ∂upLaw k w, ∃ m, l ∈ A m) ∧
        ∀ m : ℕ, ∀ l ∈ M (1 / ((m : ℝ) + 1)), l.2 ∈ A m →
          N8_2Prox.Near ε (ENNReal.ofReal ε) (K l.1) (K l.2)) :
    DownMatch k K M := by
  intro w hw ht ε hε
  obtain ⟨A, hAm, hAmono, hAae, hAnear⟩ := hlev w hw ht ε hε
  haveI := isFinite_upLaw h73 hk hw
  have hanti : Antitone fun m => (A m)ᶜ := fun i j hij => compl_subset_compl.2 (hAmono hij)
  have hlim : Tendsto (fun m => upLaw k w (A m)ᶜ) atTop (𝓝 (upLaw k w (⋂ m, (A m)ᶜ))) :=
    tendsto_measure_iInter_atTop (μ := upLaw k w) (s := fun m => (A m)ᶜ)
      (fun m => (hAm m).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : upLaw k w (⋂ m, (A m)ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hAae)
    intro l hl
    simp only [Set.mem_iInter, Set.mem_compl_iff] at hl
    simp only [Set.mem_setOf_eq, not_exists]
    exact hl
  rw [h0] at hlim
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  refine ⟨1 / ((m : ℝ) + 1), by positivity, A m, hAm m, hm.le, ?_⟩
  exact hAnear m

/-! ### Matching with an approximate changed record law

The changed pass first follows the far lift of the original records and then, after the last
connector, adds the extra arc from the far mark. The natural output of the step comparison
(bounded Girsanov changes of drift, as in 6.1) is a total-variation bound between the changed
record law and a law `J.map Prod.fst` built from the original records. An exact coupling of the
changed law is then not needed. -/

/-- **Resume with an approximate record law.** As `N8_2Prox.near_of_given`, for one everywhere
measurable kernel `K`. The coupling `J` couples a law that is only within `δ` in total variation of
the changed record law (tested by measurable `[0,1]`-valued functions). -/
theorem near_of_given_tv {Ω Ω' H X : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace H] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : Measure Ω} {P' : Measure Ω'} {F : Ω → H} {F' : Ω' → H} {D : Ω → X} {D' : Ω' → X}
    {K : H → Measure X} (hg : Given P F D K) (hg' : Given P' F' D' K) (hKm : Measurable K)
    {J : Measure (H × H)} [IsProbabilityMeasure J]
    (hKp : ∀ᵐ l ∂J.map Prod.fst, IsProbabilityMeasure (K l)) {δ : ℝ≥0∞}
    (htv : ∀ f : H → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
      ∫⁻ x, f x ∂(P'.map F') ≤ ∫⁻ x, f x ∂(J.map Prod.fst) + δ)
    (hJ2 : J.map Prod.snd = P.map F) {G : Set (H × H)} (hG : MeasurableSet G) {ρ : ℝ}
    {η : ℝ≥0∞} (hnear : ∀ l ∈ G, N8_2Prox.Near ρ η (K l.1) (K l.2)) :
    N8_2Prox.Near ρ (δ + (η + J Gᶜ)) (P'.map D') (P.map D) := by
  -- the coupling step, as in `near_of_given`
  have hprob : ∀ᵐ l ∂J, IsProbabilityMeasure (K l.1) :=
    ae_of_ae_map measurable_fst.aemeasurable hKp
  have hind : Measurable (Gᶜ.indicator fun _ : H × H => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hG.compl
  have hmix := N8_2Prox.near_bind J (hKm.comp measurable_fst).aemeasurable
    (hKm.comp measurable_snd).aemeasurable
    (η := fun l => Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) l + η)
    (hind.add measurable_const).aemeasurable (ρ := ρ) (by
      filter_upwards [hprob] with l hl
      by_cases hlG : l ∈ G
      · exact N8_2Prox.near_mono le_rfl le_add_self (hnear l hlG)
      · intro B _
        have e1 : Gᶜ.indicator (fun _ : H × H => (1 : ℝ≥0∞)) l = 1 :=
          Set.indicator_of_mem (show l ∈ Gᶜ from hlG) _
        show K l.1 B ≤ K l.2 (Metric.thickening ρ B) +
          (Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) l + η)
        rw [e1]
        calc K l.1 B ≤ 1 := prob_le_one
          _ ≤ 1 + η := le_self_add
          _ ≤ K l.2 (Metric.thickening ρ B) + (1 + η) := le_add_self)
  have hmass : ∫⁻ l, (Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) l + η) ∂J = η + J Gᶜ := by
    rw [lintegral_add_left hind, lintegral_indicator_const hG.compl, lintegral_const,
      measure_univ, one_mul, mul_one, add_comm]
  rw [hmass, ← N8_2Prox.bind_map_eq measurable_fst hKm.aemeasurable,
    ← N8_2Prox.bind_map_eq measurable_snd hKm.aemeasurable, hJ2,
    ← N8_2Prox.map_eq_bind_of_given hg] at hmix
  -- the total-variation step
  intro B hB
  have hKB : Measurable fun l => K l B := (Measure.measurable_coe hB).comp hKm
  have hf : Measurable fun l => min (K l B) 1 := hKB.min measurable_const
  have htvB : (P'.map D') B ≤ ((J.map Prod.fst).bind K) B + δ := by
    rw [N8_2Prox.map_eq_bind_of_given hg', Measure.bind_apply hB hKm.aemeasurable,
      Measure.bind_apply hB hKm.aemeasurable]
    have e : ∫⁻ l, K l B ∂(P'.map F') = ∫⁻ l, min (K l B) 1 ∂(P'.map F') := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg'.2.2.2.1] with l hl
      exact (min_eq_left prob_le_one).symm
    rw [e]
    calc ∫⁻ l, min (K l B) 1 ∂(P'.map F')
        ≤ ∫⁻ l, min (K l B) 1 ∂(J.map Prod.fst) + δ := htv _ hf fun _ => min_le_right _ _
      _ ≤ ∫⁻ l, K l B ∂(J.map Prod.fst) + δ :=
          add_le_add (lintegral_mono fun l => min_le_left _ _) le_rfl
  calc (P'.map D') B ≤ ((J.map Prod.fst).bind K) B + δ := htvB
    _ ≤ ((P.map D) (Metric.thickening ρ B) + (η + J Gᶜ)) + δ := add_le_add (hmix B hB) le_rfl
    _ = (P.map D) (Metric.thickening ρ B) + (δ + (η + J Gᶜ)) := by ring

/-- **Matched end data with an approximate changed law (open analytic input, C1-C6).** -/
def RecordNearTV (k : ℝ) (K : UpData → Measure Curve) : Prop :=
  ∀ (w : Wall) (c : ℕ → ℝ), w.valid → w.top < 0 → (∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) →
    Tendsto c atTop atTop → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ (J : Measure (UpData × UpData)) (G : Set (UpData × UpData)),
        IsProbabilityMeasure J ∧ MeasurableSet G ∧
        (∀ᵐ l ∂J.map Prod.fst, IsProbabilityMeasure (K l)) ∧
        (∀ f : UpData → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
          ∫⁻ x, f x ∂(upLaw k (w.changeTop (c n))) ≤
            ∫⁻ x, f x ∂(J.map Prod.fst) + ENNReal.ofReal (ε / 4)) ∧
        J.map Prod.snd = upLaw k w ∧
        J Gᶜ ≤ ENNReal.ofReal (ε / 4) ∧
        ∀ l ∈ G, N8_2Prox.Near ε (ENNReal.ofReal (ε / 2)) (K l.1) (K l.2)

/-- **NearTop from the downward conditional laws and approximately matched end data.** -/
theorem nearTop_of_recordsTV {k : ℝ} (hmeas : N8_2Root.PassesMeasurable k)
    {K : UpData → Measure Curve} (hKm : Measurable K)
    (hdown : ∀ u : Wall, u.valid → DownGivenK k u K) (hrec : RecordNearTV k K) :
    N8_2Root.NearTop k := by
  intro w c hw ht hc hcl ε hε
  filter_upwards [hrec w c hw ht hc hcl ε hε] with n hn
  obtain ⟨J, G, hJ, hG, hKp, htv, hJ2, hGc, hnear⟩ := hn
  haveI := hJ
  have hw' : (w.changeTop (c n)).valid := N8_2Wall.changeTop_valid hw (hc n).1 (hc n).2
  rw [map_snd_directWalkLaw hmeas hw', map_snd_directWalkLaw hmeas hw]
  have h := near_of_given_tv (hdown w hw) (hdown _ hw') hKm hKp htv hJ2 hG hnear
  refine N8_2Prox.near_mono le_rfl ?_ h
  have hε4 : 0 ≤ ε / 4 := by linarith
  have hε2 : 0 ≤ ε / 2 := by linarith
  calc ENNReal.ofReal (ε / 4) + (ENNReal.ofReal (ε / 2) + J Gᶜ)
      ≤ ENNReal.ofReal (ε / 4) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4)) :=
        add_le_add le_rfl (add_le_add le_rfl hGc)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε2 hε4,
          ← ENNReal.ofReal_add hε4 (by linarith : (0 : ℝ) ≤ ε / 2 + ε / 4)]
        congr 1
        ring

/-- **NearTop from 7.3, an a.e. reading and approximately matched end data.** The open inputs are
the reading `Φ` (N1's `N7_3OnePass` machinery), the measurability of its kernel in the end data and
`RecordNearTV` (C1-C6). -/
theorem nearTop_of_readingTV (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k)
    (hmeas : N8_2Root.PassesMeasurable k) {Φ : UpData × HField → Curve} (hΦ : Measurable Φ)
    (hae : ∀ u : Wall, u.valid → ∀ᵐ h ∂(passWord k .left u).field k,
      (bothPasses k .left u h).2 = Φ (upData k u h, (upPass k .left u h).noise))
    (hKm : Measurable (readKernel k Φ)) (hrec : RecordNearTV k (readKernel k Φ)) :
    N8_2Root.NearTop k :=
  nearTop_of_recordsTV hmeas hKm (fun u hu => downGivenK_of_ae h73 hk hu hΦ (hae u hu)) hrec

end IGBlueprint.Lib.N8_2Split
