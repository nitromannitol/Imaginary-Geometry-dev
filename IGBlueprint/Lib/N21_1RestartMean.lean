import IGBlueprint.Lib.N21_1RestartMeanLimit

/-!
# Node 21.1, Fact 6: `ShiftLemma → RestartMean q b C`

Seen in the new disk, the increment of the mean from the record stop to the lifetime is the terminal
stochastic integral of the restarted path.

For fixed tests of the old disk this is `cutSum_tendsto`. The test which the recharted field sees is
random, but it is a function of the record; the joint law of the record and the rest is a
disintegration over the record, so it suffices to argue for one record at a time, with a deterministic
test, approximated by tests of one countable family.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1RestartMean

open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts
open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.N2_3R (incl)

variable {q b C : ℝ} {a : CircleWord} {M : Radial → ℝ≥0 → DiskField} {N : Radial → DiskField}
  {τ : Radial → ℝ≥0}

/-- The increment of the mean is a Borel distribution read from the record and the rest. -/
theorem exists_increment_read (hShift : ShiftLemma) (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed)
    (hM : MeanPath q b C a M) (hN : EndMean q b C a N)
    (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ) :
    ∃ Δ : Rec × Radial → DiskField, Measurable Δ ∧
      ∀ᵐ r ∂(radial q (b/Real.sqrt q) a).restrict {r | (τ r : ℝ≥0∞) < r.life},
        Δ (r.record a (τ r), r.rest (τ r)) = M r (τ r) - N r := by
  have h (n : ℕ) := (cutSum_tendsto hShift hq ha hk hM hN hτ (diskGen n)).exists_seq_tendsto_ae
  choose ns _ hlim using h
  let y (n : ℕ) (p : Rec × Radial) : ℝ := limUnder atTop fun k => cutSum q b (diskGen n) (ns n k) p
  have hy (n : ℕ) : Measurable (y n) := (StronglyMeasurable.limUnder (l := atTop) fun k =>
    (measurable_cutSum q b (diskGen n) (ns n k)).stronglyMeasurable).measurable
  refine ⟨fun p => LQGMetric.pairJInv dWin (diskGenLift fun n => y n p),
    (LQGMetric.measurable_pairJInv dWin).comp (measurable_diskGenLift.comp (Measurable.of_eval hy)), ?_⟩
  filter_upwards [ae_all_iff.2 hlim] with r hr
  have he : (fun n => y n (r.record a (τ r), r.rest (τ r))) = diskGenValues (M r (τ r) - N r) :=
    funext fun n => (hr n).limUnder_eq
  rw [he, diskGenLift_eval, LQGMetric.pairJInv_pairJ]

/-- The statement for one record: `D₀` reads the restarted integrals of the countable family. -/
theorem recharted_eq_of_record (hq : 0 < q) (z : Rec) (hz : z.2.2.ordered ∧ ¬z.2.2.killed)
    {D₀ : Radial → DiskField} (hD : Measurable D₀)
    (hlim : ∀ i, ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧ ∀ᵐ r ∂radial q (b/Real.sqrt q) z.2.2,
      Tendsto (fun k => cutSum q b (winTest i) (ns k) (z, r)) atTop (𝓝 (D₀ r (winTest i))))
    {φ : DiskTest} {J : Radial → ℝ} (hJ : TerminalRead q b z.2.2 φ J) :
    ∀ᵐ r ∂radial q (b/Real.sqrt q) z.2.2,
      pullAdd dWin (radialInv (recW z) z.1) (fun _ => 0) (D₀ r) φ = J r := by
  obtain ⟨ψ, hψ, hpull, i, χ, hχ, hχψ⟩ := exists_pull_approx z φ
  have hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) z.2.2, r ∈ IGBlueprint.Lib.RadTransfer.Cont :=
    (ae_cont_termRead hq hz.1 φ).mono fun r hr => hr.1
  have hI (j : ℕ) : TerminalRead q b z.2.2 (recPush z (χ j)) fun r => D₀ r (winTest (i j)) := by
    obtain ⟨L, hL⟩ := exists_terminal (b := b) hq hz.1 hz.2 (recPush z (χ j))
    obtain ⟨ns, hns, hae⟩ := hlim (i j)
    refine ⟨(LQGMetric.measurable_distOn_apply _).comp hD, hL.2.congr_right (ae_eq_of_subseq hL.2 hns ?_)⟩
    filter_upwards [hae, hcont] with r hr hcr
    refine hr.congr fun k => ?_
    rw [hχ j]
    exact cutSum_eq_radSum q b z (χ j) (ns k) hcr
  have hpush : Tendsto (fun j => recPush z (χ j)) atTop (𝓝 φ) := by
    have h := ((recPush z).continuous.tendsto ψ).comp hχψ
    rw [hψ] at h
    exact h
  obtain ⟨m, hm, hae⟩ := (terminal_tendsto hq hz.1 hz.2 hpush hJ hI).exists_seq_tendsto_ae
  filter_upwards [hae] with r hr
  rw [hpull]
  have h := (((D₀ r).continuous.tendsto _).comp
    (((incl (recDom z) dWin).continuous.tendsto ψ).comp hχψ)).comp hm.tendsto_atTop
  refine tendsto_nhds_unique (h.congr fun j => ?_) hr
  exact congrArg (D₀ r) (hχ (m j)).symm

/-- **Fact 6 of node 21.1.** -/
theorem main (q b C : ℝ) (hq : 0 < q) : ShiftLemma → RestartMean q b C := by
  intro hShift a ha hk M hM N hN τ hτ φ J hJ
  have := isProbabilityMeasure_radial (q := q) (μ := b/Real.sqrt q) hq ha
  have hGiven := radialMarkov_given_all (μ := b/Real.sqrt q) hq ha τ hτ
  obtain ⟨Δ, hΔ, hΔe⟩ := exists_increment_read hShift hq ha hk hM hN hτ
  let ν := (radial q (b/Real.sqrt q) a).restrict {r | (τ r : ℝ≥0∞) < r.life}
  let H (r : Radial) := (r.record a (τ r), r.rest (τ r))
  have hH : AEMeasurable H ν := hGiven.1.prodMk hGiven.2.1
  -- for every fixed test the restarted sums converge on the joint law of the record and the rest
  have hpair (ψ : DiskTest) : TendstoInMeasure (ν.map H) (cutSum q b ψ) atTop (fun p => Δ p ψ) := by
    refine (tendstoInMeasure_map_iff hH (fun n => (measurable_cutSum q b ψ n).aemeasurable)
      ((LQGMetric.measurable_distOn_apply ψ).comp hΔ).aemeasurable).2
        ((cutSum_tendsto hShift hq ha hk hM hN hτ ψ).congr_right ?_)
    filter_upwards [hΔe] with r hr
    exact congrArg (fun h : DiskField => h ψ) hr.symm
  -- so they converge given almost every record
  obtain ⟨κ, _, hκ, hlaw⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hGiven
  have hrec : ∀ i, ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧
      ∀ᵐ z ∂ν.map (fun r => r.record a (τ r)), ∀ᵐ r ∂radial q (b/Real.sqrt q) z.2.2,
        Tendsto (fun k => cutSum q b (winTest i) (ns k) (z, r)) atTop (𝓝 (Δ (z, r) (winTest i))) := by
    intro i
    obtain ⟨ns, hns, hae⟩ := (hpair (winTest i)).exists_seq_tendsto_ae
    refine ⟨ns, hns.tendsto_atTop, ?_⟩
    have hae' := Measure.ae_ae_of_ae_compProd (hlaw ▸ hae)
    filter_upwards [hae', hκ] with z hz hκz
    rwa [hκz] at hz
  choose ns hns hae using hrec
  -- one record at a time
  have hE := IGBlueprint.Lib.N1_1.ae_of_given hGiven (measurableSet_recharted hΔ φ hJ.1) (by
    filter_upwards [ae_cut_good hq ha hk hτ, hJ.2, ae_all_iff.2 hae] with z hz hJz hz'
    exact recharted_eq_of_record hq z hz (hΔ.comp measurable_prodMk_left)
      (fun i => ⟨ns i, hns i, hz' i⟩) hJz)
  filter_upwards [hE, hΔe, ae_restrict_of_ae (ae_cont_termRead (μ := b/Real.sqrt q) hq ha φ)] with r hr hΔr hcr
  have hr' : pullAdd dWin (radialInv (recW (r.record a (τ r))) (r.record a (τ r)).1) (fun _ => 0)
      (Δ (r.record a (τ r), r.rest (τ r))) φ = J (r.record a (τ r), r.rest (τ r)) := hr
  rwa [recInv_record hcr.1.1, hΔr] at hr'

end IGBlueprint.Lib.N21_1RestartMean
