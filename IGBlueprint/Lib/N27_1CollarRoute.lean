import IGBlueprint.Lib.N27_1Bridge
import IGBlueprint.Lib.N27_1TailZeroOne

/-! Node 27.1 (board draft, igc-c2): **Part B for boundary caps, the interface of the equivalence
route.**

`SumLower k` asks, on the hypotheses of the sequence test, for a Markov conditional kernel `K` of
the rays given the field, labels `jf` and success events `A n`, such that almost surely the
conditional success probabilities of the receiver diverge and a success is a trial. With the
canonical good set `goodSet K jf A` (`Bridge`), this is `TrialBound`
(`trialBound_of_sumLower`), hence `ShrinkingTrials` (`shrinkingTrials_of_sumLower`).

The divergence is the paper's step 6. `ae_tsum_of_collar` pulls it back from a reference law `Q`
of a collar field (`TailZeroOne.ae_tsum_eq_top_of_ac`):
* the law of the collar field `col` on a measurable event `E` is `≪ Q` (step 4, equivalence);
* on `E`, the `n`-th conditional success probability is `p n ∘ col` (locality, step 5), with `p n`
  measurable for an antitone family `T n` (late collar restrictions);
* under `Q`, the means of `p n` are at least `c > 0` (scaling and step 3), and a directed family
  generating the tail is eventually independent of `T n` (the Gaussian pairing of late
  restrictions with fixed smooth coordinates is zero). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

namespace CollarRoute

/-- **The divergent-sum form of the sequence test.** -/
def SumLower (k : ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ j : ℕ, ∃ (K : Kernel (Fld b.U) (ℕ → Ray)) (jf : Ray → ℕ → ℕ) (A : ℕ → Set (Ray × Ray)),
        IsMarkovKernel K ∧ Given P h γ K ∧
        (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) ∧
        (∀ n, Measurable fun r => jf r n) ∧ (∀ r n, jf r n ≠ 0) ∧
        (∀ r, Function.Injective (jf r)) ∧ (∀ n, MeasurableSet (A n)) ∧
        (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
          (a x 0).pos (s x) ≠ z 0 →
          Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
          (a x 0).approaching (s x) e (z ∘ i x) →
          (∑' n, K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} = ∞) ∧
            ∀ n, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
              (a x 0).trial (a x (i x n)) k e (T x)
                (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1))))

/-- **`TrialBound` from the divergent-sum form**, with the canonical good set. -/
theorem trialBound_of_sumLower {k : ℝ} (hL : SumLower k) : TrialBound k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, A, hK, hG, hindep, hjm, hj0, hjinj, hA, hsum⟩ :=
    hL b P z θ h γ hfam T s i e hind hrec j
  haveI := hK
  refine ⟨K, jf, goodSet K jf A, A, hG, hindep, hjm, hj0, hjinj,
    measurableSet_goodSet K hjm hA, hA, measurableSet_goodEvent K hjm hA, ?_,
    Eventually.of_forall fun g r hr => hr⟩
  filter_upwards [hsum] with x hs h1 h2 h3 h4 h5 h6
  exact hs h1 h2 h3 h4 h5 h6

theorem shrinkingTrials_of_sumLower {k : ℝ} (hL : SumLower k) : ShrinkingTrials k :=
  shrinkingTrials_of_trialBound (trialBound_of_sumLower hL)

/-- **The divergence pulled back from a reference collar law.** -/
theorem ae_tsum_of_collar {Ω Y : Type} [MeasurableSpace Ω] {mY : MeasurableSpace Y}
    {P : Measure Ω} {E : Set Ω} (hE : MeasurableSet E) {col : Ω → Y} (hcol : Measurable col)
    {Q : Measure Y} [IsProbabilityMeasure Q] (hac : (P.restrict E).map col ≪ Q)
    {ι : Type} {m : ι → MeasurableSpace Y} (hm : Directed (· ≤ ·) m) (hmle : ∀ i, m i ≤ mY)
    {Tn : ℕ → MeasurableSpace Y} (hT : ∀ n, Tn n ≤ mY) (hTa : Antitone Tn)
    (hind : ∀ i, ∃ n, Indep (m i) (Tn n) Q) (hgen : (⨅ n, Tn n) ≤ ⨆ i, m i)
    {p : ℕ → Y → ℝ≥0∞} (hpm : ∀ n, Measurable[Tn n] (p n)) (hp1 : ∀ n y, p n y ≤ 1)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ y, p n y ∂Q)
    {q : ℕ → Ω → ℝ≥0∞} (hq : ∀ n, ∀ᵐ x ∂P, x ∈ E → q n x = p n (col x)) :
    ∀ᵐ x ∂P, x ∈ E → ∑' n, q n x = ∞ := by
  have hY := TailZeroOne.ae_tsum_eq_top_of_ac hm hmle hT hTa hind hgen hpm hp1 hc0 hc hac
  have hS : MeasurableSet {y : Y | ∑' n, p n y = ∞} :=
    (Measurable.ennreal_tsum fun n => (hpm n).mono (hT n) le_rfl) (measurableSet_singleton ∞)
  have hX : ∀ᵐ x ∂P.restrict E, ∑' n, p n (col x) = ∞ := (ae_map_iff hcol.aemeasurable hS).1 hY
  have hX' : ∀ᵐ x ∂P, x ∈ E → ∑' n, p n (col x) = ∞ := (ae_restrict_iff' hE).1 hX
  have hq' : ∀ᵐ x ∂P, ∀ n, x ∈ E → q n x = p n (col x) := ae_all_iff.2 hq
  filter_upwards [hX', hq'] with x hx hqx hxE
  rw [tsum_congr fun n => hqx n hxE]
  exact hx hxE

end CollarRoute

end IGBlueprint.Lib.N27_1
