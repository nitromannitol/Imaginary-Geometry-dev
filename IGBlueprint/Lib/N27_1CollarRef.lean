import IGBlueprint.Lib.N27_1CollarScaled
import IGBlueprint.Lib.N27_1RefSucc
import IGBlueprint.Lib.N27_1AssemblyCollar

/-! Node 27.1 (board draft, igc-c2): **Part B, recordwise.** `CollarRef k` is the Part B premise
with the marked receiver fixed first (IG.tex 11108–15, 11139–45; ig-astra-b, STUCK/27.1 of
22 Dec). The access chart of the record `r` sends the selected seeds to `xs r n + i ys r n`, so
the affine parameters depend on the record. Fitting the caps, staying in the requested ball and
locality hold only eventually in `n` (`Passage.approaching` allows a finite prefix of far seeds).

Clauses (record space `Rc`, record `rc`, fixed collar region `R`, measurable reading `ps`):
* (S4a, record-conditional on the fixed region `R`) every set `B ⊆ Rc × Fld hWin` measurable for
  `mR ⊗ nearFld R` whose record sections are null for the reference law has `P (E ∩ (rc, col)⁻¹ B)
  = 0`. The unconditional clause (`B = Rc × B₀`) is not enough once the charts depend on the record:
  a record that sees the collar field could place the seeds where the success probabilities are
  summable.
* (S5, locality) on `E`, the `n`-th conditional success probability is eventually `ps n (rc x, col x)`,
  with `ps n` measurable for `mR ⊗ nearFld R`. This joint measurability is what makes the bad event
  measurable. Measurability of `xs, ys` in the record is not enough, because the pulled-back field
  is not jointly measurable in the chart parameters for a general field.
* (scaling) for each record `r`, `ys r → 0`, and eventually `ps n (r, ·)` is the reference success
  probability `refSucc` of the field rescaled by `w ↦ xs r n + ys r n w`, a.e. for the reference
  law.
* on the hypotheses of the test, `x ∈ E` and eventually a success is a trial.

**`n27_1_of_collarRef`** proves the frozen goal from Part A and `CollarRef k` by the bad-event
argument. For each record the reference divergence (`RefLaw.ae_tsum_eq_top_gffLaw`, with the late
sets of `xs r`, `ys r`) makes the section of `Bad = {∑ min (ps n) 1 < ∞}` null, so S4a makes `Bad` null
on `E`. Eventual equality keeps the divergence (`tsum_eq_top_of_eventuallyEq`), and the frequent
successes of the fibre Borel–Cantelli lemma become trials eventually (`ballTrials_of_sumLowerEv`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace CollarRef

open LQGMetric CollarRoute RefLaw CollarLaw RefScale CollarScaled RefSucc
open InteractingSLE.Chart (pullField)

/-- Eventually equal sequences with finite terms diverge together. -/
theorem tsum_eq_top_of_eventuallyEq {f g : ℕ → ℝ≥0∞} (hg : ∀ n, g n ≠ ∞)
    (hfg : ∀ᶠ n in atTop, f n = g n) (h : ∑' n, g n = ∞) : ∑' n, f n = ∞ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfg
  have hsplit := (ENNReal.summable (f := fun n => g (n + N))).sum_add_tsum_nat_add'
  rw [h] at hsplit
  have hfin : ∑ i ∈ Finset.range N, g i ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ => hg i
  have htail : ∑' i, g (i + N) = ∞ := by
    by_contra hne
    exact ENNReal.add_ne_top.2 ⟨hfin, hne⟩ hsplit
  have hle : ∑' i, f (i + N) ≤ ∑' n, f n :=
    ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) f
  rw [tsum_congr fun i => hN (i + N) (Nat.le_add_left N i), htail] at hle
  exact top_le_iff.1 hle

/-- **The divergent-sum form with an eventual link.** As `SumLower`, but a success need only be a
trial eventually. -/
def SumLowerEv (k : ℝ) : Prop :=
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
            ∀ᶠ n in atTop, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
              (a x 0).trial (a x (i x n)) k e (T x)
                (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1))))

/-- **The ball test from the eventual-link form** (fibre Borel–Cantelli with the canonical good
set; the frequent successes are eventually trials). -/
theorem ballTrials_of_sumLowerEv {k : ℝ} (hL : SumLowerEv k) : BallTrials k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, A, hK, hG, hindep, hjm, hj0, hjinj, hA, hsum⟩ :=
    hL b P z θ h γ hfam T s i e hind hrec j
  haveI := hK
  rcases isEmpty_or_nonempty Ω with hΩ | hΩne
  · exact Eventually.of_forall fun x => isEmptyElim x
  obtain ⟨x₀⟩ := hΩne
  haveI : Nonempty Ray := ⟨γ x₀ 0⟩
  haveI : IsProbabilityMeasure P := hfam.2.2.1
  have H := ae_frequently_of_independentOver hG hindep (fun _ => jf) (fun _ => hjm)
    (fun _ => hj0) (fun _ => hjinj) (goodSet K jf A) (measurableSet_goodSet K hjm hA)
    (fun _ => A) (fun _ => hA) (measurableSet_goodEvent K hjm hA)
    (Eventually.of_forall fun g r hr => hr)
  filter_upwards [H, hsum] with x hx hs h1 h2 h3 h4 h5 h6
  obtain ⟨hgood, hsel⟩ := hs h1 h2 h3 h4 h5 h6
  exact ((hx hgood).and_eventually hsel).mono fun n hn => hn.2 hn.1

theorem shrinkingTrials_of_sumLowerEv {k : ℝ} (hL : SumLowerEv k) : ShrinkingTrials k :=
  shrinkingTrials_of_ballTrials (ballTrials_of_sumLowerEv hL)

/-- **The reference divergence at one record**: for fixed affine parameters with scales tending to
zero, the rescaled reference success probabilities diverge almost surely for the reference law. -/
theorem ae_tsum_ref (mb : ℝ) {xs ys : ℕ → ℝ} (hys : ∀ n, 0 < ys n)
    (hy0 : Tendsto ys atTop (𝓝 0)) {D₁ : Set ℂ} {M : ℝ} (hM : ∀ w ∈ D₁, w.im < M)
    {p₁ : Fld hWin → ℝ≥0∞} (hp₁ : Measurable[nearFld D₁] p₁) (hp1 : ∀ T, p₁ T ≤ 1)
    (hc0 : ∫⁻ T, p₁ T ∂gffLaw hWin (fun _ => mb) ≠ 0) :
    ∀ᵐ T ∂gffLaw hWin (fun _ => mb),
      ∑' n, p₁ (pullField (isConformal_affChart (xs n) (hys n)) T) = ∞ :=
  ae_tsum_eq_top_gffLaw (locallyIntegrableOn_const mb) (antitone_lateSet xs ys D₁)
    (lateSet_im hys hy0 hM)
    (fun n => (refMean_affChart mb (x := xs n) (hys n) hp₁).1.mono
      (nearFld_mono (subset_lateSet xs ys D₁ n)) le_rfl)
    (fun n T => hp1 _) hc0 (fun n => (refMean_affChart mb (x := xs n) (hys n) hp₁).2.ge)
    Measure.AbsolutelyContinuous.rfl

/-- **Part B premise, recordwise** (S4a record-conditional on a fixed region, S5 eventual with a
jointly measurable reading, scaling per record, success ⇒ trial eventually). -/
def CollarRef (k : ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ j : ℕ, ∃ (K : Kernel (Fld b.U) (ℕ → Ray)) (jf : Ray → ℕ → ℕ) (A : ℕ → Set (Ray × Ray))
        (E : Set Ω) (col : Ω → Fld hWin) (e' : Side) (δ : ℝ) (R : Set ℂ)
        (Rc : Type) (mR : MeasurableSpace Rc) (rc : Ω → Rc) (xs ys : Rc → ℕ → ℝ)
        (hys : ∀ r n, 0 < ys r n) (D₁ : Set ℂ) (M : ℝ) (ps : ℕ → Rc × Fld hWin → ℝ≥0∞),
        0 < δ ∧ δ ≤ 2 ∧
        IsMarkovKernel K ∧ Given P h γ K ∧
        (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) ∧
        (∀ n, Measurable fun r => jf r n) ∧ (∀ r n, jf r n ≠ 0) ∧
        (∀ r, Function.Injective (jf r)) ∧ (∀ n, MeasurableSet (A n)) ∧
        (∀ B : Set (Rc × Fld hWin), MeasurableSet[mR.prod (nearFld R)] B →
          (∀ r, gffLaw hWin (fun _ => e'.sign * lam k) {T | (r, T) ∈ B} = 0) →
          P (E ∩ {x | (rc x, col x) ∈ B}) = 0) ∧
        (∀ n, Measurable[mR.prod (nearFld R)] (ps n)) ∧
        (∀ᵐ x ∂P, x ∈ E → ∀ᶠ n in atTop,
          K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} = ps n (rc x, col x)) ∧
        (∀ r, Tendsto (ys r) atTop (𝓝 0)) ∧ (∀ w ∈ D₁, w.im < M) ∧
        (∀ r, ∀ᶠ n in atTop, ∀ᵐ T ∂gffLaw hWin (fun _ => e'.sign * lam k),
          ps n (r, T) = refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁
            (pullField (isConformal_affChart (xs r n) (hys r n)) T)) ∧
        (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
          (a x 0).pos (s x) ≠ z 0 →
          Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
          (a x 0).approaching (s x) e (z ∘ i x) →
          x ∈ E ∧ ∀ᶠ n in atTop, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
            (a x 0).trial (a x (i x n)) k e (T x)
              (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1))))

/-- **The bad-event argument**: under `H22` and Part A, `CollarRef k` gives the eventual-link
divergent-sum form. -/
theorem sumLowerEv_of_collarRef (h22 : H22) {k : ℝ} (hk : flowing k)
    (hA : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ))
    (hR : CollarRef k) : SumLowerEv k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, A, E, col, e', δ, R, Rc, mR, rc, xs, ys, hys, D₁, M, ps, hδ, hδ2, hK, hG,
    hindep, hjm, hj0, hjinj, hAm, hac, hpsm, hq, hy0, hM, hsec, hhyp⟩ :=
    hR b P z θ h γ hfam T s i e hind hrec j
  haveI := hK
  set p₁ := refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁ with hp₁def
  obtain ⟨hp, hp1, -⟩ := refSucc_spec h22 hk e' (wallSet k e' (Ioo (-δ) δ)) D₁
  have hc0 := lintegral_refSucc_ne_zero h22 hk (hA e' δ hδ hδ2) D₁
  set Bad : Set (Rc × Fld hWin) := {q | ∑' n, min (ps n q) 1 ≠ ∞} with hBad
  have hBm : MeasurableSet[mR.prod (nearFld R)] Bad :=
    ((Measurable.ennreal_tsum fun n => (hpsm n).min measurable_const)
      (measurableSet_singleton ∞)).compl
  have hsec0 : ∀ r, gffLaw hWin (fun _ => e'.sign * lam k) {T | (r, T) ∈ Bad} = 0 := by
    intro r
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hsec r)
    have hall : ∀ᵐ T ∂gffLaw hWin (fun _ => e'.sign * lam k), ∀ n, N ≤ n →
        ps n (r, T) = p₁ (pullField (isConformal_affChart (xs r n) (hys r n)) T) := by
      rw [ae_all_iff]
      intro n
      by_cases hn : N ≤ n
      · filter_upwards [hN n hn] with T hT _ using hT
      · exact Eventually.of_forall fun T h' => absurd h' hn
    have hgoodT : ∀ᵐ T ∂gffLaw hWin (fun _ => e'.sign * lam k), (r, T) ∉ Bad := by
      filter_upwards [ae_tsum_ref (e'.sign * lam k) (hys r) (hy0 r) hM hp hp1 hc0, hall]
        with T hT hTN
      simp only [hBad, mem_setOf_eq, not_not]
      refine tsum_eq_top_of_eventuallyEq (fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (hp1 _))
        (eventually_atTop.2 ⟨N, fun n hn => ?_⟩) hT
      rw [hTN n hn]
      exact min_eq_left (hp1 _)
    exact measure_mono_null (fun T hT => not_not.2 hT) (ae_iff.1 hgoodT)
  have hnull := hac Bad hBm hsec0
  have hgood : ∀ᵐ x ∂P, x ∈ E → (rc x, col x) ∉ Bad := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    simp only [mem_setOf_eq, not_imp, not_not] at hx
    exact hx
  refine ⟨K, jf, A, hK, hG, hindep, hjm, hj0, hjinj, hAm, ?_⟩
  filter_upwards [hgood, hq, hhyp] with x hgx hqx hh h1 h2 h3 h4 h5 h6
  obtain ⟨hxE, htr⟩ := hh h1 h2 h3 h4 h5 h6
  refine ⟨?_, htr⟩
  have hB := hgx hxE
  simp only [hBad, mem_setOf_eq, not_not] at hB
  refine tsum_eq_top_of_eventuallyEq
    (fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    ((hqx hxE).mono fun n hn => ?_) hB
  rw [← hn]
  exact (min_eq_left prob_le_one).symm

/-- **Node 27.1 from Part A and the recordwise Part B premise `CollarRef`.** -/
theorem n27_1_of_collarRef (h22 : H22) {k : ℝ} (hk : flowing k)
    (hA : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ))
    (hR : CollarRef k) : Goal k :=
  n27_1_of_parts hA (shrinkingTrials_of_sumLowerEv (sumLowerEv_of_collarRef h22 hk hA hR))

end CollarRef

end IGBlueprint.Lib.N27_1
