import IGBlueprint.Lib.N27_1CollarRoute
import IGBlueprint.Lib.N27_1RefLaw

/-! Node 27.1 (board draft, igc-c2): **Part B for boundary caps: steps 3–5 as one premise, step 6
proved.**

`CollarLaw k` states what better/27.1 steps 3–5 supply for each sequence test (`SumLower`'s
quantifiers):
* a Markov conditional kernel `K` of the rays given the field, fresh labels `jf` and success
  events `A n`, with the structural clauses of `SumLower`;
* (step 4, equivalence) a collar map `col : Ω → Fld hWin` (the field in the fixed collar chart,
  common angle removed, bank normalized to the constant `mb`) whose law on an event `E` is
  absolutely continuous with respect to `gffLaw hWin (fun _ => mb)` **on the field near a region
  `R`** only, i.e. on the σ-algebra `nearFld R`;
* (step 5, locality) on `E`, the `n`-th conditional success probability is `p n (col x)`, with
  `p n` measurable for the field near `D n ⊆ R`; the `D n` decrease and approach the bank
  (the half-disks of radius `3 y_n` at `x_n`);
* (step 3 and scaling) under the reference law the means of `p n` are at least `c > 0`;
* on the hypotheses of the test, `x ∈ E` and a success is a trial.

Step 6 is `RefLaw.ae_tsum_eq_top_gffLaw` (zero–one law from the Dirichlet coordinates), and
`sumLower_of_collarLaw` gives `SumLower k`, hence `ShrinkingTrials k`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace CollarLaw

open LQGMetric CollarRoute RefLaw RefGen

theorem nearFld_mono {D D' : Set ℂ} (h : D ⊆ D') : nearFld D ≤ nearFld D' :=
  iSup₂_le fun ψ hψ => le_iSup₂_of_le (f := fun (ψ : TestOn hWin)
    (_ : ∀ x, x ∉ D' → ψ x = 0) => MeasurableSpace.comap (fun T : Fld hWin => T ψ) inferInstance)
    ψ (fun x hx => hψ x fun hD => hx (h hD)) le_rfl

/-- **The divergence pulled back along a collar map that is equivalent near `R` only.** -/
theorem ae_tsum_of_collar_local {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    {col : Ω → Fld hWin} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) {R : Set ℂ}
    (hac : ∀ B, MeasurableSet[nearFld R] B → gffLaw hWin m B = 0 → P (E ∩ col ⁻¹' B) = 0)
    {D : ℕ → Set ℂ} (hDa : Antitone D) (hD : ∀ δ > 0, ∃ n, ∀ z ∈ D n, z.im < δ) (hDR : D 0 ⊆ R)
    {p : ℕ → Fld hWin → ℝ≥0∞} (hpm : ∀ n, Measurable[nearFld (D n)] (p n))
    (hp1 : ∀ n T, p n T ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ n, c ≤ ∫⁻ T, p n T ∂gffLaw hWin m)
    {q : ℕ → Ω → ℝ≥0∞} (hq : ∀ n, ∀ᵐ x ∂P, x ∈ E → q n x = p n (col x)) :
    ∀ᵐ x ∂P, x ∈ E → ∑' n, q n x = ∞ := by
  have hTa : Antitone fun n => nearFld (D n) := fun _ _ h => nearFld_mono (hDa h)
  have hS : MeasurableSet[nearFld R] {T : Fld hWin | ∑' n, p n T = ∞} :=
    nearFld_mono hDR _ (iInf_le (fun n => nearFld (D n)) 0 _
      (TailZeroOne.measurableSet_tail_tsum hTa hpm hp1))
  have hQ : ∀ᵐ T ∂gffLaw hWin m, ∑' n, p n T = ∞ :=
    ae_tsum_eq_top_gffLaw hm hDa hD hpm hp1 hc0 hc Measure.AbsolutelyContinuous.rfl
  have h0 : P (E ∩ col ⁻¹' {T : Fld hWin | ∑' n, p n T = ∞}ᶜ) = 0 :=
    hac _ hS.compl (ae_iff.1 hQ)
  have hX : ∀ᵐ x ∂P, x ∈ E → ∑' n, p n (col x) = ∞ := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [mem_setOf_eq, not_imp] at hx
    exact ⟨hx.1, hx.2⟩
  have hq' : ∀ᵐ x ∂P, ∀ n, x ∈ E → q n x = p n (col x) := ae_all_iff.2 hq
  filter_upwards [hX, hq'] with x hx hqx hxE
  rw [tsum_congr fun n => hqx n hxE]
  exact hx hxE

/-- **better/27.1 steps 3–5 for boundary caps, as one premise.** -/
def CollarLaw (k : ℝ) : Prop :=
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
        (E : Set Ω) (col : Ω → Fld hWin) (mb : ℝ) (R : Set ℂ) (D : ℕ → Set ℂ)
        (p : ℕ → Fld hWin → ℝ≥0∞) (c : ℝ≥0∞),
        IsMarkovKernel K ∧ Given P h γ K ∧
        (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) ∧
        (∀ n, Measurable fun r => jf r n) ∧ (∀ r n, jf r n ≠ 0) ∧
        (∀ r, Function.Injective (jf r)) ∧ (∀ n, MeasurableSet (A n)) ∧
        (∀ B, MeasurableSet[nearFld R] B → gffLaw hWin (fun _ => mb) B = 0 →
          P (E ∩ col ⁻¹' B) = 0) ∧
        Antitone D ∧ (∀ δ > 0, ∃ n, ∀ z ∈ D n, z.im < δ) ∧ D 0 ⊆ R ∧
        (∀ n, Measurable[nearFld (D n)] (p n)) ∧ (∀ n T, p n T ≤ 1) ∧ c ≠ 0 ∧
        (∀ n, c ≤ ∫⁻ T, p n T ∂gffLaw hWin (fun _ => mb)) ∧
        (∀ n, ∀ᵐ x ∂P, x ∈ E →
          K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} = p n (col x)) ∧
        (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
          (a x 0).pos (s x) ≠ z 0 →
          Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
          (a x 0).approaching (s x) e (z ∘ i x) →
          x ∈ E ∧ ∀ n, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
            (a x 0).trial (a x (i x n)) k e (T x)
              (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1))))

/-- **`SumLower` from steps 3–5** (step 6 is proved). -/
theorem sumLower_of_collarLaw {k : ℝ} (hL : CollarLaw k) : SumLower k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, A, E, col, mb, R, D, p, c, hK, hG, hindep, hjm, hj0, hjinj, hA, hac, hDa, hD,
    hDR, hpm, hp1, hc0, hc, hq, hhyp⟩ := hL b P z θ h γ hfam T s i e hind hrec j
  refine ⟨K, jf, A, hK, hG, hindep, hjm, hj0, hjinj, hA, ?_⟩
  have hsum := ae_tsum_of_collar_local (locallyIntegrableOn_const mb) hac hDa hD hDR hpm hp1
    hc0 hc hq
  filter_upwards [hsum, hhyp] with x hs hh h1 h2 h3 h4 h5 h6
  obtain ⟨hxE, htr⟩ := hh h1 h2 h3 h4 h5 h6
  exact ⟨hs hxE, htr⟩

theorem trialBound_of_collarLaw {k : ℝ} (hL : CollarLaw k) : TrialBound k :=
  trialBound_of_sumLower (sumLower_of_collarLaw hL)

theorem shrinkingTrials_of_collarLaw {k : ℝ} (hL : CollarLaw k) : ShrinkingTrials k :=
  shrinkingTrials_of_sumLower (sumLower_of_collarLaw hL)

end CollarLaw

end IGBlueprint.Lib.N27_1
