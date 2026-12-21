import IGBlueprint.Lib.N27_1CollarLaw
import IGBlueprint.Lib.N27_1RefScale

/-! Node 27.1 (board draft, igc-c2): **Part B, `CollarLaw` from one unit-scale success
probability read at shrinking scales (better/27.1 step 5, "scale by `w ↦ (w − x_j)/y_j`").**

`CollarScaled k` asks, besides the kernel, labels and success events and the local equivalence
(step 4) of `CollarLaw`, for
* points `x n` and scales `y n > 0` with `y n → 0`, and a set `D₁` of bounded height (the unit
  half-disk of radius three) such that every `x n + y n D₁` lies in the collar region `R`;
* one unit-scale success probability `p₁ ≤ 1` on fields, measurable for the field near `D₁`, with
  positive reference mean (step 3);
* locality at every scale: on `E`, the `n`-th conditional success probability is `p₁` of the
  collar field read in the chart `w ↦ x n + y n w`.

`collarLaw_of_collarScaled` proves the late sets `D n = ⋃_{m ≥ n} (x m + y m D₁)`, the
measurability of the scaled probabilities and their reference means (`RefScale`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace CollarScaled

open LQGMetric CollarRoute RefLaw CollarLaw RefScale
open InteractingSLE.Chart (pullField)

/-- the late sets: all scaled copies from `n` on -/
def lateSet (x y : ℕ → ℝ) (D₁ : Set ℂ) (n : ℕ) : Set ℂ :=
  ⋃ m ≥ n, (affChart (x m) (y m)).2.1 '' D₁

theorem antitone_lateSet (x y : ℕ → ℝ) (D₁ : Set ℂ) : Antitone (lateSet x y D₁) := by
  intro a b hab z hz
  obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 hz
  exact mem_iUnion₂.2 ⟨m, le_trans hab hm, hzm⟩

theorem subset_lateSet (x y : ℕ → ℝ) (D₁ : Set ℂ) (n : ℕ) :
    (affChart (x n) (y n)).2.1 '' D₁ ⊆ lateSet x y D₁ n :=
  fun _ hz => mem_iUnion₂.2 ⟨n, le_refl n, hz⟩

theorem lateSet_im {x y : ℕ → ℝ} (hy : ∀ n, 0 < y n) (hy0 : Tendsto y atTop (𝓝 0))
    {D₁ : Set ℂ} {M : ℝ} (hM : ∀ w ∈ D₁, w.im < M) :
    ∀ δ > 0, ∃ n, ∀ z ∈ lateSet x y D₁ n, z.im < δ := by
  intro δ hδ
  have hM1 : (0 : ℝ) < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((tendsto_order.1 hy0).2 (δ / max M 1) (div_pos hδ hM1))
  refine ⟨n, fun z hz => ?_⟩
  obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 hz
  have h1 := im_lt_of_mem_affChart (hy m) (fun w hw => lt_of_lt_of_le (hM w hw) (le_max_left M 1))
    hzm
  have h2 : y m * max M 1 < δ := by
    have := hn m hm
    rwa [lt_div_iff₀ hM1] at this
  linarith

/-- **`CollarLaw` with one unit-scale success probability at shrinking scales.** -/
def CollarScaled (k : ℝ) : Prop :=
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
        (E : Set Ω) (col : Ω → Fld hWin) (mb : ℝ) (R : Set ℂ) (xs ys : ℕ → ℝ)
        (hys : ∀ n, 0 < ys n) (D₁ : Set ℂ) (M : ℝ) (p₁ : Fld hWin → ℝ≥0∞),
        IsMarkovKernel K ∧ Given P h γ K ∧
        (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) ∧
        (∀ n, Measurable fun r => jf r n) ∧ (∀ r n, jf r n ≠ 0) ∧
        (∀ r, Function.Injective (jf r)) ∧ (∀ n, MeasurableSet (A n)) ∧
        (∀ B, MeasurableSet[nearFld R] B → gffLaw hWin (fun _ => mb) B = 0 →
          P (E ∩ col ⁻¹' B) = 0) ∧
        Tendsto ys atTop (𝓝 0) ∧ (∀ w ∈ D₁, w.im < M) ∧
        (∀ n, (affChart (xs n) (ys n)).2.1 '' D₁ ⊆ R) ∧
        Measurable[nearFld D₁] p₁ ∧ (∀ T, p₁ T ≤ 1) ∧
        ∫⁻ T, p₁ T ∂gffLaw hWin (fun _ => mb) ≠ 0 ∧
        (∀ n, ∀ᵐ x ∂P, x ∈ E →
          K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} =
            p₁ (pullField (isConformal_affChart (xs n) (hys n)) (col x))) ∧
        (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
          (a x 0).pos (s x) ≠ z 0 →
          Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
          (a x 0).approaching (s x) e (z ∘ i x) →
          x ∈ E ∧ ∀ n, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
            (a x 0).trial (a x (i x n)) k e (T x)
              (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1))))

theorem collarLaw_of_collarScaled {k : ℝ} (hL : CollarScaled k) : CollarLaw k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, A, E, col, mb, R, xs, ys, hys, D₁, M, p₁, hK, hG, hindep, hjm, hj0, hjinj, hA,
    hac, hy0, hM, hR, hp₁, hp1, hc0, hq, hhyp⟩ := hL b P z θ h γ hfam T s i e hind hrec j
  refine ⟨K, jf, A, E, col, mb, R, lateSet xs ys D₁,
    fun n T => p₁ (pullField (isConformal_affChart (xs n) (hys n)) T),
    ∫⁻ T, p₁ T ∂gffLaw hWin (fun _ => mb), hK, hG, hindep, hjm, hj0, hjinj, hA, hac,
    antitone_lateSet xs ys D₁, lateSet_im hys hy0 hM, ?_, fun n => ?_, fun n T => hp1 _, hc0,
    fun n => (refMean_affChart mb (x := xs n) (hys n) hp₁).2.ge, hq, hhyp⟩
  · exact iUnion₂_subset fun m _ => hR m
  · exact (refMean_affChart mb (x := xs n) (hys n) hp₁).1.mono
      (nearFld_mono (subset_lateSet xs ys D₁ n)) le_rfl

theorem shrinkingTrials_of_collarScaled {k : ℝ} (hL : CollarScaled k) : ShrinkingTrials k :=
  shrinkingTrials_of_collarLaw (collarLaw_of_collarScaled hL)

end CollarScaled

end IGBlueprint.Lib.N27_1
