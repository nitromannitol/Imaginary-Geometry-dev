import IGBlueprint.Lib.N27_1CollarScaled
import IGBlueprint.Lib.N27_1RefSucc
import IGBlueprint.Lib.N27_1AssemblyCollar

/-! Node 27.1 (board draft, igc-c2): **Part B with the unit-scale success probability fixed by
Part A (step S3 done).** `CollarRef k` is `CollarScaled k` with the success probability
`p₁` no longer free. It is the reference success probability `refSucc k e' (wallSet k e' J) D₁`
of the `WallTrial` law (`N27_1RefSucc`), for a window `J = (-δ, δ)`, `0 < δ ≤ 2`, and the
reference mean is `e'.sign * lam k`. The remaining premises are:
* (S4a) the clause on null sets of the field near `R` (the record-conditional collar law,
  cut as a separate task);
* (S5) the locality clause, which says that the conditional trial probability at scale `n` is
  `refSucc` at the collar field read through the affine chart (w3, after 24.3).
* **`collarScaled_of_collarRef`**: under `H22` and Part A, `CollarRef k` gives `CollarScaled k`.
  The measurability, the bound `≤ 1` and the nonzero reference mean of `p₁` are
  `RefSucc.refSucc_spec` and `RefSucc.lintegral_refSucc_ne_zero`.
* **`n27_1_of_collarRef`**: the frozen goal from Part A and `CollarRef k`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace CollarRef

open LQGMetric CollarRoute RefLaw CollarLaw RefScale CollarScaled RefSucc
open InteractingSLE.Chart (pullField)

/-- **Part B premise with the canonical unit-scale success probability.** -/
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
        (E : Set Ω) (col : Ω → Fld hWin) (e' : Side) (δ : ℝ) (R : Set ℂ) (xs ys : ℕ → ℝ)
        (hys : ∀ n, 0 < ys n) (D₁ : Set ℂ) (M : ℝ),
        0 < δ ∧ δ ≤ 2 ∧
        IsMarkovKernel K ∧ Given P h γ K ∧
        (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) ∧
        (∀ n, Measurable fun r => jf r n) ∧ (∀ r n, jf r n ≠ 0) ∧
        (∀ r, Function.Injective (jf r)) ∧ (∀ n, MeasurableSet (A n)) ∧
        (∀ B, MeasurableSet[nearFld R] B → gffLaw hWin (fun _ => e'.sign * lam k) B = 0 →
          P (E ∩ col ⁻¹' B) = 0) ∧
        Tendsto ys atTop (𝓝 0) ∧ (∀ w ∈ D₁, w.im < M) ∧
        (∀ n, (affChart (xs n) (ys n)).2.1 '' D₁ ⊆ R) ∧
        (∀ n, ∀ᵐ x ∂P, x ∈ E →
          K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} =
            refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁
              (pullField (isConformal_affChart (xs n) (hys n)) (col x))) ∧
        (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
          (a x 0).pos (s x) ≠ z 0 →
          Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
          (a x 0).approaching (s x) e (z ∘ i x) →
          x ∈ E ∧ ∀ n, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
            (a x 0).trial (a x (i x n)) k e (T x)
              (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1))))

/-- **(S3): Part A fixes the unit-scale success probability.** -/
theorem collarScaled_of_collarRef (h22 : H22) {k : ℝ} (hk : flowing k)
    (hA : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ))
    (hR : CollarRef k) : CollarScaled k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, A, E, col, e', δ, R, xs, ys, hys, D₁, M, hδ, hδ2, hK, hG, hindep, hjm, hj0,
    hjinj, hAm, hac, hy0, hM, hRs, hq, hhyp⟩ := hR b P z θ h γ hfam T s i e hind hrec j
  obtain ⟨hp, hp1, -⟩ := refSucc_spec h22 hk e' (wallSet k e' (Ioo (-δ) δ)) D₁
  exact ⟨K, jf, A, E, col, e'.sign * lam k, R, xs, ys, hys, D₁, M,
    refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁, hK, hG, hindep, hjm, hj0, hjinj, hAm, hac,
    hy0, hM, hRs, hp, hp1, lintegral_refSucc_ne_zero h22 hk (hA e' δ hδ hδ2) D₁, hq, hhyp⟩

/-- **Node 27.1 from Part A and the Part B premise `CollarRef`.** -/
theorem n27_1_of_collarRef (h22 : H22) {k : ℝ} (hk : flowing k)
    (hA : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ))
    (hR : CollarRef k) : Goal k :=
  n27_1_of_collarLaw hA (collarLaw_of_collarScaled (collarScaled_of_collarRef h22 hk hA hR))

end CollarRef

end IGBlueprint.Lib.N27_1
