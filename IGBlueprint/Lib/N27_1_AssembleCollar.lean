import IGBlueprint.Lib.N27_1WallRoute
import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1RefNear
import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1_SelectLabels
import IGBlueprint.Lib.N27_1_SelectKernel
import IGBlueprint.Lib.N27_1_LocalToCollar
import IGBlueprint.Lib.N27_1_TrialLink
import IGBlueprint.Lib.N27_1_LabelRegular

/-! 27.1: the collar reference from the remaining collar statement. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open CollarRoute CollarLaw CollarScaled RefSucc
open InteractingSLE.Chart (pullField)

namespace RootCheck

def collarRemaining (k : ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ (K : Kernel (Fld b.U) (ℕ → Ray)) (jf : Ray → ℕ → ℕ),
        IsMarkovKernel K → Given P h γ K →
        (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) →
        (∀ n, Measurable fun r => jf r n) → (∀ r n, jf r n ≠ 0) →
        (∀ r, Function.Injective (jf r)) →
        (∀ᵐ x ∂P, Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) → jf (X x) = i x) →
        ∃ (A : ℕ → Set (Ray × Ray)) (E : Set Ω) (col : Ω → Fld hWin)
          (e' : Side) (δ : ℝ) (R : Set ℂ) (Rc : Type) (mR : MeasurableSpace Rc)
          (rc : Ω → Rc) (xs ys : Rc → ℕ → ℝ) (hp : ∀ r n, 0 < ys r n)
          (D₁ : Set ℂ) (Ob : Window) (ρ : ℝ) (u : Fld hWin → ℝ≥0∞),
          0 < δ ∧ δ ≤ 2 ∧ (∀ n, MeasurableSet (A n)) ∧
          (∀ n, Measurable[mR] fun r => xs r n) ∧ (∀ n, Measurable[mR] fun r => ys r n) ∧
          (∀ r, Tendsto (xs r) atTop (𝓝 0)) ∧ (∀ r, Tendsto (ys r) atTop (𝓝 0)) ∧
          Ob ≤ hWin ∧ points Ob ⊆ R ∧ 0 < ρ ∧
          (∀ z ∈ ball (0 : ℂ) ρ, z ∈ (hWin : Set ℂ) → z ∈ points Ob) ∧
          D₁ ⊆ ball (0 : ℂ) 3 ∧
          (∀ B : Set (Rc × Fld hWin), MeasurableSet[mR.prod (nearFld R)] B →
              (∀ r, gffLaw hWin (fun _ => e'.sign * lam k) {T | (r,T) ∈ B} = 0) →
              P (E ∩ {x | (rc x, col x) ∈ B}) = 0) ∧
          (Measurable[nearFld D₁] u) ∧
          (∀ B, MeasurableSet[nearFld D₁] B →
              ∫⁻ T in B, u T ∂gffLaw hWin (fun _ => e'.sign * lam k) =
                wallLaw k e' ((moveI ∘ Prod.snd) ⁻¹' B ∩ wallSet k e' (Ioo (-δ) δ))) ∧
          (∀ᵐ x ∂P, x ∈ E → ∀ᶠ n in atTop,
              K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n} =
                u (pullField (isConformal_affChart (xs (rc x) n) (hp (rc x) n)) (col x))) ∧
          (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
              (a x 0).pos (s x) ≠ z 0 →
              Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
              (a x 0).approaching (s x) e (z ∘ i x) →
              x ∈ E ∧ T x ∈ (a x 0).I ∧ ∃ (F : ℂ → ℂ) (xs ys : ℕ → ℝ),
                Tendsto F (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 ((a x 0).pos (s x))) ∧
                Tendsto xs atTop (𝓝 0) ∧ Tendsto ys atTop (𝓝 0) ∧ (∀ n, 0 < ys n) ∧
                ∀ᶠ n in atTop, (γ x 0, γ x (i x n)) ∈ A n →
                  capContact (a x 0) (a x (i x n)) k e (T x) (capImage F (xs n) (ys n)))

end RootCheck

theorem AssembleCollar (h22 : H22) {k : ℝ} (hk : flowing k)
    (hb : RootCheck.collarRemaining k) :
    CollarRef.CollarRef k := by
  intro Ω mΩ b P z θ h γ hf T s i e V X a ht hr j
  have hc : ∀ᵐ x ∂P, ∀ m, X x m ∈ N20_0.planeCont :=
    (LabelRegular hf 0).1.mono fun _ hx m => (hx m).1
  obtain ⟨jf, hjf, hj0, hinj, hj⟩ := SelectLabels hc ht hr z
  obtain ⟨K, hK, hG, hind⟩ := SelectKernel hf
  obtain ⟨A, E, col, e', δ, R, Rc, mR, rc, xs, ys, hp, D₁, Ob, ρ, u, hd, h2, hA, hx, hy, hx0,
      hy0, ho, hs, hρ, hi, hD, hn, hu, hm, hl, hc'⟩ :=
    hb b P z θ h γ hf T s i e ht hr K jf hK hG hind hjf hj0 hinj hj
  letI : MeasurableSpace Rc := mR
  obtain ⟨ps, hps, he, hty, hM, hsc⟩ := LocalToCollar hx hy hp hx0 hy0 ho hs hρ hi hD
    h22 hk e' δ (b := b) P K h γ jf A E rc col hn u hu hm hl
  exact ⟨K, jf, A, E, col, e', δ, R, Rc, mR, rc, xs, ys, hp, D₁, 3, ps, hd, h2, hK, hG, hind,
    hjf, hj0, hinj, hA, hn, hps, he, hty, hM, hsc, TrialLink (a := a) (γ := γ) j hj hc'⟩

end IGBlueprint.Lib.N27_1
