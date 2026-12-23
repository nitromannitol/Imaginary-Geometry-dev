import IGBlueprint.Lib.N11_1RepDefs
import IGBlueprint.Lib.N11_1FinCapGau
import IGBlueprint.Lib.N11_1FinLoc
import IGBlueprint.Lib.N11_1FinGauB

/-! # Node 11.1, `Near`: two Gaussian laws of finitely many tests

`af_span`: the affinity of two Gaussian vectors, whose covariances are those of the zero boundary fields in two
domains `D`, `D'`, from the traces relative to a common part `V` and the pairing with the difference of the means. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open InteractingSLE.LocalExt
open IGBlueprint.Lib.N11_1FinAff (Gs af gauss_af)
open IGBlueprint.Lib.N11_1FinCov (pair_sq_le)

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint

variable {N : ℕ} {D D' V : Set ℂ}

/-- The combination of tests. -/
def Lam (g : Fin N → HTest) : (Fin N → ℝ) →ₗ[ℝ] HTest where
  toFun v := ∑ a, v a • g a
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

theorem Lam_apply (g : Fin N → HTest) (v : Fin N → ℝ) : Lam g v = ∑ a, v a • g a := rfl

theorem tsupport_sum {ι : Type} (s : Finset ι) (φ : ι → HTest) {A : Set ℂ} (h : ∀ i, tsupport (φ i) ⊆ A) :
    tsupport (∑ i ∈ s, φ i : HTest) ⊆ A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : ((∑ i ∈ (∅ : Finset ι), φ i : HTest) : ℂ → ℝ) = 0 := by rw [Finset.sum_empty]; rfl
    rw [this, tsupport_zero]; exact empty_subset _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (tsupport_add (φ i : ℂ → ℝ) _).trans (union_subset (h i) ih)

theorem tsupport_smul' (c : ℝ) {φ : HTest} {A : Set ℂ} (h : tsupport φ ⊆ A) : tsupport (c • φ : HTest) ⊆ A :=
  (tsupport_smul_subset_right (fun _ : ℂ => c) (φ : ℂ → ℝ)).trans h

theorem Lam_supp {g : Fin N → HTest} {A : Set ℂ} (h : ∀ a, tsupport (g a) ⊆ A) (v : Fin N → ℝ) :
    tsupport (Lam g v) ⊆ A :=
  tsupport_sum _ _ fun a => tsupport_smul' _ (h a)

/-- The covariance as a bilinear form. -/
def cvf (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (g : Fin N → HTest) :
    LinearMap.BilinForm ℝ (Fin N → ℝ) :=
  LinearMap.mk₂ ℝ (fun v w => greenCov D (Lam g v) (Lam g w))
    (fun v v' w => by rw [map_add]; exact zeroGFFTestCov_add_left hD hDH _ _ _)
    (fun c v w => by rw [map_smul]; exact zeroGFFTestCov_smul_left hD hDH c _ _)
    (fun v w w' => by rw [map_add]; exact zeroGFFTestCov_add_right hD hDH _ _ _)
    (fun c v w => by rw [map_smul]; exact zeroGFFTestCov_smul_right hD hDH c _ _)

theorem cvf_apply (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (g : Fin N → HTest) (v w : Fin N → ℝ) :
    cvf hD hDH g v w = greenCov D (Lam g v) (Lam g w) := rfl

/-- A test without variance is zero. -/
theorem zero_of_cov (hV : IsOpen V) (hVH : V ⊆ QuantumZipper.H) {φ : HTest} (hφ : tsupport φ ⊆ V)
    (h : greenCov V φ φ = 0) : φ = 0 := by
  have h1 := pair_sq_le hV hVH (v := φ) ⟨φ.contDiff, φ.hasCompactSupport, hφ⟩ φ
  have h2 : greenCov V φ φ = QuantumZipper.zeroGFFTestCov V φ φ := rfl
  rw [← h2, h, mul_zero] at h1
  have h3 : ∫ z, φ z * φ z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  have hc : Continuous fun z => φ z * φ z := φ.contDiff.continuous.mul φ.contDiff.continuous
  ext z
  by_contra h5
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := z) hc
    φ.hasCompactSupport.mul_left (fun z => mul_self_nonneg _) (mul_self_ne_zero.2 h5)).ne' h3

/-- **Two Gaussian vectors.** -/
theorem af_span {Q Q' : Measure (Fin N → ℝ)} {g : Fin N → HTest} (hV : IsOpen V) (hD : IsOpen D)
    (hD' : IsOpen D') (hDH : D ⊆ QuantumZipper.H) (hDH' : D' ⊆ QuantumZipper.H) (hVD : V ⊆ D) (hVD' : V ⊆ D')
    (hg : ∀ a, tsupport (g a) ⊆ V) {μ μ' : Fin N → ℝ}
    (hQ : Gs Q μ fun v => greenCov D (Lam g v) (Lam g v))
    (hQ' : Gs Q' μ' fun v => greenCov D' (Lam g v) (Lam g v)) {τ τ' d : ℝ} (hd : 0 ≤ d)
    (hτ : ∀ (r : ℕ) (Φ : Fin r → HTest), (∀ i, ∃ v, Φ i = Lam g v) →
      (∀ i j, greenCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
      ∑ i, (greenCov D (Φ i) (Φ i) - greenCov V (Φ i) (Φ i)) ≤ τ)
    (hτ' : ∀ (r : ℕ) (Φ : Fin r → HTest), (∀ i, ∃ v, Φ i = Lam g v) →
      (∀ i j, greenCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
      ∑ i, (greenCov D' (Φ i) (Φ i) - greenCov V (Φ i) (Φ i)) ≤ τ')
    (hm : ∀ v, (∑ j, v j * (μ j - μ' j)) ^ 2 ≤ d * greenCov V (Lam g v) (Lam g v)) :
    Real.exp (-(τ + τ' + d) / 8) ≤ af Q Q' := by
  have hVH := hVD.trans hDH
  have hk : ∀ {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (v w : Fin N → ℝ),
      cvf hD hDH g v w = cvf hD hDH g w v := fun hD hDH v w => zeroGFFTestCov_comm hD hDH _ _
  have hz : ∀ v, cvf hV hVH g v v = 0 → Lam g v = 0 := fun v h => zero_of_cov hV hVH (Lam_supp hg v) h
  have hz0 : ∀ {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H), greenCov D (0 : HTest) (0 : HTest) = 0 :=
    fun hD hDH => by
      have := zeroGFFTestCov_smul_left hD hDH 0 (0 : HTest) 0
      rwa [zero_smul, zero_mul] at this
  refine gauss_af (cvf hV hVH g) (cvf hD hDH g - cvf hV hVH g) (cvf hD' hDH' g - cvf hV hVH g)
    (m := μ) (m' := μ') (hk hV hVH) (fun v w => ?_) (fun v w => ?_)
    (fun v => InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hV hVH _) (fun v => ?_) (fun v => ?_) ?_ ?_
    (fun v hv => ?_) hd (fun r v ho => ?_) (fun r v ho => ?_) hm
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, hk hD hDH v w,
      hk hV hVH v w]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, hk hD' hDH' v w,
      hk hV hVH v w]
  · exact sub_nonneg.2 (N11_1FinRec.cov_mono hD hDH hV hVD _)
  · exact sub_nonneg.2 (N11_1FinRec.cov_mono hD' hDH' hV hVD' _)
  · convert hQ using 2 with v
    simp only [LinearMap.sub_apply, cvf_apply]; ring
  · convert hQ' using 2 with v
    simp only [LinearMap.sub_apply, cvf_apply]; ring
  · have h0 := hz v hv
    constructor
    · simp only [LinearMap.sub_apply, cvf_apply, h0, hz0 hD hDH, hz0 hV hVH, sub_self]
    · simp only [LinearMap.sub_apply, cvf_apply, h0, hz0 hD' hDH', hz0 hV hVH, sub_self]
  · exact hτ r (fun i => Lam g (v i)) (fun i => ⟨_, rfl⟩) ho
  · exact hτ' r (fun i => Lam g (v i)) (fun i => ⟨_, rfl⟩) ho

end IGBlueprint.Lib.N11_1RepNear
