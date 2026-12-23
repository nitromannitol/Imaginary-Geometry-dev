import IGBlueprint.Lib.N31_1FinN2Mo
import IGBlueprint.Lib.N27_1Q8

/-!
# Node 31.1, piece N2: the split of a field over disjoint conformal windows

`split`: a zero boundary field in `U`, read through injective holomorphic charts `f j` of `V` with disjoint images, is
`Z j + K j`, where the `Z j` are independent zero boundary fields on `V`, independent of all `K j`, and the `K j` are
almost surely harmonic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Classical Filter
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric SupercriticalConformalCovariance
open QuantumZipper (zeroGFFTestCov)
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {U V : Window}

/-- The image window of a chart. -/
def img (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) : Window :=
  ⟨f '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩

theorem img_bij {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) :
    IsConformalBijection f V (img f hd hi) := ⟨hd, hi.bijOn_image⟩

/-- The push of a test, in the big window. -/
def psh (U : Window) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (φ : Test V) :
    Test U := testIncl (img f hd hi) U (confPushTest (img_bij hd hi) φ)

theorem push_support {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (φ : Test V) {z : ℂ}
    (hz : z ∉ f '' points V) : confPushTest (img_bij hd hi) φ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz ((confPushTest (img_bij hd hi) φ).tsupport_subset h)

/-- A reading in a smaller window is computed by the same push. -/
theorem pull_psh {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) {A : Window} (hA : A ≤ V) {L : ℂ → ℝ} (hL : ContinuousOn L (points A))
    (T : Fld U) (φ : Test A) :
    pullAdd A f L T φ = T (psh U hd hi (testIncl A V φ)) + ∫ z, L z * φ z := by
  have hAs : points A ⊆ points V := hA
  obtain ⟨P, hPs, hP, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (hd.mono hAs) (hi.mono hAs)
    (hm.mono_left hAs) hL
  rw [hP]
  congr 2
  have hle : img f hd hi ≤ U := image_subset_iff.2 hm
  refine N9_5.push_unique (V := V) (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz)
    (testIncl A V φ) ((hPs φ).trans (image_mono hAs)) ?_ (fun z hz => ?_) fun z hz => ?_
  · unfold psh
    rw [coe_testIncl hle]
    exact (confPushTest (img_bij hd hi) (testIncl A V φ)).tsupport_subset
  · rw [coe_testIncl hA]
    by_cases hzA : z ∈ points A
    · exact hPj φ z hzA
    · have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzA (φ.tsupport_subset h)
      have h2 : P φ (f z) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
        obtain ⟨w, hw, e⟩ := hPs φ h
        exact hzA (hi (hAs hw) hz e ▸ hw)
      rw [h1, h2, zero_mul]
  · unfold psh
    rw [coe_testIncl hle]
    exact N9_5Fin.confPush_val (img_bij hd hi) _ hz

theorem split (hU : ZBAdmissible U) {m : ℕ} {f : Fin m → ℂ → ℂ}
    (hd : ∀ j, DifferentiableOn ℂ (f j) (points V)) (hi : ∀ j, InjOn (f j) (points V))
    (hm : ∀ j, MapsTo (f j) (points V) (points U))
    (hdis : ∀ i j, i ≠ j → Disjoint (f i '' points V) (f j '' points V)) :
    ∃ Z K : Fin m → Fld U → Fld V, (∀ j, Measurable (K j)) ∧
      (∀ j, IsZeroBoundaryGFF V (Z j) (gffLaw U fun _ => 0)) ∧ iIndepFun Z (gffLaw U fun _ => 0) ∧
      IndepFun (fun T j => Z j T) (fun T j => K j T) (gffLaw U fun _ => 0) ∧
      (∀ j, ∀ᵐ T ∂gffLaw U fun _ => 0, HarmonicDist (K j T) (points V)) ∧
      ∀ j T φ, Z j T φ + K j T φ = T (psh U (hd j) (hi j) φ) := by
  let W : Window := ⟨⋃ j, f j '' points V, isOpen_iUnion fun j => (img (f j) (hd j) (hi j)).isOpen⟩
  have hjW : ∀ j, img (f j) (hd j) (hi j) ≤ W := fun j => subset_iUnion (fun j => f j '' points V) j
  have hWU : W ≤ U := iUnion_subset fun j => image_subset_iff.2 (hm j)
  have hW : ZBAdmissible W := InteractingSLE.GFF.zbAdmissible_mono hWU hU
  obtain ⟨Z, K, hZ, hK, hZB, hind, hKh, hs⟩ := N25_2.proper_markov hU (m := fun _ => 0)
    (InnerProductSpace.harmonicOnNhd_const _) hWU
  have hP := N25_2.isProbabilityMeasure_gffLaw hU (m := fun _ => 0) locallyIntegrableOn_zero
  set P := gffLaw U fun _ => 0
  let Q : Fin m → Test V → Test W := fun j φ => psh W (hd j) (hi j) φ
  have hmW : ∀ j, MapsTo (f j) (points V) (points W) := fun j z hz => hjW j ⟨z, hz, rfl⟩
  have hQ : ∀ j φ, ((Q j φ : Test W) : ℂ → ℝ) = confPushTest (img_bij (hd j) (hi j)) φ := fun j φ =>
    coe_testIncl (hjW j) _
  let R : Fin m → Fld W → Fld V := fun j => pullAdd V (f j) fun _ => 0
  have hR : ∀ j T φ, R j T φ = T (Q j φ) := fun j T φ => by
    have h := pull_psh (U := W) (hd j) (hi j) (hmW j) le_rfl (L := fun _ => 0) continuousOn_const T φ
    have e : testIncl V V φ = φ := TestFunction.ext fun z => congrFun (coe_testIncl le_rfl φ) z
    rw [e] at h
    simpa using h
  have hRm : ∀ j, Measurable (R j) := fun j => N27_1Q8.meas_pull (hd j) (hi j) (hmW j) continuousOn_const
  have hRR : Measurable fun (T : Fld W) j => R j T := measurable_pi_iff.2 hRm
  -- covariances
  have hrest : ∀ j, IsOpen ((W : Set ℂ) \ f j '' points V) := fun j => by
    have e : (W : Set ℂ) \ f j '' points V = ⋃ i : {i // i ≠ j}, f i '' points V := by
      ext z
      simp only [Set.mem_sdiff, mem_iUnion, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hz⟩ := mem_iUnion.1 h1
        exact ⟨i, fun e => h2 (e ▸ hz), hz⟩
      · rintro ⟨i, hij, hz⟩
        exact ⟨mem_iUnion.2 ⟨i, hz⟩, fun h => Set.disjoint_left.1 (hdis i j hij) hz h⟩
    rw [e]
    exact isOpen_iUnion fun i => (img (f i) (hd i) (hi i)).isOpen
  have hun : ∀ j, (W : Set ℂ) = f j '' points V ∪ (W : Set ℂ) \ f j '' points V := fun j =>
    (union_sdiff_cancel (hjW j)).symm
  have hout : ∀ j φ, ∀ x ∈ (W : Set ℂ) \ f j '' points V, Q j φ x = 0 := fun j φ x hx => by
    rw [hQ]; exact push_support _ _ _ hx.2
  have hself : ∀ j φ ψ, zeroGFFTestCov W (Q j φ) (Q j ψ) = zeroGFFTestCov V φ ψ := fun j φ ψ => by
    rw [GM.zeroGFFTestCov_union_eq_left (hun j) (img (f j) (hd j) (hi j)).isOpen (hrest j) disjoint_sdiff_right
      (hout j φ) (hout j ψ), hQ, hQ]
    exact ZBConformal.zeroGFFTestCov_conformal (img_bij (hd j) (hi j)) φ ψ
  have hzero : ∀ i j, i ≠ j → ∀ φ ψ, zeroGFFTestCov W (Q i φ) (Q j ψ) = 0 := fun i j hij φ ψ =>
    GM.zeroGFFTestCov_eq_zero_of_split (hun i) (img (f i) (hd i) (hi i)).isOpen (hrest i) disjoint_sdiff_right
      (hout i φ) (fun x hx => by
        rw [hQ]; exact push_support _ _ _ fun h => Set.disjoint_left.1 (hdis i j hij) hx h)
      ((hW _).1.2.2) ((hW _).2.2.2) ((hW _).1.2.2) ((hW _).2.2.2)
  have hZm : ∀ j, Measurable fun T => R j (Z T) := fun j => (hRm j).comp hZ
  refine ⟨fun j T => R j (Z T), fun j T => R j (K T), fun j => (hRm j).comp hK, fun j => ⟨hZm j, ?_, ?_, ?_, ?_⟩,
    ?_, hind.comp hRR hRR, fun j => ?_, fun j T φ => ?_⟩
  · exact fun φ => (measurable_distOn_apply φ).comp (hZm j)
  · simp only [hR]
    exact hZB.process.gaussian.comp_right (Q j)
  · intro φ; simp only [hR]; exact hZB.process.centered _
  · intro φ ψ; simp only [hR]; rw [hZB.process.covariance_eq]; exact hself j φ ψ
  · have hX : IsGaussianProcess (fun (p : (_ : Fin m) × Test V) ω => Z ω (Q p.1 p.2)) P :=
      hZB.process.gaussian.comp_right fun p : (_ : Fin m) × Test V => Q p.1 p.2
    have h := hX.iIndepFun_of_covariance_eq_zero (X := fun i φ ω => Z ω (Q i φ))
      (fun i φ => (hZB.process.measurable _).aemeasurable) fun i j hij φ ψ => by
        rw [hZB.process.covariance_eq]; exact hzero i j hij φ ψ
    rw [iIndepFun_iff_iIndep] at h ⊢
    convert h using 1
    funext i
    show MeasurableSpace.comap _ (MeasurableSpace.comap (fun (T : Fld V) (φ : Test V) => T φ)
      MeasurableSpace.pi) = _
    rw [MeasurableSpace.comap_comp]
    congr 1
    funext ω φ
    exact hR i (Z ω) φ
  · filter_upwards [hKh] with T ⟨g, hg, hgT⟩
    refine ⟨g ∘ f j, harmonicOnNhd_comp_holo W.isOpen V.isOpen hg (hd j) (hmW j), fun φ _ => ?_⟩
    rw [hR, hgT _ (Q j φ).tsupport_subset, hQ]
    exact ZBConformal.integral_mul_confPushTest (img_bij (hd j) (hi j)) φ g
  · rw [hR, hR, ← _root_.add_apply, ← hs T, restr_apply hWU]
    congr 1
    refine TestFunction.ext fun z => ?_
    rw [coe_testIncl hWU, hQ]
    exact (congrFun (coe_testIncl ((hjW j).trans hWU) _) z).symm

end IGBlueprint.Lib.N31_1Fin
