import IGBlueprint.Lib.N62_1FinRdg
import IGBlueprint.Lib.N62_2FinIdx

/-!
# Node 62.1: the residual in the hydrodynamic chart is a good field

Given the ray, the residual has the Green function of the complement of the path. The exterior of the path is open and closed in this
complement, so in the hydrodynamic chart the residual is a zero boundary free field on the half-plane, and it is in the good set of 28.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm
open IGBlueprint.Lib.N62_2Fin
open N22_1Fin LQGMetric N30_4Fin
open InteractingSLE (fillH)
open IGBlueprint.Lib.N59_2Fin (hf ext Kf_eq)
open SupercriticalConformalCovariance (IsConformalBijection)
local notation "QH" => QuantumZipper.H

/-- The exterior is closed in the complement. -/
theorem isOpen_rest {T : Set ℂ} (hT : IsClosed T) : IsOpen ((H \ T) \ (QH \ fillH T)) := by
  have hO : IsOpen (H \ T) := IsOpen.sdiff QuantumZipper.isOpen_H hT
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, hz2⟩
  refine mem_of_superset (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz)) fun w hw => ⟨connectedComponentIn_subset _ _ hw, fun h => ?_⟩
  have h1 := InteractingSLE.HalfPlaneSep.connectedComponentIn_subset_H_diff_fillH hT h
  have h2 : connectedComponentIn (H \ T) z = connectedComponentIn (H \ T) w := connectedComponentIn_eq hw
  exact hz2 (h1 (h2 ▸ mem_connectedComponentIn hz))

/-- **The field of one fibre in a chart.** -/
theorem fibre_zb {A : Window} (hAU : A ≤ hWin) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (points hWin)) (hi : InjOn F (points hWin))
    (hm : F '' points hWin ⊆ points A) (hop : IsOpen (points A \ F '' points hWin)) (μ : Measure HField) [IsProbabilityMeasure μ]
    (hμ : ∀ φ : HTest, ∫ k, cis (k φ) ∂μ = charGaussian 0 (greenCov (points A) φ φ)) :
    IsZeroBoundaryGFF hWin (fun k => pullAdd hWin F (fun _ => 0) k) μ := by
  have hmA : MapsTo F (points hWin) (points A) := mapsTo_iff_image_subset.2 hm
  have hmU : MapsTo F (points hWin) (points hWin) := fun w hw => hAU (hmA hw)
  have hmeas : Measurable fun k : HField => pullAdd hWin F (fun _ => 0) k :=
    (N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (Ω := Unit) (fun _ => F) (fun _ _ => 0) (fun _ => hd) (fun _ => hi)
      (fun _ => hmU) (fun _ _ => measurable_const) (fun _ => continuousOn_const) fun _ _ => measurable_const).comp
      (measurable_id.prodMk (measurable_const (a := ())))
  have h0 : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points hWin) := (locallyIntegrable_const 0).locallyIntegrableOn _
  have hg : GFF μ (fun k => pullAdd hWin F (fun _ => 0) k) fun _ => 0 := by
    refine N26_1Fin.gff_of_char N7_1F.hWin_adm h0 hmeas fun φ => ?_
    obtain ⟨Q, hQ, -, hQp⟩ := N21_2Fin.pullAdd_formula_with_testValues hd hi hmU
    set χ : HTest := Q φ with hχ
    have h4 : (χ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest (N4_1Field.conf_image hWin hd hi) φ := by
      funext y
      rw [hχ, hQ]; rfl
    have hχs : tsupport (χ : ℂ → ℝ) ⊆ F '' points hWin := by
      rw [h4]; exact (SupercriticalConformalCovariance.confPushTest (N4_1Field.conf_image hWin hd hi) φ).tsupport_subset
    have h1 : ∀ k : HField, pullAdd hWin F (fun _ => 0) k φ = k χ := fun k => by
      rw [hQp _ continuousOn_const k]; simp [hχ]
    simp only [h1, zero_mul, integral_zero]
    rw [hμ χ]
    congr 1
    have h2 : greenCov (points A) χ χ = greenCov (F '' points hWin) χ χ :=
      InteractingSLE.LocalSets.zeroGFFTestCov_eq_of_isClopen A.isOpen hAU (SmallGammaGeodesics.CC.isOpen_image_conf hWin.isOpen hd hi) hm hop χ
        hχs
    have h3 := N4_1Field.cov_push (f := F) (m := hWin) (R := hWin) hd hi le_rfl φ
    rw [h2, h4]; exact h3
  have h5 := ((N25_2.gff_iff h0).1 hg).2.2
  have h6 : regular hWin (fun _ => 0) = 0 := by
    refine DFunLike.ext _ _ fun φ => ?_
    rw [N25_2.regular_apply h0]; simp
  rw [h6] at h5
  simpa using h5

/-- **A random residual in a random chart.** -/
theorem rand_zb {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → X)
    (D : Ω → HField) (A : Ω → Window) (hR : AEMeasurable R P) (hD : AEMeasurable D P) (hA : ∀ x, A x ≤ hWin)
    (hG : GreenGiven P (readSigma P R) D (fun _ => 0) (points ∘ A)) (f : X → ℂ → ℂ) (hd : ∀ y, DifferentiableOn ℂ (f y) (points hWin))
    (hi : ∀ y, InjOn (f y) (points hWin)) (hm : ∀ y, MapsTo (f y) (points hWin) (points hWin))
    (hf : ∀ w ∈ points hWin, Measurable fun y => f y w) {E : Set HField} (hE : MeasurableSet E)
    (hE1 : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → HField}, IsZeroBoundaryGFF hWin g P →
      ∀ᵐ ω ∂P, g ω ∈ E) :
    ∀ᵐ x ∂P, f (R x) '' points hWin ⊆ points (A x) → IsOpen (points (A x) \ f (R x) '' points hWin) →
      pullAdd hWin (f (R x)) (fun _ => 0) (D x) ∈ E := by
  have hU := N7_1F.hWin_adm
  have : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hR).2 inferInstance
  obtain ⟨κ, hκ, hj, hK⟩ := given_condF hR hD
  have hchar : ∀ᵐ x ∂P, ∀ φ : HTest, ∫ k, cis (k φ) ∂κ (R x) = charGaussian 0 (greenCov (points (A x)) φ φ) :=
    (N27_3K1.fib_char (M := fun _ => 0) hU hK (ae_of_all _ fun x => ⟨(A x).isOpen, hA x⟩) hG).mono fun x hx φ =>
      (hx φ).trans (congrArg (charGaussian · _) (zero_dist φ))
  have hread := N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) f (fun _ _ => 0) hd hi hm hf (fun _ => continuousOn_const)
    (fun _ _ => measurable_const)
  set S : Set (X × HField) := {q | pullAdd hWin (f q.1) (fun _ => 0) q.2 ∈ E} with hS
  have hSm : MeasurableSet S := (hread.comp measurable_swap) hE
  set T : Set X := {y | κ y (Prod.mk y ⁻¹' Sᶜ) = 0} with hT
  have hTm : MeasurableSet T := (Kernel.measurable_kernel_prodMk_left hSm.compl) (measurableSet_singleton 0)
  have h1 : ∀ᵐ q ∂(P.map R) ⊗ₘ κ, q.1 ∈ T → q ∈ S := by
    refine (Measure.ae_compProd_iff ((measurable_fst hTm).compl.union hSm |>.congr ?_)).2 (ae_of_all _ fun y => ?_)
    · ext q; simp only [mem_union, mem_compl_iff, mem_preimage]; exact Iff.symm imp_iff_not_or
    · by_cases hy : y ∈ T
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hy] with k hk _
        exact not_not.1 hk
      · exact ae_of_all _ fun k h => absurd h hy
  rw [hj] at h1
  filter_upwards [ae_of_ae_map (hR.prodMk hD) h1, hchar] with x h2 h4 h5 h6
  refine h2 (measure_eq_zero_iff_ae_notMem.2 ?_)
  exact (hE1 (fibre_zb (hA x) (hd _) (hi _) h5 h6 (κ (R x)) h4)).mono fun k hk => not_not.2 hk

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- **The residual of a field with a known mean is good in the hydrodynamic chart.** -/
theorem ae_good (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {M : HField → HField}
    (hg : GreenGiven b.law (readSigma b.law (halfRay k θ b z)) id M (points ∘ (run k θ b z).complement)) :
    ∀ᵐ h ∂b.law, ∀ x l r : ℝ, Hyd z (halfRay k θ b z h) (halfPath k θ b z h) x l r →
      Good (pullAdd hWin (hf (halfPath k θ b z h)) (fun _ => 0) (h - M h)) := by
  classical
  have hP : IsProbabilityMeasure b.law := isProb_law hk hb
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_hyd
  have hFm : Measurable (halfRay k θ b z) := (version (θ := θ) hk hb hz).1
  have hid : AEMeasurable (id : HField → HField) b.law := aemeasurable_id
  obtain ⟨hD, hG⟩ := green_residual (N21_3.readSigma_le b.law (halfRay k θ b z)) hid hg
  have hAU : ∀ h, (run k θ b z).complement h ≤ hWin := fun h => N25_1Fin.outside_le _ _ _ _
  let f : Ray → ℂ → ℂ := fun g w => if curveOf z g ∈ Nice then Ψ (curveOf z g) w else w
  have hN : MeasurableSet {g : Ray | curveOf z g ∈ Nice} := (measurable_curveOf z) measurableSet_nice
  have hfy : ∀ g, DifferentiableOn ℂ (f g) (points hWin) ∧ InjOn (f g) (points hWin) ∧ MapsTo (f g) (points hWin) (points hWin) := fun g => by
    by_cases hg : curveOf z g ∈ Nice
    · have e : f g = Ψ (curveOf z g) := funext fun w => ite_eq_left hg
      rw [e]
      exact ⟨(hΨ _ hg).1.1, (hΨ _ hg).1.2.injOn, fun w hw => ((hΨ _ hg).1.2.mapsTo hw).1⟩
    · have e : f g = id := funext fun w => ite_eq_right hg
      rw [e]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  obtain ⟨E, hE, hE1, hE2⟩ := N28_3.exists_boundary_good_set
  have key := rand_zb b.law (halfRay k θ b z) (fun h => h - M h) (run k θ b z).complement hFm.aemeasurable hD hAU hG f
    (fun g => (hfy g).1) (fun g => (hfy g).2.1) (fun g => (hfy g).2.2)
    (fun w _ => Measurable.ite hN ((hΨm w).comp (measurable_curveOf z)) measurable_const) hE hE1
  filter_upwards [key, ae_complement (θ := θ) hk hb hz, ae_rg (θ := θ) hk hb hz] with h h1 h2 h3 x l r hH
  have hc : curveOf z (halfRay k θ b z h) = halfPath k θ b z h := curveOf_eq h3
  have hN : curveOf z (halfRay k θ b z h) ∈ Nice := by rw [hc]; exact hH.nice
  have e1 : f (halfRay k θ b z h) = Ψ (halfPath k θ b z h) := funext fun w => by
    rw [← hc]; exact ite_eq_left hN
  rw [hc] at hN
  have h4 : Ψ (halfPath k θ b z h) '' points hWin = QH \ fillH (halfPath k θ b z h).finiteTrace := (hΨ _ hN).1.2.image_eq
  have hcl := (N59_2Fin.isCompact_slit hH.sub).isClosed
  rw [e1, h2, h4] at h1
  have h5 := h1 (InteractingSLE.HalfPlaneSep.H_diff_fillH_subset_H_diff hcl) (isOpen_rest hcl)
  have h6 : pullAdd hWin (hf (halfPath k θ b z h)) (fun _ => 0) (h - M h) = pullAdd hWin (Ψ (halfPath k θ b z h)) (fun _ => 0) (h - M h) :=
    N21_2Fin.pullAdd_congr_window (h - M h) (V := hWin)
      (fun w hw => (hH.eq_psi (hΨ _ hN).1.2.mapsTo (hΨ _ hN).2 hw).symm) fun _ _ => rfl
  rw [h6]
  exact hE2 _ h5

end IGBlueprint.Lib.N62_1Fin
