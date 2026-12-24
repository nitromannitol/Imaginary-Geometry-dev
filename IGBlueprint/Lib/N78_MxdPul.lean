import IGBlueprint.Lib.N78_MvpSam
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.N24_3Gaussian

/-!
# Node 78.1, `corr_cell`: the mean of the stopped line in two coordinates of one field

`stop_cond`: the conditional mean of the field given the stopped boundary line is `flowMean`. `pull_mean`: when the lines of a field `g` and of the same field
read in another coordinate are, stopped, one curve in the two coordinates, their means `flowMean` are one function in the two coordinates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mxd

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mco (gff_word)
open IGBlueprint.Lib.N78_Kmn (bmp)
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

variable {q : ℝ} {w v : Word} {C : Set Sph}

/-- The boundary line stopped at `C`. -/
def stp (q : ℝ) (w : Word) (C : Set Sph) (h : HField) : Curve := (graphPath q w h).through C

theorem stp_meas (hq : flowing q) (hw : w.ready) (hC : IsClosed C) : Measurable (stp q w C) :=
  (N37_3.measurable_through hC).comp (N47_3Fin.graph_spec hq.1 hw.1).1

theorem stp_facts (hq : flowing q) (hw : w.ready) (hC : IsClosed C) : ∀ᵐ h ∂w.field q,
    LocallyIntegrableOn (flowMean q w (stp q w C h)) (points hWin) ∧ Harmonic (H \ (stp q w C h).finiteTrace) (flowMean q w (stp q w C h)) := by
  have hG := N47_3Fin.graph_spec hq.1 hw.1
  have h2 := (N78_Kme.flowMean_stopped q hq.1 hq.2 w hw C hC).2.1
  rw [N78_Mst.paired_eq hq.1 hw.1 hG] at h2
  exact ae_of_ae_map (hG.1.prodMk measurable_id).aemeasurable h2

/-- **The conditional mean of the field given the stopped line.** -/
theorem stop_cond (hq : flowing q) (hw : w.ready) (hC : IsClosed C) (φ : HTest) :
    (w.field q)[fun h : HField => h φ | readSigma (w.field q) (stp q w C)] =ᵐ[w.field q] fun h => regular hWin (flowMean q w (stp q w C h)) φ := by
  have hgff := gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  obtain ⟨-, L, hL, he, hgr⟩ := N78_Mst.stop_loc hq.1 hq.2 hw (N47_3Fin.graph_spec hq.1 hw.1) hC
  have hi : Integrable (fun h : HField => h φ) (w.field q) := N26_1Fin.gff_integrable hgff φ
  have h1 := N4_5M.condExp_of_greenGiven hgr (ae_of_all _ fun h => ⟨QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _), sdiff_subset⟩) φ hi
  have h2 := N42_1Fin.condExp_readSigma (P := w.field q) hL hi
  have he : L =ᵐ[w.field q] stp q w C := he
  rw [N78_Mvp.sigma_same he] at h2
  filter_upwards [h1, h2, he] with h a b c
  rw [b, ← c]; exact a

/-- The field in another coordinate, on a test. -/
theorem pull_test {M : ℂ → ℂ} (hM : IsConformalBijection M H H) {β : ℂ → ℝ} (hβ : ContinuousOn β H) :
    ∃ P : HTest → HTest, (∀ (h : HField) (φ : HTest), pullAdd hWin M β h φ = h (P φ) + ∫ z, β z * φ z) ∧
      ∀ (m : ℂ → ℝ) (φ : HTest), ∫ z, m z * P φ z = ∫ z, m (M z) * φ z := by
  have hM' : IsConformalBijection M (hWin : Set ℂ) (hWin : Set ℂ) := hM
  refine ⟨confPushTest hM', fun h φ => ?_, fun m φ => integral_mul_confPushTest hM' φ m⟩
  obtain ⟨P, hP, -, h1⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := hWin) (V := hWin) hM.1 hM.2.injOn hM.2.mapsTo
  rw [h1 β hβ h φ]
  congr 2
  ext y
  rw [hP φ y]
  have e : M '' points hWin = (hWin : Set ℂ) := hM.2.image_eq
  rw [e]
  rfl

/-- **One mean in two coordinates.** -/
theorem pull_mean (hq : flowing q) (hw : w.ready) (hv : v.ready) {M : ℂ → ℂ} (hM : IsConformalBijection M H H) {β : ℂ → ℝ} (hβ : ContinuousOn β H)
    {Θ : HField → HField} (hΘ : Measurable Θ) (hΘe : ∀ h, Θ h = pullAdd hWin M β h) (hlaw : (w.field q).map Θ = v.field q)
    {S S' : Set Sph} (hS : IsClosed S) (hS' : IsClosed S') {u u' : Curve → Curve} (hu : Measurable u) (hu' : Measurable u')
    (h1 : ∀ᵐ g ∂w.field q, stp q w S g = u (stp q v S' (Θ g))) (h2 : ∀ᵐ g ∂w.field q, stp q v S' (Θ g) = u' (stp q w S g))
    (htr : ∀ᵐ g ∂w.field q, ∀ z ∈ H, z ∉ (stp q v S' (Θ g)).finiteTrace → M z ∉ (stp q w S g).finiteTrace) :
    ∀ᵐ g ∂w.field q, EqOn (flowMean q v (stp q v S' (Θ g))) (fun z => flowMean q w (stp q w S g) (M z) + β z) (H \ (stp q v S' (Θ g)).finiteTrace) := by
  have hgw := gff_word q w
  have hgv := gff_word q v
  have hPw : IsProbabilityMeasure (w.field q) := hgw.1
  have hPv : IsProbabilityMeasure (v.field q) := hgv.1
  obtain ⟨P, hP, hPm⟩ := pull_test hM hβ
  have hσ : readSigma (w.field q) (stp q w S) = readSigma (w.field q) fun g => stp q v S' (Θ g) :=
    le_antisymm (N42_1Fin.readSigma_mono_of hu h1) (N42_1Fin.readSigma_mono_of hu' h2)
  have key : ∀ φ : HTest, ∀ᵐ g ∂w.field q, regular hWin (flowMean q v (stp q v S' (Θ g))) φ =
      regular hWin (flowMean q w (stp q w S g)) (P φ) + ∫ z, β z * φ z := fun φ => by
    have hi : Integrable (fun h : HField => h φ) (v.field q) := N26_1Fin.gff_integrable hgv φ
    have hi1 : Integrable (fun h : HField => h (P φ)) (w.field q) := N26_1Fin.gff_integrable hgw (P φ)
    have hi' : Integrable (fun g => Θ g φ) (w.field q) :=
      (show Integrable (fun h : HField => h φ) ((w.field q).map Θ) by rw [hlaw]; exact hi).comp_measurable hΘ
    have a1 := N32_3Fin.condExp_pull (P := w.field q) hΘ.aemeasurable hlaw (F := stp q v S') (stp_meas hq hv hS').aemeasurable
      (f := fun h : HField => ((h φ : ℝ) : ℂ)) hi.ofReal
    have c1 : ∀ᵐ g ∂w.field q, _ := ae_of_ae_map hΘ.aemeasurable (by rw [hlaw]; exact stop_cond hq hv hS' φ)
    have d1 := Complex.ofRealCLM.comp_condExp_comm (μ := v.field q) (m := readSigma (v.field q) (stp q v S')) hi
    have d1' : ∀ᵐ g ∂w.field q, _ := ae_of_ae_map hΘ.aemeasurable (by rw [hlaw]; exact d1)
    have d2 := Complex.ofRealCLM.comp_condExp_comm (μ := w.field q) (m := readSigma (w.field q) fun g => stp q v S' (Θ g)) hi'
    have e : (fun g => Θ g φ) = (fun g : HField => g (P φ)) + fun _ => ∫ z, β z * φ z := funext fun g => by rw [hΘe, hP]; rfl
    have hle := N42_1Fin.readSigma_le (P := w.field q) (stp q w S)
    have b1 : (w.field q)[fun g => Θ g φ | readSigma (w.field q) (stp q w S)] =ᵐ[w.field q]
        (w.field q)[fun g : HField => g (P φ) | readSigma (w.field q) (stp q w S)] + fun _ => ∫ z, β z * φ z := by
      rw [e]
      refine (condExp_add hi1 (integrable_const _) _).trans ?_
      rw [condExp_const hle]
    rw [← hσ] at a1 d2
    filter_upwards [a1, c1, d1', d2, b1, stop_cond hq hw hS (P φ)] with g a1 c1 d1 d2 b1 b2
    have h3 : (((w.field q)[fun g => Θ g φ | readSigma (w.field q) (stp q w S)] g : ℝ) : ℂ) =
        ((v.field q)[fun h : HField => h φ | readSigma (v.field q) (stp q v S')] (Θ g) : ℝ) := (d2.trans a1.symm).trans d1.symm
    have h4 : (w.field q)[fun g => Θ g φ | readSigma (w.field q) (stp q w S)] g =
        (v.field q)[fun h : HField => h φ | readSigma (v.field q) (stp q v S')] (Θ g) := by exact_mod_cast h3
    rw [← c1, ← h4, b1, Pi.add_apply, b2]
  have f1 := stp_facts hq hw hS
  have f2 : ∀ᵐ g ∂w.field q, _ := ae_of_ae_map hΘ.aemeasurable (by rw [hlaw]; exact stp_facts hq hv hS')
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun i : ℕ => key (bmp n (TopologicalSpace.denseSeq ℂ i)), f1, f2, htr] with g a b c d
  have hO : IsOpen (H \ (stp q v S' (Θ g)).finiteTrace) := QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)
  have m1 : ContinuousOn (fun z => flowMean q w (stp q w S g) (M z)) (H \ (stp q v S' (Θ g)).finiteTrace) := fun z hz =>
    ((b.2 (M z) ⟨hM.2.mapsTo hz.1, d z hz.1 hz.2⟩).1.continuousAt.comp ((hM.1 z hz.1).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz.1)).continuousAt).continuousWithinAt
  have m2 : ContinuousOn β (H \ (stp q v S' (Θ g)).finiteTrace) := hβ.mono sdiff_subset
  refine N78_Kmv.eq_of_bumps hO sdiff_subset (fun z hz => (c.2 z hz).1.continuousAt.continuousWithinAt) (m1.add m2) fun n i hn => ?_
  have hsup := (N78_Kmv.bmp_supp n (TopologicalSpace.denseSeq ℂ i)).trans hn
  rw [← N25_2.regular_apply c.1, a n i, N25_2.regular_apply b.1, hPm]
  simp only [add_mul]
  exact (integral_add (N4_5ZM.integrable_mul_of_cont _ (m1.mono hsup)) (N4_5ZM.integrable_mul_of_cont _ (m2.mono hsup))).symm

end IGBlueprint.Lib.N78_Mxd
