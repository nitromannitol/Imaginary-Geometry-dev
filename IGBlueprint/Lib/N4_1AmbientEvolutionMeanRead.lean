import IGBlueprint.Lib.N4_1AmbientEvolutionCoeff
import IGBlueprint.Lib.N4_1ProtectedInitialMean

/-! A protected integrated SLE evolution has its genuine positive
Poisson integral and restarted mean on the augmented filtration. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Adapt
open Classical
variable {Ω : Type} {mΩ : MeasurableSpace Ω}

def ambientEvolutionMean (q : ℝ) (w : Word) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ) (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ)
    (ω : Ω) (t : ℝ≥0) : ℂ → ℝ :=
  Impl.forceExt q (Ito.weightWord w.ρL w.ρR) (fun i => VL i t ω-W t ω) (fun i => VR i t ω-W t ω)

theorem ambientEvolutionMean_spec (q : ℝ) (w : Word) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ) (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ)
    (ω : Ω) (t : ℝ≥0) :
    IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR (fun i => VL i t ω-W t ω) (fun i => VR i t ω-W t ω))
      (forceJumpSet (fun i => VL i t ω-W t ω) (fun i => VR i t ω-W t ω)) (ambientEvolutionMean q w W VL VR ω t) :=
  Impl.isBoundedHarmonicExtension_forceExt q (Ito.weightWord w.ρL w.ρR) _ _

variable {q : ℝ} {w : Word} {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
  {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
  {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

set_option maxHeartbeats 900000 in
theorem ambient_evolution_protected_poisson (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F W VL VR B ζ)
    (hq : 0<q) (hBc : ∀ ω, Continuous (B · ω)) {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ} {z : ℂ}
    (hz : z∈H) (hδ : 0<δ) (hGm : MeasurableSet[usualAugmentation F P 0] G)
    (hGae : ∀ᵐ ω ∂P, ω∈G) (hσ : IsStoppingTime (usualAugmentation F P) (fun ω => (σ ω:WithTop ℝ≥0)))
    (hgood : ∀ ω∈G, IsGoodTest q w.xL w.xR w.ρL w.ρR W VL VR B ζ (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) σ δ R N ω) :
    let g := fun ω u => -ambientProtectedCoeff W ζ σ G z ω u
    IsIntegrand (usualAugmentation F P) g ((2/δ)^2*(N.toNNReal:ℝ)) ∧
    TendstoInMeasure P (predSum (stoppedProcess B (stopE σ)) g) atTop
      (fun ω => w.mean q z-couplingMean q (rpath (W · ω)) (σ ω) (ambientEvolutionMean q w W VL VR ω (σ ω)) z) := by
  intro g
  let U := ambientEvolutionMean q w W VL VR
  have hu (ω : Ω) (t : ℝ≥0) := ambientEvolutionMean_spec q w W VL VR ω t
  let φ := ({z}:Set ℂ).indicator (fun _ => (1:ℝ))
  have hφ : tsupport φ⊆H := by rw [singleton_point_tsupport]; exact singleton_subset_iff.2 hz
  have hφc : HasCompactSupport φ := by change IsCompact (tsupport φ); rw [singleton_point_tsupport]; exact isCompact_singleton
  have hzφ : z∈tsupport φ := by rw [singleton_point_tsupport]; exact mem_singleton z
  have hσp : ∀ᵐ ω ∂P, (σ ω:ℝ≥0∞)<ζ ω ∧ (∃ u, IsForwardSol (rpath (W · ω)) z (σ ω) u) ∧
      δ≤(fwdMap (rpath (W · ω)) (σ ω) z).im ∧ (σ ω:ℝ)≤N ∧
      ∀ s≤σ ω, |W s ω|≤R ∧ |B s ω|≤R ∧ (∀ i, |VL i s ω|≤R) ∧ ∀ i, |VR i s ω|≤R := by
    filter_upwards [hGae] with ω hω
    obtain ⟨-, -, hσζ,hN,hR,hK⟩ := hgood ω hω
    exact ⟨hσζ,(hK z hzφ).1,(hK z hzφ).2,hN,hR⟩
  obtain ⟨L,hL⟩ := exists_abs_meanVal_le (φ:=φ) hφ hφc hδ (κ:=q) (ρL:=w.ρL) (ρR:=w.ρR)
    (W:=W) (VL:=VL) (VR:=VR) (B:=B) (ζ:=ζ) (xL:=w.xL) (xR:=w.xR) (σ:=σ) (R:=R) (N:=N)
  have hbounded : ∀ᵐ ω ∂P, ∀ t≤σ ω, |couplingMean q (rpath (W · ω)) t (U ω t) z|≤L := by
    filter_upwards [hGae] with ω hω t ht
    change |couplingMean q (fun s : ℝ => W s.toNNReal ω) t (ambientEvolutionMean q w W VL VR ω t) z|≤L
    rw [(hgood ω hω).couplingMean_eq_meanVal hφ hzφ ht (hu ω t)]
    exact hL ω (hgood ω hω) z hzφ t ht
  have hm : ∀ᵐ ω ∂P, couplingMean q (rpath (W · ω)) 0 (U ω 0) z=w.mean q z := by
    filter_upwards [hE.2.2.2.2] with ω hω
    have hw0 : W 0 ω = 0 := hω.1
    have hL0 : (fun i => VL i 0 ω-W 0 ω)=w.xL := by
      funext i
      rw [hw0,sub_zero]
      exact hω.2.1 i
    have hR0 : (fun i => VR i 0 ω-W 0 ω)=w.xR := by
      funext i
      rw [hw0,sub_zero]
      exact hω.2.2.1 i
    have hU0 := hu ω 0
    rw [hL0,hR0] at hU0
    obtain ⟨u,hu0,huniq⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData q w.ρL w.ρR w.xL w.xR
    have hz0 : z≠0 := fun he => by have h : 0<z.im := hz; rw [he,zero_im] at h; exact (lt_irrefl _ h).elim
    rw [Coupling.MartMeans2.couplingMean_zero q (by simpa [Ito.rpath] using hω.1) _ hz0]
    exact (huniq _ hU0 hz).trans (huniq _ (mean_ext w q) hz).symm
  obtain ⟨hgi,hgint,hgread⟩ := ambient_protected_coeff_data hz hδ (isIntegratedSLEEvolution_usualAugmentation hE).2.1 hGm hσ hgood
  have hread : ∀ᵐ ω ∂P, ∀ᵐ u ∂volume.restrict (Ioi 0), u<(σ ω:ℝ) →
      ambientProtectedCoeff W ζ σ G z ω u=(2/fwdMap (rpath (W · ω)) u z).im := by
    filter_upwards [hGae] with ω hω
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu hlt
    exact hgread ω hω u hu.le hlt
  have h := ambient_evolution_point_mean hE hq hBc hz hσ hδ hσp U hu hm hbounded hgi hgint hread
  have hY := ambient_continuous_brownian_sqMart (isFilteredBrownianReal_usualAugmentation hE.1) hBc (show IsStoppingTime (usualAugmentation F P) (stopE σ) from hσ)
  have hNeg := N21_1Pair.restart_tendstoInMeasure_sub
    (fun _ => aestronglyMeasurable_const (b:=(0:ℝ))) (fun n => (hY.memLp_elemSum (hgi.adapted n) (hgi.abs_coef_le n)).aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => tendsto_const_nhds)) h
  refine ⟨ambient_isIntegrand_neg hgi,?_⟩
  refine (hNeg.congr_left (fun n => ae_of_all _ fun ω => ?_)).congr_right (ae_of_all _ fun ω => ?_)
  · change 0-predSum _ _ n ω=predSum _ g n ω
    rw [zero_sub,ambient_predSum_neg]
  · change 0-(couplingMean q (rpath (W · ω)) (σ ω) (U ω (σ ω)) z-w.mean q z)=_
    ring

end IGBlueprint.Lib.N4_1
