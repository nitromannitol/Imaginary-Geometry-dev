import IGBlueprint.Lib.N4_1ProtectedMean
import IGBlueprint.Lib.N4_1AmbientBrownianStop
import IGBlueprint.Lib.N4_1ProtectedPoisson

/-! The pointwise protected mean integral depends only on the integrated
SLE evolution, not on the presence of a field in its probability space.
It can therefore be applied to the actual image evolution under the
locally equivalent chart law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {q : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
  {W B : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

set_option maxHeartbeats 900000 in
theorem ambient_evolution_point_mean (hE : IsIntegratedSLEEvolution q xL xR ρL ρR P F W VL VR B ζ)
    (hq : 0<q) (hBc : ∀ ω, Continuous (B · ω)) {z : ℂ} (hz : z∈H)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime (usualAugmentation F P) (fun ω => (σ ω:WithTop ℝ≥0)))
    {δ R N : ℝ} (hδ : 0<δ)
    (hprot : ∀ᵐ ω ∂P, (σ ω:ℝ≥0∞)<ζ ω ∧
      (∃ u, IsForwardSol (rpath (W · ω)) z (σ ω) u) ∧
      δ≤(fwdMap (rpath (W · ω)) (σ ω) z).im ∧ (σ ω:ℝ)≤N ∧
      ∀ s≤σ ω, |W s ω|≤R ∧ |B s ω|≤R ∧ (∀ i, |VL i s ω|≤R) ∧ ∀ i, |VR i s ω|≤R)
    (U : Ω → ℝ≥0 → ℂ → ℝ)
    (hU : ∀ ω s, IsBoundedHarmonicExtension
      (forceBoundaryData q ρL ρR (fun i => VL i s ω-W s ω) (fun i => VR i s ω-W s ω))
      (forceJumpSet (fun i => VL i s ω-W s ω) (fun i => VR i s ω-W s ω)) (U ω s))
    {m L : ℝ} (hm : ∀ᵐ ω ∂P, couplingMean q (rpath (W · ω)) 0 (U ω 0) z=m)
    (hbounded : ∀ᵐ ω ∂P, ∀ t≤σ ω, |couplingMean q (rpath (W · ω)) t (U ω t) z|≤L)
    {g : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand (usualAugmentation F P) g K)
    (hgm : ∀ ω b, IntegrableOn (g ω) (Ioc 0 b))
    (hread : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      u<(σ ω:ℝ) → g ω u=(2/fwdMap (rpath (W · ω)) u z).im) :
    TendstoInMeasure P (predSum (stoppedProcess B (stopE σ)) g) atTop
      (fun ω => couplingMean q (rpath (W · ω)) (σ ω) (U ω (σ ω)) z-m) := by
  have hstop : IsStoppingTime (usualAugmentation F P) (stopE σ) := hσ
  obtain ⟨M,hM,hMae⟩ := exists_martingale_couplingMean_usualAugmentation hE hq hz hσ hδ hprot U hU
  obtain ⟨C,hC,hCae⟩ := exists_martingale_couplingMean_mul_B_usualAugmentation hE hq hz hσ hδ hprot U hU
  obtain ⟨S,hS,hSae⟩ := exists_martingale_couplingMean_sq_usualAugmentation hE hq hz hσ hδ hprot U hU
  let Y := stoppedProcess B (stopE σ)
  let M' := fun t ω => M t ω-m
  let C' := fun t ω => C t ω-m*Y t ω
  let S' := fun t ω => S t ω-2*m*M t ω+m^2
  let T := N.toNNReal
  have hY := ambient_continuous_brownian_sqMart (isFilteredBrownianReal_usualAugmentation hE.1) hBc hstop
  have hM' : Martingale M' (usualAugmentation F P) P := hM.sub (martingale_const _ _ m)
  have hC' : Martingale C' (usualAugmentation F P) P := hC.sub (hY.mart.smul m)
  have hS' : Martingale S' (usualAugmentation F P) P := (hS.sub (hM.smul (2*m))).add (martingale_const _ _ (m^2))
  have hMb (t : ℝ≥0) : ∀ᵐ ω ∂P, |M' t ω|≤L+|m| := by
    filter_upwards [hMae,hbounded] with ω h1 h2
    exact (abs_sub _ _).trans (add_le_add (by rw [h1 t]; exact h2 _ (min_le_right _ _)) le_rfl)
  have hσT : ∀ᵐ ω ∂P, σ ω≤T := hprot.mono fun ω h => NNReal.le_toNNReal_of_coe_le h.2.2.2.1
  have hMf (t : ℝ≥0) (ht : T≤t) : M' t=ᵐ[P] M' T := by
    filter_upwards [hMae,hσT] with ω h1 h2
    dsimp [M']
    rw [h1 t,h1 T,min_eq_right (h2.trans ht),min_eq_right h2]
  have hM0 : M' 0=ᵐ[P] 0 := by
    filter_upwards [hMae,hm] with ω h1 h2
    rw [show M' 0 ω=M 0 ω-m from rfl,h1 0,min_eq_left (show (0:ℝ≥0)≤σ ω from zero_le)]
    change couplingMean q (rpath (W · ω)) 0 (U ω 0) z-m=0
    rw [h2,sub_self]
  have hdrift : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ k : ℕ,
      driftT (fun x u => g x u^k) (stopE σ) t ω=
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),((2/fwdMap (rpath (W · ω)) u z).im)^k := by
    filter_upwards [hread] with ω hω
    intro t k
    rw [show stopE σ = (fun ω => (σ ω:ℝ≥0∞)) from rfl,ambient_driftT_finite,
      intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg,
      intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (show Ioo 0 ((min t (σ ω):ℝ≥0):ℝ)⊆Ioi 0 from Ioo_subset_Ioi_self) hω,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo 0 ((min t (σ ω):ℝ≥0):ℝ)))] with u he hu
    rw [he (hu.2.trans_le (NNReal.coe_le_coe.2 (min_le_right t (σ ω))))]
  have hCr (t : ℝ≥0) : C' t=ᵐ[P] fun ω => M' t ω*Y t ω-driftT g (stopE σ) t ω := by
    filter_upwards [hMae,hCae,hdrift] with ω hm hc hd
    dsimp [C',M',Y]
    have he := hd t 1
    simp only [pow_one] at he
    change driftT g (stopE σ) t ω=∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),(2/fwdMap (fun s : ℝ => W s.toNNReal ω) u z).im at he
    rw [hm t,hc t,he]
    change _ = _
    rw [show stoppedProcess B (stopE σ) t ω=B (min t (σ ω)) ω from by
      change B ((min (t:WithTop ℝ≥0) (σ ω:WithTop ℝ≥0)).untopA) ω = _
      rw [←WithTop.coe_min]
      rfl]
    ring
  have hSr (t : ℝ≥0) : S' t=ᵐ[P] fun ω => M' t ω^2-driftT (fun ω u => g ω u^2) (stopE σ) t ω := by
    filter_upwards [hMae,hSae,hdrift] with ω hm hs hd
    dsimp [S',M']
    have he := hd t 2
    change driftT (fun x u => g x u^2) (stopE σ) t ω=∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),((2/fwdMap (fun s : ℝ => W s.toNNReal ω) u z).im)^2 at he
    rw [hm t,hs t,he]
    ring
  have hDrift (t : ℝ≥0) : Integrable (driftT g (stopE σ) t) P := by
    have hi := integrable_bdd_mul_ae ((hY.memLp t).integrable one_le_two) (hM'.integrable t).aestronglyMeasurable (hMb t)
    refine (hi.sub (hC'.integrable t)).congr ?_
    filter_upwards [hCr t] with ω hω
    simp only [Pi.sub_apply,hω]
    ring
  have henergy : ∀ᵐ ω ∂P, driftT (fun ω u => g ω u^2) (stopE σ) T ω=
      ∫ u in below (stopE σ) ω∩Ioi 0,g ω u^2 := by
    filter_upwards [hσT] with ω hω
    have hset : Ioc 0 (T:ℝ)∩below (stopE σ) ω=below (stopE σ) ω∩Ioi 0 := by
      ext u
      simp only [mem_inter_iff]
      constructor
      · exact fun hu => ⟨hu.2,hu.1.1⟩
      · intro hu
        have h := (max_lt_of_ofReal_lt hu.1).le
        exact ⟨⟨hu.2,(le_max_left u 0).trans (h.trans (NNReal.coe_le_coe.2 hω))⟩,hu.1⟩
    rw [driftT,hset]
  obtain ⟨I,hI,hIL,hIp⟩ := hY.exists_limit_predSum hstop.measurable' hg
  have he := protected_point_integral_eq hY hstop.measurable' hg hI hIL hM' hMb hMf hM0 hgm hDrift hC' hCr hS' hSr henergy
  apply hIp.congr_right
  filter_upwards [he,hMae,hσT] with ω he hm hT
  rw [←he]
  dsimp [M']
  rw [hm T,min_eq_right hT]
  rfl

end IGBlueprint.Lib.N4_1
