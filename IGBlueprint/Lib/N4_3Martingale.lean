/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
Adapted from InteractingSLE.Spec.Supplement.G12LowMart to the
decreasing barrier in the nonpositive terminal drift regime.
-/
import IGBlueprint.Lib.N4_3Observable
import InteractingSLE.Spec.Supplement.G12LowMart

set_option autoImplicit false
noncomputable section
open InteractingSLE InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
namespace IGBlueprint.Lib.N4_3

open Set Filter MeasureTheory ProbabilityTheory Topology Finset
open scoped NNReal ENNReal
open G12 (GCoord gDriftLin gDriftLin₀ g12Dens coordG densG gapStopG locG kbG coordAtG densAtG clockAt kcG)
open Supp8.GB5 (IsGBGood isFilteredBrownianReal_brownG_gb continuous_brownG_gb measurableSet_good_usual'
  abs_le_norm_state nonneg_of_le_hitBelow continuousOn_stateAt_gb)

variable {nL nR : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
  {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {k j₀ : Fin nR} {S : ℝ}
  {G : Set Ω} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {T : ℕ → Ω → ℝ≥0} {q : ℝ≥0} {C n : ℕ}

section Mart

variable (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) (hGm : MeasurableSet G)
  (hGc : P Gᶜ = 0) (hgood : ∀ ω ∈ G, IsGBGood κ xL xR ρL ρR W VL VR B ζ T ω)
  (hT : ∀ n, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T n ω : WithTop ℝ≥0))
  (hTn : ∀ n ω, T n ω ≤ n) (hy : 0 < xR j₀) (hxk : 0 < xR k) (hkj : k ≤ j₀) (hkjx : xR k < xR j₀)

include hE hGm hGc hgood hT hTn hy hxk hkj hkjx in

theorem martingale_freshObs (α : ℝ) :
    Martingale (fun t ω =>
      freshObs κ xL xR ρL ρR k j₀ α
          (coordG xL xR G W VL VR j₀ (min t (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω)) ω,
            Sec2.TwoSeed.brownG G B (min t (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω)) ω) -
        ∫ s in (0 : ℝ)..(min t (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω) : ℝ≥0),
          Ito.itoGen (freshObs κ xL xR ρL ρR k j₀ α)
            (coordG xL xR G W VL VR j₀ s.toNNReal ω, Sec2.TwoSeed.brownG G B s.toNNReal ω)
            (densG G W VL VR j₀ s ω)) (usualAugmentation 𝓕 P) P :=
  martingale_of_le_locG hE hGm hGc hgood hTn hy (isStoppingTime_lowStop hE hGm hGc hgood hT)
    (fun ω => lowStop_le_locG ω) (isOpen_lowRegion κ xL xR ρL ρR k j₀)
    (contDiffOn_freshObs κ xL xR ρL ρR k j₀ α) isCompact_lowKc (lowKc_subset hxk hkjx)
    (fun _ _ ht => mem_lowKc hgood hTn hy hkj hkjx ht)

include hgood hTn hy hxk hkj hkjx in

theorem intervalIntegrable_itoGen_freshObs (hκ : 0 ≤ κ) (α : ℝ) {ω : Ω} (hω : ω ∈ G) :
    IntervalIntegrable (fun s : ℝ => Ito.itoGen (freshObs κ xL xR ρL ρR k j₀ α)
      (coordG xL xR G W VL VR j₀ s.toNNReal ω, Sec2.TwoSeed.brownG G B s.toNNReal ω) (densG G W VL VR j₀ s ω))
      volume 0 (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω) := by
  set σ := lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω with hσdef
  have hF := (hgood ω hω).1.isForcePath
  have hσle : ∀ ω, lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω ≤ locG xR j₀ G W VL VR B ζ T n ω :=
    fun ω => lowStop_le_locG ω
  have hlife : G11.IsMarkLife (W · ω) (VR j₀ · ω) (ζ ω) σ := isMarkLife_of_le hgood hy hσle hω
  have hmaps : MapsTo Real.toNNReal (Icc 0 (σ : ℝ)) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} := fun r hr =>
    Sec2.toNNReal_lt_of_mem_Icc hlife.1 hr
  have hcw : ContinuousOn (fun s : ℝ => W s.toNNReal ω) (Icc 0 (σ : ℝ)) :=
    hF.continuousOn_w.comp continuous_real_toNNReal.continuousOn hmaps
  have hcv : ∀ j, ContinuousOn (fun s : ℝ => VR j s.toNNReal ω) (Icc 0 (σ : ℝ)) := fun j =>
    (hF.continuousOn_vR j).comp continuous_real_toNNReal.continuousOn hmaps
  -- the gaps on `[0, σ]`
  have hmem : ∀ s ∈ Icc (0 : ℝ) σ,
      (coordG xL xR G W VL VR j₀ s.toNNReal ω, Sec2.TwoSeed.brownG G B s.toNNReal ω) ∈
        lowRegion κ xL xR ρL ρR k j₀ := fun s hs =>
    lowKc_subset hxk hkjx (mem_lowKc hgood hTn hy hkj hkjx (Sec2.toNNReal_le_of_mem_Icc hs))
  have hO : ∀ s ∈ Icc (0 : ℝ) σ, lowO κ xL xR ρL ρR k
      (coordG xL xR G W VL VR j₀ s.toNNReal ω, Sec2.TwoSeed.brownG G B s.toNNReal ω) =
        VR k s.toNNReal ω - W s.toNNReal ω := fun s hs => lowO_coord hgood hω (hmaps hs)
  have hE' : ∀ s ∈ Icc (0 : ℝ) σ, lowE k j₀
      (coordG xL xR G W VL VR j₀ s.toNNReal ω, Sec2.TwoSeed.brownG G B s.toNNReal ω) =
        VR j₀ s.toNNReal ω - VR k s.toNNReal ω := fun s _ => lowE_coord hω _
  have hopos : ∀ s ∈ Icc (0 : ℝ) σ, 0 < VR k s.toNNReal ω - W s.toNNReal ω := fun s hs => by
    rw [← hO s hs]; exact (hmem s hs).1
  have hepos : ∀ s ∈ Icc (0 : ℝ) σ, 0 < VR j₀ s.toNNReal ω - VR k s.toNNReal ω := fun s hs => by
    rw [← hE' s hs]; exact (hmem s hs).2
  -- the coefficients
  set Yf : ℝ → ℝ := fun s => Real.log (VR k s.toNNReal ω - W s.toNNReal ω) -
    Real.log (VR j₀ s.toNNReal ω - VR k s.toNNReal ω) with hYf
  have hYc : ContinuousOn Yf (Icc 0 (σ : ℝ)) :=
    (((hcv k).sub hcw).log fun s hs => (hopos s hs).ne').sub
      (((hcv j₀).sub (hcv k)).log fun s hs => (hepos s hs).ne')
  have hc1 : ContinuousOn (fun s => slope α (Yf s) / (VR k s.toNNReal ω - W s.toNNReal ω))
      (Icc 0 (σ : ℝ)) :=
    ((continuous_slope α).comp_continuousOn hYc).div ((hcv k).sub hcw) fun s hs => (hopos s hs).ne'
  have hc2 : ContinuousOn (fun s => slope α (Yf s) / (VR j₀ s.toNNReal ω - VR k s.toNNReal ω))
      (Icc 0 (σ : ℝ)) :=
    ((continuous_slope α).comp_continuousOn hYc).div ((hcv j₀).sub (hcv k)) fun s hs => (hepos s hs).ne'
  have hc3 : ContinuousOn (fun s => 1 / 2 * (κ * (curvature α (Yf s) - slope α (Yf s)) /
      (VR k s.toNNReal ω - W s.toNNReal ω) ^ 2)) (Icc 0 (σ : ℝ)) := by
    refine continuousOn_const.mul (ContinuousOn.div (continuousOn_const.mul
      (((continuous_curvature α).comp_continuousOn hYc).sub ((continuous_slope α).comp_continuousOn hYc)))
      (((hcv k).sub hcw).pow 2) fun s hs => pow_ne_zero 2 (hopos s hs).ne')
  -- the density terms
  have hdens : ∀ s, densG G W VL VR j₀ s ω = g12Dens j₀ (W s.toNNReal ω) (fun i => VL i s.toNNReal ω)
      (fun j => VR j s.toNNReal ω) := fun s => by
    simp only [densG, hω, ↓reduceIte, densAtG]
  have hRi : ∀ j, IntervalIntegrable (fun s : ℝ => 2 / (VR j s.toNNReal ω - W s.toNNReal ω)) volume 0 σ :=
    fun j => hF.intervalIntegrable_forceR hlife.1 j
  have hLi : ∀ i, IntervalIntegrable (fun s : ℝ => 2 / (VL i s.toNNReal ω - W s.toNNReal ω)) volume 0 σ :=
    fun i => hF.intervalIntegrable_forceL hlife.1 i
  have hell : IntervalIntegrable (fun s => gDriftLin₀ ρL ρR (densG G W VL VR j₀ s ω)) volume 0 σ := by
    have a1 : IntervalIntegrable (fun s : ℝ => ∑ i, ρL i * (2 / (VL i s.toNNReal ω - W s.toNNReal ω)))
        volume 0 σ := by
      simpa only [Finset.sum_fn] using
        IntervalIntegrable.sum (univ : Finset (Fin nL)) fun i _ => (hLi i).const_mul (ρL i)
    have a2 : IntervalIntegrable (fun s : ℝ => ∑ j, ρR j * (2 / (VR j s.toNNReal ω - W s.toNNReal ω)))
        volume 0 σ := by
      simpa only [Finset.sum_fn] using
        IntervalIntegrable.sum (univ : Finset (Fin nR)) fun j _ => (hRi j).const_mul (ρR j)
    have := (a1.const_mul (-(1 / 2))).sub (a2.const_mul (1 / 2))
    refine this.congr fun s _ => ?_
    simp only [hdens, gDriftLin₀, g12Dens]
  have hX1 : IntervalIntegrable (fun s => (densG G W VL VR j₀ s ω).2.1 k - gDriftLin₀ ρL ρR
      (densG G W VL VR j₀ s ω)) volume 0 σ := by
    refine ((hRi k).congr fun s _ => ?_).sub hell
    simp only [hdens, g12Dens]
  have hX2 : IntervalIntegrable (fun s => (densG G W VL VR j₀ s ω).2.1 j₀ - (densG G W VL VR j₀ s ω).2.1 k)
      volume 0 σ := by
    refine ((hRi j₀).sub (hRi k)).congr fun s _ => ?_
    simp only [hdens, g12Dens]
  have huIcc : uIcc (0 : ℝ) σ = Icc (0 : ℝ) σ := uIcc_of_le σ.coe_nonneg
  have hsum := ((hX1.continuousOn_mul (huIcc ▸ hc1)).sub (hX2.continuousOn_mul (huIcc ▸ hc2))).add
    ((huIcc ▸ hc3).intervalIntegrable)
  refine hsum.congr fun s hs => ?_
  have hs' : s ∈ Icc (0 : ℝ) σ := by
    rw [uIoc_of_le σ.coe_nonneg] at hs; exact ⟨hs.1.le, hs.2⟩
  rw [itoGen_freshObs κ xL xR ρL ρR k j₀ α hκ (hmem s hs'), hO s hs', hE' s hs']
  have h1 := (hopos s hs').ne'
  have h2 := (hepos s hs').ne'
  simp only [hYf]
  field_simp

end Mart

end IGBlueprint.Lib.N4_3
