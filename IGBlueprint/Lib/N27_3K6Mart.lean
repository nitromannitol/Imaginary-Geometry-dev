import IGBlueprint.Lib.N27_3K6Obs

/-!
# K6, part A.2: the stopped observable and its probability bound

Up to the stopping time `lowStop` of the IG I library, cut at the first time the observable `H(log o - log e)`
reaches a level `K`, the observable minus its compensator is a martingale; the compensator is at most the drift
energy, so between a restart time `q` and the stop the observable has bounded expected growth. Hence it reaches `K`
with probability `O(1/K)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
open InteractingSLE.Supp7.G12 (GCoord gDriftLin gDriftLin₀ g12Dens rhoY coordG densG locG coordAtG densAtG clockAt)
open InteractingSLE.Supp8.GB5 (IsGBGood isFilteredBrownianReal_brownG_gb continuous_brownG_gb
  measurableSet_good_usual')
open InteractingSLE.GB7a InteractingSLE.Girsanov

variable {nL nR : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
  {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {k j₀ : Fin nR} {S : ℝ}
  {G : Set Ω} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {T : ℕ → Ω → ℝ≥0} {q : ℝ≥0} {C n K : ℕ}

/-- `H(log o - log e)` along a path. -/
def hY (W : ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (k j₀ : Fin nR) (ω : Ω) (s : ℝ≥0) : ℝ :=
  hH (Real.log (VR k s ω - W s ω) - Real.log (VR j₀ s ω - VR k s ω))

/-- The observable stopped at `lowStop`. -/
def hX (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)
    (S : ℝ) (G : Set Ω) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (T : ℕ → Ω → ℝ≥0) (q : ℝ≥0) (C n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  hObs κ xL xR ρL ρR k j₀
    (coordG xL xR G W VL VR j₀ (min t (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω)) ω,
      Sec2.TwoSeed.brownG G B (min t (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω)) ω)

/-- `lowStop` cut at the first time the observable reaches `K`. -/
def hStop (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)
    (S : ℝ) (G : Set Ω) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (T : ℕ → Ω → ℝ≥0) (q : ℝ≥0) (C n K : ℕ) (ω : Ω) : ℝ≥0 :=
  Sec2.TwoSeed.capTime (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n)
    (MathFin.exitTime (hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n) K) ω

theorem hStop_le_lowStop (ω : Ω) : hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω ≤
    lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω := Sec2.TwoSeed.capTime_le _ _ ω

theorem hStop_le_locG (ω : Ω) : hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω ≤
    locG xR j₀ G W VL VR B ζ T n ω := (hStop_le_lowStop ω).trans (lowStop_le_locG ω)

theorem measurable_hObs : Measurable (hObs κ xL xR ρL ρR k j₀) := by
  have h1 : Measurable (lowO κ xL xR ρL ρR k) := (contDiff_lowO κ xL xR ρL ρR k (n := 0)).continuous.measurable
  have h2 : Measurable (lowE (nL := nL) k j₀) := (contDiff_lowE (nL := nL) k j₀ (n := 0)).continuous.measurable
  exact (contDiff_hH (n := 0)).continuous.measurable.comp
    ((Real.measurable_log.comp h1).sub (Real.measurable_log.comp h2))

section Paths

variable (hgood : ∀ ω ∈ G, IsGBGood κ xL xR ρL ρR W VL VR B ζ T ω) (hTn : ∀ n ω, T n ω ≤ n)
  (hy : 0 < xR j₀) (hxk : 0 < xR k) (hkj : k ≤ j₀) (hkjx : xR k < xR j₀)

include hgood in
/-- On a good path the observable is `H(log o - log e)`. -/
theorem hObs_coord {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ ω) :
    hObs κ xL xR ρL ρR k j₀ (coordG xL xR G W VL VR j₀ t ω, Sec2.TwoSeed.brownG G B t ω) = hY W VR k j₀ ω t := by
  unfold hObs hY
  rw [lowO_coord hgood hω ht, lowE_coord hω]

include hgood hTn hy hxk hkj hkjx in
/-- Up to `lowStop` both gaps are positive on a good path. -/
theorem gaps_pos {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0}
    (ht : t ≤ lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω) :
    0 < VR k t ω - W t ω ∧ 0 < VR j₀ t ω - VR k t ω := by
  refine ⟨(lowDelta_pos hxk).trans_le (lowDelta_le_gap hgood hω ht), ?_⟩
  have hm := (lowKc_subset hxk hkjx (mem_lowKc hgood hTn hy hkj hkjx ht)).2
  rwa [lowE_coord hω] at hm

include hgood hTn hy hxk hkj hkjx in
theorem continuousOn_hY {ω : Ω} (hω : ω ∈ G) :
    ContinuousOn (hY W VR k j₀ ω) (Iic (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω)) := by
  have hF := (hgood ω hω).1.isForcePath
  have hsub : Iic (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω) ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} :=
    fun s hs => lt_zeta_of_le hgood (fun ω => lowStop_le_locG ω) hω hs
  have hW := hF.continuousOn_w.mono hsub
  have hV := fun j => (hF.continuousOn_vR j).mono hsub
  have hp := fun s (hs : s ∈ Iic (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω)) =>
    gaps_pos hgood hTn hy hxk hkj hkjx hω hs
  exact (contDiff_hH (n := 0)).continuous.comp_continuousOn
    ((((hV k).sub hW).log fun s hs => (hp s hs).1.ne').sub
      (((hV j₀).sub (hV k)).log fun s hs => (hp s hs).2.ne'))

include hgood in
theorem hX_eq {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) : hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n t ω =
    hY W VR k j₀ ω (min t (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω)) :=
  hObs_coord hgood hω (lt_zeta_of_le hgood (fun ω => lowStop_le_locG ω) hω (min_le_right _ _))

include hgood hTn hy hxk hkj hkjx in
theorem continuous_hX (ω : Ω) : Continuous fun t => hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n t ω := by
  by_cases hω : ω ∈ G
  · simp_rw [hX_eq hgood hω]
    exact (continuousOn_hY hgood hTn hy hxk hkj hkjx hω).comp_continuous (continuous_id.min continuous_const)
      fun t => mem_Iic.2 (min_le_right _ _)
  · simp only [hX, coordG, Sec2.TwoSeed.brownG, hω, ↓reduceIte]
    exact continuous_const

end Paths

section Mart

variable (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) (hGm : MeasurableSet G)
  (hGc : P Gᶜ = 0) (hgood : ∀ ω ∈ G, IsGBGood κ xL xR ρL ρR W VL VR B ζ T ω)
  (hT : ∀ n, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T n ω : WithTop ℝ≥0))
  (hTn : ∀ n ω, T n ω ≤ n) (hy : 0 < xR j₀) (hxk : 0 < xR k) (hkj : k ≤ j₀) (hkjx : xR k < xR j₀)

include hE hGm hGc hgood hT hy in
theorem measurable_hX (t : ℝ≥0) :
    Measurable[usualAugmentation 𝓕 P t] (hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n t) := by
  have hσ := isStoppingTime_lowStop (κ := κ) (ρL := ρL) (xR := xR) (ρR := ρR) (k := k) (j₀ := j₀) (S := S)
    (q := q) (C := C) (n := n) hE hGm hGc hgood hT
  have h1 := measurable_coordG_of_le hE hGm hGc hgood hy hσ (n := n) (fun ω => lowStop_le_locG ω) t
  have hB' := isFilteredBrownianReal_brownG_gb hE hGm hGc hgood
  have hG0 := measurableSet_good_usual' (𝓕 := 𝓕) hGm hGc 0
  have h2 : Measurable[usualAugmentation 𝓕 P t] fun ω => Sec2.TwoSeed.brownG G B
      (min t (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω)) ω := by
    have h := Ito.measurable_stopped_of_agree (X := Sec2.TwoSeed.brownG G B) hσ hB'.2.1 hG0 (0 : ℝ)
      (fun ω _ s _ => rfl) (fun ω _ => (continuous_brownG_gb hgood ω).continuousOn) t
    convert h using 2 with ω
    by_cases hω : ω ∈ G <;> simp [Sec2.TwoSeed.brownG, hω]
  exact measurable_hObs.comp (h1.prodMk h2)

include hE hGm hGc hgood hT hTn hy hxk hkj hkjx in
theorem isStoppingTime_hStop : IsStoppingTime (usualAugmentation 𝓕 P)
    fun ω => (hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω : WithTop ℝ≥0) :=
  Sec2.TwoSeed.isStoppingTime_capTime (isStoppingTime_lowStop hE hGm hGc hgood hT)
    (MathFin.isStoppingTime_exitTime_of_measurable (measurable_hX hE hGm hGc hgood hT hy)
      (continuous_hX hgood hTn hy hxk hkj hkjx) K)

/-- The generator along the path. -/
def hGen (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)
    (G : Set Ω) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ) : ℝ :=
  Ito.itoGen (hObs κ xL xR ρL ρR k j₀)
    (coordG xL xR G W VL VR j₀ s.toNNReal ω, Sec2.TwoSeed.brownG G B s.toNNReal ω) (densG G W VL VR j₀ s ω)

/-- The stopped martingale. -/
def hMart (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)
    (S : ℝ) (G : Set Ω) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (T : ℕ → Ω → ℝ≥0) (q : ℝ≥0) (C n K : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  hObs κ xL xR ρL ρR k j₀
      (coordG xL xR G W VL VR j₀ (min t (hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω)) ω,
        Sec2.TwoSeed.brownG G B (min t (hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω)) ω) -
    ∫ s in (0 : ℝ)..(min t (hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω) : ℝ≥0),
      hGen κ xL xR ρL ρR k j₀ G W VL VR B ω s

include hE hGm hGc hgood hT hTn hy hxk hkj hkjx in
theorem martingale_hMart :
    Martingale (hMart κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K) (usualAugmentation 𝓕 P) P :=
  martingale_of_le_locG hE hGm hGc hgood hTn hy
    (isStoppingTime_hStop hE hGm hGc hgood hT hTn hy hxk hkj hkjx)
    (fun ω => hStop_le_locG ω) (isOpen_lowRegion κ xL xR ρL ρR k j₀)
    (contDiffOn_hObs κ xL xR ρL ρR k j₀) isCompact_lowKc (lowKc_subset hxk hkjx)
    (fun ω _ ht => mem_lowKc hgood hTn hy hkj hkjx (ht.trans (hStop_le_lowStop ω)))

include hgood hTn hy hxk hkj hkjx in
/-- **The pointwise inequality** on `(q, lowStop)`: the generator is at most `θ²`. -/
theorem hGen_le (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hS : S ≤ κ / 2 - 4) (hρ : rhoY xR ρR j₀ = 0) {ω : Ω}
    (hω : ω ∈ G) {s : ℝ} (hs : s ∈ Ioo (q : ℝ) (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω)) :
    hGen κ xL xR ρL ρR k j₀ G W VL VR B ω s ≤ lowTheta κ ρL xR ρR k j₀ S G W VL VR ζ q n s.toNNReal ω ^ 2 := by
  set σ := lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω with hσdef
  have hF := (hgood ω hω).1.isForcePath
  have hs0 : 0 ≤ s := q.coe_nonneg.trans hs.1.le
  set t := s.toNNReal with htdef
  have ht : (t : ℝ) = s := Real.coe_toNNReal _ hs0
  have hqt : q < t := by rw [← NNReal.coe_lt_coe, ht]; exact hs.1
  have htσ : t < σ := by rw [← NNReal.coe_lt_coe, ht]; exact hs.2
  have htζ : (t : ℝ≥0∞) < ζ ω := lt_zeta_of_le hgood (fun ω => lowStop_le_locG ω) hω htσ.le
  have hsep : (t : ℝ≥0∞) < lowSep ρL xR ρR k j₀ S G W VL VR ζ q n ω := by
    have h1 := lowStop_le_sep (κ := κ) (ρL := ρL) (xR := xR) (ρR := ρR) (k := k) (j₀ := j₀) (S := S)
      (G := G) (W := W) (VL := VL) (VR := VR) (B := B) (ζ := ζ) (T := T) (q := q) (C := C) (n := n) ω
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 htσ) h1
  obtain ⟨-, hgap⟩ := lt_of_lt_sepTime (G12.dlt_pos n).le hsep hqt.le
  have hθ := cmpDrift_eq_of_mem (κ := κ) (σ := fun j => refW nL xR ρR k j₀ S j - actW ρL ρR j)
    (τ := lowSep ρL xR ρR k j₀ S G W VL VR ζ q n) (G12.dlt_pos n) (sepTime_le_lifetime (G12.dlt_pos n).le ω)
    (continuousOn_goodLife_W hgood ω)
    (fun j => continuousOn_goodLife_marks hgood j ω) hqt hsep
  have hsq := shiftIntegrand_sq_eq (κ := κ) (ρ := actW ρL ρR) (ρ' := refW nL xR ρR k j₀ S) hκ (G12.dlt_pos n)
    (w := W t ω) (u := fun j => Girsanov.allMarks VL VR j t ω) fun j hj => by
      refine (hgap j ?_).le
      by_contra hn
      simp only [IsMon, not_or, not_not] at hn
      exact hj (by rw [hn.1, hn.2.1, sub_zero])
  rw [sum_refW_sub_actW] at hsq
  simp only [allMarks_castAdd', allMarks_natAdd', neg_sq] at hsq
  have hθ2 : lowTheta κ ρL xR ρR k j₀ S G W VL VR ζ q n t ω ^ 2 =
      ((∑ i, ρL i / (W t ω - VL i t ω)) + ∑ j, (ρR j - lowRefW xR ρR k j₀ S j) / (W t ω - VR j t ω)) ^ 2 / κ := by
    rw [lowTheta, hθ, hsq]
  rw [hθ2]
  have hN := G12.w_eq_gDriftLin (j₀ := j₀) (hgood ω hω).1 htζ
  obtain ⟨ho, he⟩ := gaps_pos hgood hTn hy hxk hkj hkjx hω htσ.le
  have hgrp : ∀ j, xR j = xR j₀ → VR j t ω = VR j₀ t ω := fun j hj => G12.eq_of_forceEq_right hF hj htζ
  have key := itoGen_hObs_le κ xL xR ρL ρR k j₀ hκ hκ4 hS hρ (vL := fun i => VL i t ω)
    (vR := fun j => VR j t ω) (T := clockAt (W · ω) (VR j₀ · ω) t) (b := B t ω) (w := W t ω) hN ho he hgrp
  have hcoord : (coordG xL xR G W VL VR j₀ t ω, Sec2.TwoSeed.brownG G B t ω) =
      (((fun i => VL i t ω), (fun j => VR j t ω), clockAt (W · ω) (VR j₀ · ω) t), B t ω) := by
    simp only [coordG, Sec2.TwoSeed.brownG, hω, ↓reduceIte, coordAtG]
  have hdens : densG G W VL VR j₀ s ω = g12Dens j₀ (W t ω) (fun i => VL i t ω) (fun j => VR j t ω) := by
    simp only [densG, hω, ↓reduceIte, densAtG]
    rfl
  unfold hGen
  rw [hcoord, hdens]
  exact key

end Mart

end IGBlueprint.Lib.N27_3K6
