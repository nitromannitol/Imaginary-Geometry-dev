import IGBlueprint.Lib.N27_3K6Mart

/-!
# K6, part A.3: the probability that the observable reaches a high level

Between the restart time `q` and the stopping time the observable grows, in expectation, by at most the drift energy;
so on the event that it stays below `m` up to `q` it reaches the level `K` with probability at most `(m + C + 1)/K`.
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
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {T : ℕ → Ω → ℝ≥0} {q : ℝ≥0} {C n K m : ℕ}

section Integrable

variable (hgood : ∀ ω ∈ G, IsGBGood κ xL xR ρL ρR W VL VR B ζ T ω) (hTn : ∀ n ω, T n ω ≤ n)
  (hy : 0 < xR j₀) (hxk : 0 < xR k) (hkj : k ≤ j₀) (hkjx : xR k < xR j₀)

include hgood hTn hy hxk hkj hkjx in
/-- **The generator is integrable along a good path up to `σ`**: it is a combination, with coefficients continuous on
`[0, σ]`, of the force densities. -/
theorem intervalIntegrable_hGen (hκ : 0 ≤ κ) {ω : Ω} (hω : ω ∈ G) :
    IntervalIntegrable (hGen κ xL xR ρL ρR k j₀ G W VL VR B ω) volume 0 (lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω) := by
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
  have hc1 : ContinuousOn (fun s => hH1 (Yf s) / (VR k s.toNNReal ω - W s.toNNReal ω))
      (Icc 0 (σ : ℝ)) :=
    (continuous_hH1.comp_continuousOn hYc).div ((hcv k).sub hcw) fun s hs => (hopos s hs).ne'
  have hc2 : ContinuousOn (fun s => hH1 (Yf s) / (VR j₀ s.toNNReal ω - VR k s.toNNReal ω))
      (Icc 0 (σ : ℝ)) :=
    (continuous_hH1.comp_continuousOn hYc).div ((hcv j₀).sub (hcv k)) fun s hs => (hepos s hs).ne'
  have hc3 : ContinuousOn (fun s => 1 / 2 * (κ * (hH2 (Yf s) - hH1 (Yf s)) /
      (VR k s.toNNReal ω - W s.toNNReal ω) ^ 2)) (Icc 0 (σ : ℝ)) := by
    refine continuousOn_const.mul (ContinuousOn.div (continuousOn_const.mul
      ((continuous_hH2.comp_continuousOn hYc).sub (continuous_hH1.comp_continuousOn hYc)))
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
        IntervalIntegrable.sum (Finset.univ : Finset (Fin nL)) fun i _ => (hLi i).const_mul (ρL i)
    have a2 : IntervalIntegrable (fun s : ℝ => ∑ j, ρR j * (2 / (VR j s.toNNReal ω - W s.toNNReal ω)))
        volume 0 σ := by
      simpa only [Finset.sum_fn] using
        IntervalIntegrable.sum (Finset.univ : Finset (Fin nR)) fun j _ => (hRi j).const_mul (ρR j)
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
  unfold hGen
  rw [itoGen_hObs κ xL xR ρL ρR k j₀ hκ (hmem s hs'), hO s hs', hE' s hs']
  have h1 := (hopos s hs').ne'
  have h2 := (hepos s hs').ne'
  simp only [hYf]
  field_simp

end Integrable

/-- **The variable** `Z = m + C + 1 + (M_n - M_q)`. -/
def hZ (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)
    (S : ℝ) (G : Set Ω) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (T : ℕ → Ω → ℝ≥0) (q : ℝ≥0) (C n K m : ℕ) (ω : Ω) : ℝ :=
  (m : ℝ) + C + 1 + (hMart κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K n ω -
    hMart κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K q ω)

/-- The event that the stopped observable stays below `m` up to `q`. -/
def hSet (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)
    (S : ℝ) (G : Set Ω) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (T : ℕ → Ω → ℝ≥0) (q : ℝ≥0) (C n m : ℕ) : Set Ω :=
  {ω | MathFin.exitTime (hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n) m ω ≤ q}ᶜ

section Z

variable (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) (hGm : MeasurableSet G)
  (hGc : P Gᶜ = 0) (hgood : ∀ ω ∈ G, IsGBGood κ xL xR ρL ρR W VL VR B ζ T ω)
  (hT : ∀ n, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T n ω : WithTop ℝ≥0))
  (hTn : ∀ n ω, T n ω ≤ n) (hy : 0 < xR j₀) (hxk : 0 < xR k) (hkj : k ≤ j₀) (hkjx : xR k < xR j₀)

include hE hGm hGc hgood hT hTn hy hxk hkj hkjx in
theorem measurableSet_hSet : MeasurableSet[usualAugmentation 𝓕 P q]
    (hSet κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n m) :=
  ((MathFin.isStoppingTime_exitTime_of_measurable (measurable_hX hE hGm hGc hgood hT hy)
    (continuous_hX hgood hTn hy hxk hkj hkjx) m) q).compl

include hgood hTn hy hxk hkj hkjx in
theorem lt_of_mem_hSet {ω : Ω} (h : ω ∈ hSet κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n m) :
    hX κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n q ω < m := by
  by_contra hcon
  push Not at hcon
  exact h ((MathFin.exitTime_le_iff (continuous_hX hgood hTn hy hxk hkj hkjx) m q ω).2
    ⟨q, ⟨zero_le, le_rfl⟩, hcon.trans (le_abs_self _)⟩)

theorem hStop_le_horizon (ω : Ω) : hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω ≤ n :=
  (hStop_le_lowStop ω).trans (lowStop_le_horizon ω)

theorem hMart_eq_of_le {ω : Ω} (hσ : hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω ≤ q) :
    hMart κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K n ω =
      hMart κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K q ω := by
  simp only [hMart, min_eq_right hσ, min_eq_right (hStop_le_horizon ω)]

include hE hGm hGc hgood hTn hy hxk hkj hkjx in
/-- **`Z` dominates the observable** at the stopping time. -/
theorem hY_le_hZ (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hS : S ≤ κ / 2 - 4) (hρ : rhoY xR ρR j₀ = 0) {ω : Ω}
    (hω : ω ∈ G) (hmem : ω ∈ hSet κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n m)
    (hqσ : q ≤ hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω) :
    hY W VR k j₀ ω (hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω) ≤
      hZ κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K m ω := by
  set σ' := lowStop κ ρL xR ρR k j₀ S G W VL VR B ζ T q C n ω with hσ'def
  set σ := hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω with hσdef
  have hσσ' : σ ≤ σ' := hStop_le_lowStop ω
  set gen : ℝ → ℝ := hGen κ xL xR ρL ρR k j₀ G W VL VR B ω with hgen
  set θ := lowTheta κ ρL xR ρR k j₀ S G W VL VR ζ q n
  have hσn : σ ≤ n := hStop_le_horizon ω
  have hgσ' : IntervalIntegrable gen volume 0 σ' :=
    intervalIntegrable_hGen hgood hTn hy hxk hkj hkjx hκ.le hω
  have hgσ : IntervalIntegrable gen volume 0 σ := hgσ'.mono_set (by
    rw [uIcc_of_le σ.coe_nonneg, uIcc_of_le σ'.coe_nonneg]
    exact Icc_subset_Icc le_rfl (by exact_mod_cast hσσ'))
  have hsub : uIcc (0 : ℝ) q ⊆ uIcc 0 σ := by
    rw [uIcc_of_le q.coe_nonneg, uIcc_of_le σ.coe_nonneg]
    exact Icc_subset_Icc le_rfl (by exact_mod_cast hqσ)
  have hgq : IntervalIntegrable gen volume 0 q := hgσ.mono_set hsub
  have hgqσ : IntervalIntegrable gen volume q σ := hgq.symm.trans hgσ
  have hcoord : ∀ t ≤ σ, hObs κ xL xR ρL ρR k j₀ (coordG xL xR G W VL VR j₀ t ω, Sec2.TwoSeed.brownG G B t ω) =
      hY W VR k j₀ ω t := fun t ht =>
    hObs_coord hgood hω (lt_zeta_of_le hgood (fun ω => lowStop_le_locG ω) hω (ht.trans hσσ'))
  have hM : hMart κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K n ω -
      hMart κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K q ω =
      (hY W VR k j₀ ω σ - hY W VR k j₀ ω q) - ∫ s in (q : ℝ)..σ, gen s := by
    simp only [hMart]
    rw [← hσdef, min_eq_right hσn, min_eq_left hqσ, ← intervalIntegral.integral_interval_sub_left hgσ hgq,
      hcoord σ le_rfl, hcoord q hqσ]
    ring
  have hXq : hY W VR k j₀ ω q < m := by
    have h := lt_of_mem_hSet hgood hTn hy hxk hkj hkjx hmem
    rwa [hX_eq hgood hω, ← hσ'def, min_eq_left (hqσ.trans hσσ')] at h
  have hint : ∫ s in (q : ℝ)..σ, gen s ≤ (C : ℝ) + 1 := by
    rcases hqσ.lt_or_eq with hlt | heq
    swap
    · have : (q : ℝ) = σ := by exact_mod_cast heq
      rw [this, intervalIntegral.integral_same]
      positivity
    have hσ0 : 0 < σ := lt_of_le_of_lt (zero_le (a := q)) hlt
    have hqσr : (q : ℝ) ≤ σ := by exact_mod_cast hqσ
    have hθp := isStronglyProgressive_lowTheta (κ := κ) (k := k) (j₀ := j₀) (S := S) (q := q) (n := n)
      hE hGm hGc hgood
    have hθ2 : IsStronglyProgressive (usualAugmentation 𝓕 P) (fun t ω => θ t ω ^ 2) := fun t => (hθp t).pow 2
    have hθi : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => θ s.toNNReal ω ^ 2) volume a b := fun a b => by
      refine intervalIntegrable_time hθ2 (C := cmpBound κ (G12.dlt n)
        (fun j => refW nL xR ρR k j₀ S j - actW ρL ρR j) ^ 2) (fun t ω => ?_) ω a b
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_lowTheta_le t ω) 2
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hqσr hgqσ (hθi q σ)
      fun s hs => hGen_le (S := S) (C := C) (n := n) hgood hTn hy hxk hkj hkjx hκ hκ4 hS hρ hω
        ⟨hs.1, hs.2.trans_le (by exact_mod_cast hσσ')⟩
    refine hmono.trans ?_
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hθi 0 q) (hθi q σ)
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..q, θ s.toNNReal ω ^ 2 :=
      intervalIntegral.integral_nonneg q.coe_nonneg fun s _ => sq_nonneg _
    have hex := lowStop_le_energy (κ := κ) (ρL := ρL) (xR := xR) (ρR := ρR) (k := k) (j₀ := j₀) (S := S)
      (G := G) (W := W) (VL := VL) (VR := VR) (B := B) (ζ := ζ) (T := T) (q := q) (C := C) (n := n) ω
    have hab := MathFin.abs_le_N_of_le_exitTime (continuous_lowEnergy hE hGm hGc hgood) hσ0
      (le_trans (WithTop.coe_le_coe.2 hσσ') hex)
    have hEσ : lowEnergy κ ρL xR ρR k j₀ S G W VL VR ζ q n σ ω = ∫ s in (0 : ℝ)..σ, θ s.toNNReal ω ^ 2 := rfl
    rw [hEσ] at hab
    push_cast at hab
    linarith [(abs_le.1 hab).2]
  simp only [hZ]
  rw [hM]
  linarith

include hE hGm hGc hgood hTn hy hxk hkj hkjx in
/-- **`Z ≥ 0`** on the event. -/
theorem hZ_nonneg (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hS : S ≤ κ / 2 - 4) (hρ : rhoY xR ρR j₀ = 0) {ω : Ω}
    (hmem : ω ∈ hSet κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n m) :
    0 ≤ hZ κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K m ω := by
  by_cases h : hStop κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K ω ≤ q
  · simp only [hZ]
    rw [hMart_eq_of_le h, sub_self, add_zero]
    positivity
  push Not at h
  have hω : ω ∈ G := by
    by_contra hω
    have h0 := (hStop_le_locG (κ := κ) (xL := xL) (ρL := ρL) (xR := xR) (ρR := ρR) (k := k) (j₀ := j₀) (S := S)
      (G := G) (W := W) (VL := VL) (VR := VR) (B := B) (ζ := ζ) (T := T) (q := q) (C := C) (n := n) (K := K)
      ω).trans (G12.locG_of_not_mem hω).le
    exact absurd (h.trans_le h0) (not_lt.2 (zero_le (a := q)))
  exact (hH_nonneg _).trans (hY_le_hZ hE hGm hGc hgood hTn hy hxk hkj hkjx hκ hκ4 hS hρ hω hmem h.le)

include hE hGm hGc hgood hT hTn hy hxk hkj hkjx in
/-- **Markov's inequality** on the event. -/
theorem measure_hZ_ge_le [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hS : S ≤ κ / 2 - 4)
    (hρ : rhoY xR ρR j₀ = 0) (hqn : q ≤ n) (hK : 0 < K) :
    P (hSet κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n m ∩
        {ω | (K : ℝ) ≤ hZ κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K m ω}) ≤
      ENNReal.ofReal (((m : ℝ) + C + 1) / K) := by
  set A := hSet κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n m with hA
  set M := hMart κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K with hMdef
  set Z := hZ κ xL xR ρL ρR k j₀ S G W VL VR B ζ T q C n K m with hZdef
  have hM : Martingale M (usualAugmentation 𝓕 P) P := martingale_hMart hE hGm hGc hgood hT hTn hy hxk hkj hkjx
  have hAq : MeasurableSet[usualAugmentation 𝓕 P q] A := measurableSet_hSet hE hGm hGc hgood hT hTn hy hxk hkj hkjx
  have hAm : MeasurableSet A := (usualAugmentation 𝓕 P).le q _ hAq
  have hZi : Integrable Z P := (integrable_const _).add ((hM.integrable _).sub (hM.integrable _))
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hnn : 0 ≤ᵐ[P] A.indicator Z := Eventually.of_forall fun ω => by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      exact hZ_nonneg hE hGm hGc hgood hTn hy hxk hkj hkjx hκ hκ4 hS hρ hω
    · rw [indicator_of_notMem hω]; rfl
  have hmk := mul_meas_ge_le_integral_of_nonneg hnn (hZi.indicator hAm) K
  have heq := hM.setIntegral_eq hqn hAq
  have hval : ∫ ω, A.indicator Z ω ∂P ≤ (m : ℝ) + C + 1 := by
    rw [integral_indicator hAm]
    have h1 : ∫ ω in A, Z ω ∂P = (∫ _ω in A, ((m : ℝ) + C + 1) ∂P) + ∫ ω in A, (M n ω - M q ω) ∂P :=
      integral_add (integrable_const _) ((hM.integrable _).sub (hM.integrable _)).integrableOn
    have h2 : ∫ ω in A, (M n ω - M q ω) ∂P = (∫ ω in A, M n ω ∂P) - ∫ ω in A, M q ω ∂P :=
      integral_sub (hM.integrable _).integrableOn (hM.integrable _).integrableOn
    rw [h1, h2, heq, sub_self, add_zero, setIntegral_const, smul_eq_mul]
    have h3 : P.real A ≤ 1 := measureReal_le_one
    have h4 : (0 : ℝ) ≤ (m : ℝ) + C + 1 := by positivity
    nlinarith
  have hle : P.real (A ∩ {ω | (K : ℝ) ≤ Z ω}) ≤ ((m : ℝ) + C + 1) / K := by
    rw [le_div_iff₀ hK', mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hK'.le) (hmk.trans hval)
    rintro ω ⟨h1, h2⟩
    show (K : ℝ) ≤ A.indicator Z ω
    rwa [indicator_of_mem h1]
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hle

end Z

end IGBlueprint.Lib.N27_3K6
