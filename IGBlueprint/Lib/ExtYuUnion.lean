import IGBlueprint.Lib.ExtYuTower
import InteractingSLE.Spec.Sec7.R5OutRefDecay
import InteractingSLE.Spec.Sec7.Aux2728Pocket
import InteractingSLE.Spec.Supplement.WalkUnionLaw
import InteractingSLE.Spec.Supplement.Q3ChainDet
import InteractingSLE.Spec.Supplement.SB2FinCompP38

/-!
# The field given a marked local set and the hull of a coupled curve

`Λ` is a local set of the centred field determined by it, with marks `ℋL`, and `K_s` is the hull at time `s`
of a coupled driver. `ae_char_of_sideLimits`: given the marks and the driving history up to `s`, on each
component of `ℍ ∖ (K_s ∪ Λ)` the field is Gaussian with the zero-boundary covariance, and its mean is the
coordinate transform of a bounded harmonic function `G` as soon as in a chart the boundary values of `G` agree
at all but finitely many points with those read from the coupling (points facing `K_s`) or from the mean of
the field given `Λ` alone (points away from `K_s`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open QuantumZipper (H zeroGFFTestCov fwdHull fwdMap fwdMapInv logDerivFwd chiC)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Sec7
open InteractingSLE.Sec7.PocketStopWallsFin InteractingSLE.Theorem14.SB.FinRel

/-- The data of a determined marked local set of the centred field. -/
structure MarkedSet {Ω : Type} (ℋL : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → DistOn upperHalfPlaneOpens) (Λ : Ω → Set ℂ) : Prop where
  le : ℋL ≤ mΩ
  meas : Measurable[ℋL, hittingSigma] Λ
  det : ℋL ≤ aeSigma (MeasurableSpace.comap X inferInstance) P
  reg : ∀ ω, Λ ω ⊆ H ∧ IsOpen (H \ Λ ω)
  loc : IsHistoryAvoidanceLocal ℋL Λ X P
  unb : ∀ᵐ ω ∂P, ∀ z ∈ lowerUnion (Λ ω), ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (Λ ω)) z)

variable {Ω : Type} {ℋL : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {Bm : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → DistOn upperHalfPlaneOpens}
  {u : ℂ → ℝ} {Λ : Ω → Set ℂ}

/-- The mean `m` of the field given `Λ` alone. -/
def IsMeanGiven (P : Measure Ω) (X : Ω → DistOn upperHalfPlaneOpens) (Λ : Ω → Set ℂ) (u : ℂ → ℝ)
    (m : Ω → ℂ → ℝ) : Prop :=
  ∃ g, IsLocalSetMean Λ X P g ∧ ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (m ω) (H \ Λ ω) ∧
    ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ Λ ω → g ω φ = ∫ z, (m ω z - u z) * φ z

/-- A real chart point facing the hull `K_s`: the access is read in an empty half-disc of the map of `K_s`. -/
def FacesHull (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) (U : Set ℂ) (c : Chart) (b : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ∃ x d : ℝ, 0 < d ∧ x ∉ forceJumpSet (fun i => VL i s ω - W s ω) (fun i => VR i s ω - W s ω) ∧
    fwdMapInv (fun t : ℝ => W t.toNNReal ω) s '' (H ∩ ball (x : ℂ) d) ⊆ U ∧
    Tendsto (fun y => fwdMap (fun t : ℝ => W t.toNNReal ω) s (c.2.1 y)) (𝓝[H] (ξ : ℂ)) (𝓝 (x : ℂ)) ∧
    Tendsto (fun y => (logDerivFwd (fun t : ℝ => W t.toNNReal ω) s (c.2.1 y)).im - c.2.2 (c.2.1 y))
      (𝓝[H] (ξ : ℂ)) (𝓝 0) ∧
    b ξ = forceBoundaryData κ ρL ρR (fun i => VL i s ω - W s ω) (fun i => VR i s ω - W s ω) x

/-- A real chart point away from the hull `K_s`, with the boundary value of the mean given `Λ`. -/
def FacesSet (κ : ℝ) (K Λ : Set ℂ) (m : ℂ → ℝ) (c : Chart) (b : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ∃ z₀ ∈ Λ ∪ {z : ℂ | z.im = 0}, ∃ r > 0, Tendsto c.2.1 (𝓝[H] (ξ : ℂ)) (𝓝[freeNear K Λ z₀ r] z₀) ∧
    Tendsto (fun y => m (c.2.1 y) + chiC κ * c.2.2 (c.2.1 y)) (𝓝[H] (ξ : ℂ)) (𝓝 (b ξ))

theorem measurable_regHull_driving (hC : IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR Bm ζ h) (hκ : 0 < κ)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤) (s : ℝ≥0) :
    Measurable[drivingFiltration P hX s, hittingSigma] (regHull W ζ s) := by
  have hτ := isStoppingTime_const (drivingFiltration P hX) s
  have h1 := measurable_regHull_stopping hC hκ hX hζ hτ fun _ => WithTop.coe_ne_top
  rwa [IsStoppingTime.measurableSpace_const] at h1

/-- The union with the hull is a marked local set. -/
theorem union_local (hC : IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR Bm ζ h) (hκ : 0 < κ)
    (hu : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR xL xR) (forceJumpSet xL xR) u)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤)
    (hdet : LP.IsFieldDeterminedHistory P (centredField h u) W VL VR ζ)
    (hΛ : MarkedSet ℋL P (centredField h u) Λ) (s : ℝ≥0) :
    IsHistoryAvoidanceLocal (drivingFiltration P hX s ⊔ ℋL) (fun ω => regHull W ζ s ω ∪ Λ ω) (centredField h u) P ∧
      Measurable[drivingFiltration P hX s ⊔ ℋL, hittingSigma] (fun ω => regHull W ζ s ω ∪ Λ ω) := by
  have hh0 := isZeroBoundaryGFF_centredField hC hu
  have hKm := measurable_regHull_driving hC hκ hX hζ s
  have hτ := isStoppingTime_const (drivingFiltration P hX) s
  have hKl := isHistoryAvoidanceLocal_regHull hC hκ hu hX hζ _ hτ fun _ => WithTop.coe_ne_top
  rw [IsStoppingTime.measurableSpace_const] at hKl
  refine ⟨?_, ?_⟩
  · exact Theorem14.WalkLaw.isHistoryAvoidanceLocal_union_of_det hh0.measurable
      (fun U hU => hKm (measurableSet_avoid U.isOpen hU)) (fun U hU => hΛ.meas (measurableSet_avoid U.isOpen hU))
      (Supp8.Q3Chain.drivingFiltration_le_aeSigma hdet hX s) hΛ.det hKl hΛ.loc
  · exact @measurable_union_hitting Ω (drivingFiltration P hX s ⊔ ℋL) _ _ (hKm.mono le_sup_left le_rfl)
      (hΛ.meas.mono le_sup_right le_rfl)

/-- The record at time `s`: the germs of the field near the union, the driving history and the marks. -/
abbrev unionSigma {Ω : Type} (ℋL : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → DistOn upperHalfPlaneOpens) {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hX : IsMeasurableKilledDriving W VL VR ζ) (Λ : Ω → Set ℂ) (s : ℝ≥0) : MeasurableSpace Ω :=
  germSigma (fun ω => regHull W ζ s ω ∪ Λ ω) X ⊔ (drivingFiltration P hX s ⊔ ℋL)

/-- **The field given the marks and the driving history, on a component read in a chart.** -/
theorem ae_char_of_sideLimits [StandardBorelSpace Ω]
    (hC : IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR Bm ζ h) (hκ : 0 < κ)
    (hu : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR xL xR) (forceJumpSet xL xR) u)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤)
    (hdet : LP.IsFieldDeterminedHistory P (centredField h u) W VL VR ζ)
    (hΛ : MarkedSet ℋL P (centredField h u) Λ) {m : Ω → ℂ → ℝ} (hm : IsMeanGiven P (centredField h u) Λ u m)
    (s : ℝ≥0) :
    unionSigma ℋL P (centredField h u) hX Λ s ≤ mΩ ∧
    ∀ᵐ ω ∂P, ∀ (c : Chart) (ℓ : ℂ → ℂ) (b : ℝ → ℝ) (J : Set ℝ) (G : ℂ → ℝ), c.IsConformal →
      (∃ z₀ ∈ H \ (regHull W ζ s ω ∪ Λ ω),
        (c.dom : Set ℂ) = connectedComponentIn (H \ (regHull W ζ s ω ∪ Λ ω)) z₀) →
      IsDerivLog c.1 ℓ c.dom → (∀ z ∈ c.dom, c.2.2 z = (ℓ z).im) → J.Finite →
      IsBoundedHarmonicExtension b J G →
      (∀ ξ : ℝ, ξ ∉ J → FacesHull κ ρL ρR W VL VR s ω (H \ (regHull W ζ s ω ∪ Λ ω)) c b ξ ∨
        FacesSet κ (regHull W ζ s ω) (Λ ω) (m ω) c b ξ) →
      ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ c.dom →
        ∫ ω', Complex.exp (Complex.I * (h ω' φ : ℂ))
            ∂(condExpKernel P (unionSigma ℋL P (centredField h u) hX Λ s) ω) =
          Complex.exp (Complex.I * ((∫ z, (G (c.1 z) - chiC κ * c.2.2 z) * φ z : ℝ) : ℂ)) *
            ((Real.exp (-(1 / 2) * zeroGFFTestCov c.dom φ φ) : ℝ) : ℂ) := by
  have hh0 := isZeroBoundaryGFF_centredField hC hu
  obtain ⟨hloc, hBm⟩ := union_local hC hκ hu hX hζ hdet hΛ s
  have hℋ : drivingFiltration P hX s ⊔ ℋL ≤ mΩ := sup_le ((drivingFiltration P hX).le s) hΛ.le
  have hBmΩ : Measurable[mΩ, hittingSigma] fun ω => regHull W ζ s ω ∪ Λ ω := hBm.mono hℋ le_rfl
  have hKm : Measurable[mΩ, hittingSigma] (regHull W ζ s) := measurable_regHull hX measurable_const
  have hKH : ∀ ω, regHull W ζ s ω ⊆ H := fun ω z hz => hz.1
  have hreg : ∀ ω, (regHull W ζ s ω ∪ Λ ω) ⊆ H ∧ IsOpen (H \ (regHull W ζ s ω ∪ Λ ω)) := fun ω => by
    refine ⟨union_subset (hKH ω) (hΛ.reg ω).1, ?_⟩
    have e : H \ (regHull W ζ s ω ∪ Λ ω) = (H \ regHull W ζ s ω) ∩ (H \ Λ ω) := by
      ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto
    rw [e]
    exact (R5Phase.isOpen_H_diff_regHull W ζ s ω).inter (hΛ.reg ω).2
  have hBl : IsLocalSet (fun ω => regHull W ζ s ω ∪ Λ ω) (centredField h u) P :=
    ((isLocalSet_tfae hh0 hBmΩ (Eventually.of_forall hreg)).out 1 4).1 hloc.isAvoidanceLocal
  have hΛl : IsLocalSet Λ (centredField h u) P :=
    ((isLocalSet_tfae hh0 (hΛ.meas.mono hΛ.le le_rfl) (Eventually.of_forall hΛ.reg)).out 1 4).1
      hΛ.loc.isAvoidanceLocal
  have hsζ : ∀ᵐ ω ∂P, (s : ℝ≥0∞) < ζ ω := hζ.mono fun ω hω => by rw [hω]; exact ENNReal.coe_lt_top
  have hKeq := (ae_regHull_eq hC hζ).mono fun ω hω => hω s
  have hKl := R5Same.isLocalSet_hull hC hu hX s hsζ hKeq
  obtain ⟨gB, hgB⟩ := IsLocalSet.exists_isLocalSetMean hh0 hBmΩ hBl
  have hgerm : germSigma (fun ω => regHull W ζ s ω ∪ Λ ω) (centredField h u) ≤ mΩ :=
    germSigma_le hBmΩ hh0.measurable
  have h𝒢 : unionSigma ℋL P (centredField h u) hX Λ s ≤ mΩ := sup_le hgerm hℋ
  refine ⟨h𝒢, ?_⟩
  obtain ⟨gL, hgL, hgLm⟩ := hm
  have hdK : MeasurableSpace.comap (regHull W ζ s) hittingSigma ≤
      aeSigma (MeasurableSpace.comap (centredField h u) inferInstance) P :=
    ((measurable_regHull_driving hC hκ hX hζ s).comap_le).trans
      (Supp8.Q3Chain.drivingFiltration_le_aeSigma hdet hX s)
  have hci : LQGMetric.CondIndepEv (MeasurableSpace.comap (centredField h u) inferInstance)
      (MeasurableSpace.comap (regHull W ζ s) hittingSigma) (MeasurableSpace.comap Λ hittingSigma) P :=
    Sec6.condIndepEv_of_le_aeSigma hh0.measurable.comap_le (hΛ.meas.mono hΛ.le le_rfl).comap_le hdK
  have hker := ae_forall_integral_kernel (P := P) h𝒢 hh0.measurable (Eventually.of_forall fun ω => (hreg ω).2) gB
    fun φ => Sec6.ae_condExp_exp_eq_of_component_marked hh0 hBmΩ hBl hℋ hloc hgB φ
  filter_upwards [hker, Aux2728Pocket.ae_eqOn_of_sideLimit hh0 hBmΩ hBl hgB hu.1 hu.2.1 (chiC κ),
    R5Out.ae_tendsto_rawMean_sub_ambient_of_marked hC hκ hu hX hζ s hℋ le_sup_left hBm hreg hloc
      (fun ω z hz => Or.inl hz.1) hgB,
    ae_tendsto_sub_of_union_comp hh0 hKm (hΛ.meas.mono hΛ.le le_rfl) hci hKl hΛl hΛ.unb hgB hgL, hgB.2.1, hgLm,
    hKeq, hC.1.2.2.2.2, hζ]
    with ω hkerω hside hflank ⟨w, hw, hwrep, hwlim⟩ ⟨v, hv, hvrep⟩ ⟨hmω, hmrep⟩ hKω hp hLife
  intro c ℓ b J G hc hcomp hℓ hlift hJ hG hb φ hφ
  set U : Set ℂ := H \ (regHull W ζ s ω ∪ Λ ω) with hU
  have hUo : IsOpen U := (hreg ω).2
  have hUH : U ⊆ H := sdiff_subset
  have hUL : U ⊆ H \ Λ ω := sdiff_subset_sdiff_right subset_union_right
  have hdomU : (c.dom : Set ℂ) ⊆ U := by
    obtain ⟨z₀, -, he⟩ := hcomp
    rw [he]; exact connectedComponentIn_subset _ _
  have hin : ∀ y ∈ H, c.2.1 y ∈ c.dom := fun y hy => by
    have : c.2.1 y ∈ (c.dom : Set ℂ) := by rw [hc.coe_dom]; exact mem_image_of_mem _ hy
    exact this
  have hcont : ∀ {f : ℂ → ℝ} {V : Set ℂ}, InnerProductSpace.HarmonicOnNhd f V → ContinuousOn f V :=
    fun hf z hz => (hf z hz).1.continuousAt.continuousWithinAt
  -- the mean of the union off `Λ`
  have hvw : EqOn w (fun z => v z - (m ω z - u z)) U := by
    have hcd : ContinuousOn (fun z => m ω z - u z) U := ((hcont hmω).mono hUL).sub ((hcont hu.1).mono hUH)
    refine Sec6.eqOn_of_integral_mul_eq hUo hUH hw
      (hv.sub fun z hz => (hmω z (hUL hz)).sub (hu.1 z (hUH hz))) fun ψ hψ => ?_
    rw [← hwrep ψ hψ, hvrep ψ hψ, hmrep ψ (hψ.trans hUL),
      ← integral_sub (integrable_mul_testOn (hcont hv) ψ hψ)
        (integrable_mul_testOn hcd ψ hψ)]
    congr 1; funext z; ring
  have key := hside v hv hvrep c ℓ 0 b J G hc hcomp hℓ hlift hJ hG (fun ξ hξ => by
    have hpos : ∀ᶠ y in 𝓝[H] (ξ : ℂ), y ∈ H := eventually_mem_nhdsWithin
    rcases hb ξ hξ with ⟨x, d, hd, hx, hdisc, hlim, harg, hbx⟩ | ⟨z₀, hz₀, r, hr, hF, hval⟩
    · have hGE := R5Same.isBoundedHarmonicExtension_wordExt κ ρL ρR VL VR W s ω
      have h1 := hflank _ hGE v hv hvrep ξ x d c.2.1 hd hdisc (hpos.mono fun y hy => hdomU (hin y hy)) hlim
      have hWc : Continuous fun t : ℝ≥0 => W t ω := by
        have he : {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} = univ := by simp [hLife]
        exact continuousOn_univ.1 (he ▸ hp.2.2.2.1)
      have hWr := Chart.continuous_rpath_of_continuous hWc
      have hwithin : Tendsto (fun y => fwdMap (fun t : ℝ => W t.toNNReal ω) s (c.2.1 y)) (𝓝[H] (ξ : ℂ))
          (𝓝[H] (x : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hlim, hpos.mono fun y hy => ?_⟩
        have hyU := hdomU (hin y hy)
        have hyK : c.2.1 y ∈ H \ fwdHull (fun r : ℝ => W r.toNNReal ω) s := by
          rw [← hKω]; exact ⟨hyU.1, fun h' => hyU.2 (Or.inl h')⟩
        exact QuantumZipper.FwdHolo.mapsTo_fwdMap hWr s.coe_nonneg hyK
      have h2 := (hGE.2.2 x hx).comp hwithin
      have h3 := (h1.add h2).sub (harg.const_mul (chiC κ))
      rw [zero_add, mul_zero, sub_zero, ← hbx] at h3
      refine h3.congr fun y => ?_
      simp only [Function.comp_apply]
      push_cast; ring
    · have h1 := (hwlim z₀ hz₀ r hr).comp hF
      have h2 := h1.add hval
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [hpos] with y hy
      have e := hvw (hdomU (hin y hy))
      simp only [Function.comp_apply] at e ⊢
      rw [e]; push_cast; ring)
  have hφU : tsupport φ ⊆ U := hφ.trans hdomU
  obtain ⟨z₀, hz₀, hdom⟩ := hcomp
  have h1 := hkerω z₀ hz₀ φ (by rw [← hdom]; exact hφ)
  have e1 : ∀ ω', Complex.exp (Complex.I * (h ω' φ : ℂ)) =
      Complex.exp (Complex.I * (centredField h u ω' φ : ℂ)) * Complex.exp (Complex.I * ((∫ z, u z * φ z : ℝ) : ℂ)) := by
    intro ω'
    rw [← Complex.exp_add, centredField_apply h hu.1]
    congr 1; push_cast; ring
  simp_rw [e1]
  rw [integral_mul_const, h1, ← hdom, hvrep φ hφU, mul_right_comm, ← Complex.exp_add]
  congr 2
  have e2 : ∫ z, (G (c.1 z) - chiC κ * c.2.2 z) * φ z = (∫ z, v z * φ z) + ∫ z, u z * φ z := by
    rw [← integral_add (integrable_mul_testOn (hcont hv) φ hφU)
      (integrable_mul_testOn ((hcont hu.1).mono hUH) φ hφU)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · have e := key z (hφ hz)
      simp only at e ⊢
      rw [← add_mul, e]; push_cast; ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [e2]; push_cast; ring

end IGBlueprint.Lib.ExtYu
