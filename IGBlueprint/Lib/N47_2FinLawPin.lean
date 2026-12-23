import IGBlueprint.Lib.N47_2FinLawMom
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N17_1FinCond
import InteractingSLE.WangWu.Prop420Ext
import InteractingSLE.Spec.Restart.RetAux79

/-!
# Node 47.2, step `LawStep`: the lift of the component kernel

`pinned`: the component kernels of the first paper hold with the lift of the prefix charts of the walks (`IsNormChart`). The lift which the
first paper gives differs from it by a multiple of the full turn; the mean of the field given the walks has the values of
the word in both charts, so the multiple is zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Complex Metric
open scoped NNReal ENNReal
open LQGMetric (TestOn DistOn)

namespace IGBlueprint.Lib.N47_2FinLaw

local notation "QH" => QuantumZipper.H

open InteractingSLE InteractingSLE.Wire InteractingSLE.Theorem14
open WalkLaw GW3Between LocalSets WalkMean WalkBdry GW3Joint
open InteractingSLE.WangWu (ratPt exists_ratPt_dist_lt)

/-- The rational bumps. -/
def bmp (i : ℚ × ℚ × ℚ) : TestOn upperHalfPlaneOpens :=
  open Classical in
  if hi : 0 < (i.2.2 : ℝ) ∧ closedBall (ratPt i.1 i.2.1) i.2.2 ⊆ (upperHalfPlaneOpens : Set ℂ) then
    GFF.bumpTest (ratPt i.1 i.2.1) hi.1 hi.2 else 0

/-- **A continuous function whose integral against the rational bumps is zero is zero.** -/
theorem eq_zero_of_bmp {F : ℂ → ℝ} {C : Set ℂ} (hC : IsOpen C) (hCH : C ⊆ QH) (hF : ContinuousOn F C)
    (h0 : ∀ i, tsupport (bmp i) ⊆ C → ∫ z, F z * bmp i z = 0) {z : ℂ} (hz : z ∈ C) : F z = 0 := by
  by_contra hne
  have hpos : 0 < F z ^ 2 / 2 := by positivity
  have h1 : ∀ᶠ w in 𝓝 z, w ∈ C ∧ F z ^ 2 / 2 < F z * F w := by
    have h2 : Tendsto (fun w => F z * F w) (𝓝 z) (𝓝 (F z * F z)) :=
      ((hF.continuousAt (hC.mem_nhds hz)).tendsto).const_mul _
    exact (hC.eventually_mem hz).and (h2.eventually (lt_mem_nhds (by nlinarith)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨a, b, hab⟩ := exists_ratPt_dist_lt z (show (0 : ℝ) < ε / 3 by positivity)
  obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by positivity)
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hB : closedBall (ratPt a b) r ⊆ ball z ε := fun w hw => by
    rw [mem_ball]
    have h3 := dist_triangle w (ratPt a b) z
    have h4 := mem_closedBall.1 hw
    have h5 : dist (ratPt a b) z < ε / 3 := hab
    linarith
  have hBC : closedBall (ratPt a b) r ⊆ C := fun w hw => (hball w (hB hw)).1
  have hBH : closedBall (ratPt a b) r ⊆ (upperHalfPlaneOpens : Set ℂ) := hBC.trans hCH
  have hbi : ⇑(bmp (a, b, r)) = GFF.bumpFun (ratPt a b) r := by
    rw [bmp, dite_eq_left ⟨hr0', hBH⟩, GFF.coe_bumpTest]
  have hsupp : tsupport (bmp (a, b, r)) ⊆ C := by rw [hbi]; exact (GFF.tsupport_bumpFun_subset hr0').trans hBC
  have h6 := h0 _ hsupp
  rw [hbi] at h6
  have hsup : ∀ w, w ∉ ball z ε → GFF.bumpFun (ratPt a b) r w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport fun h => hw (hB (GFF.tsupport_bumpFun_subset hr0' h))
  have hcf : Continuous (fun w => F w * GFF.bumpFun (ratPt a b) r w) := by
    have := GFF.continuous_mul_bumpFun hC hF (w := ratPt a b) hr0' hBC
    exact this
  have hci : Integrable (fun w => F w * GFF.bumpFun (ratPt a b) r w) :=
    hcf.integrable_of_hasCompactSupport (GFF.hasCompactSupport_bumpFun hr0').mul_left
  have hbint : Integrable (GFF.bumpFun (ratPt a b) r) :=
    (GFF.contDiff_bumpFun _ _).continuous.integrable_of_hasCompactSupport (GFF.hasCompactSupport_bumpFun hr0')
  have h7 : ∫ w, F z ^ 2 / 2 * GFF.bumpFun (ratPt a b) r w ≤ ∫ w, F z * (F w * GFF.bumpFun (ratPt a b) r w) := by
    refine integral_mono (hbint.const_mul _) (hci.const_mul _) fun w => ?_
    by_cases hw : w ∈ ball z ε
    · have := mul_le_mul_of_nonneg_right (hball w hw).2.le (GFF.bumpFun_nonneg (ratPt a b) r w)
      simpa [mul_assoc] using this
    · simp [hsup w hw]
  rw [integral_const_mul, integral_const_mul, h6, mul_zero, GFF.integral_bumpFun hr0'] at h7
  have := GFF.bumpMass_pos
  have : 0 < F z ^ 2 / 2 * ((r : ℝ) ^ 2 * GFF.bumpMass) := by positivity
  linarith

/-- **The lift of a component chart is found from the mean**: two component charts with the same maps, one with the boundary values of the
mean, one with the law of the transported field. -/
theorem lift_eq {κ : ℝ} (hκ : QuantumZipper.chiC κ ≠ 0) {b : ℝ → ℝ} {R L C oR oL : Set ℂ} (hCo : IsOpen C) (hCH : C ⊆ QH)
    (hCc : IsPreconnected C) {t : InteractingSLE.Chart} (ht : IsComponentChart R L C t) {ℓ : ℂ → ℝ}
    (hℓ : IsComponentChart R L C (t.1, t.2.1, ℓ)) {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {h hC : Ω → DistOn upperHalfPlaneOpens}
    (hct : ∀ ω, IsChartTransport (t.1, t.2.1, ℓ) 1 0 (QuantumZipper.chiC κ) (h ω) (hC ω))
    {bC bT : ℝ → ℝ} {jC jT : Finset ℝ} (hbC : IsPiecewiseConstantBoundaryData bC jC)
    (hd : IsComponentBoundaryData κ b oR oL t.2.1 bC jC) (hdT : IsComponentBoundaryData κ b oR oL t.2.1 bT jT)
    (hg : IsGFFWithBoundaryData ν hC bC jC) {m : ℂ → ℝ} (hm : ContinuousOn m C)
    (hmean : ∀ i, tsupport (bmp i) ⊆ C → ∫ ω, h ω (bmp i) ∂ν = ∫ z, m z * bmp i z) {Eℝ : Set ℝ} (hE : Eℝ.Finite)
    (hlim : ∀ x : ℝ, x ∉ Eℝ → Tendsto (fun w => m (t.2.1 w) + QuantumZipper.chiC κ * t.2.2 (t.2.1 w)) (𝓝[QH] (x : ℂ)) (𝓝 (bT x))) :
    ∀ z ∈ C, ℓ z = t.2.2 z := by
  have hconf := GW3Law.isConformal_of_isComponentChart hℓ hCo hCH
  have hdom : ((t.1, t.2.1, ℓ) : InteractingSLE.Chart).2.1 '' QH = C := image_inv_eq_of_isComponentChart hℓ
  have hdom' : ((InteractingSLE.Chart.dom (t.1, t.2.1, ℓ) : TopologicalSpace.Opens ℂ) : Set ℂ) = C := by rw [hconf.coe_dom, hdom]
  set u := bddExt bC jC with hu
  have hub : IsBoundedHarmonicExtension bC jC u := isBoundedHarmonicExtension_bddExt hbC
  have huc : ContinuousOn u QH := hub.1.continuousOn
  have hℓc : ContinuousOn (fun w => ℓ (t.2.1 w)) QH := hℓ.2.2.2.2.2.1.comp hconf.1.continuousOn hℓ.2.2.1
  -- the mean in the chart
  have key : ∀ z ∈ C, m z = u (t.1 z) - QuantumZipper.chiC κ * ℓ z := by
    intro z hz
    have hF : ContinuousOn (fun z => m z - (u (t.1 z) - QuantumZipper.chiC κ * ℓ z)) C :=
      hm.sub ((huc.comp ht.1.continuousOn ht.2.1).sub (continuousOn_const.mul hℓ.2.2.2.2.2.1))
    refine sub_eq_zero.1 (eq_zero_of_bmp hCo hCH hF (fun i hi => ?_) hz)
    obtain ⟨φ', hφ'⟩ := Chart.exists_pushTest_eq hconf (bmp i) (by rw [hdom']; exact hi)
    have h1 : ∀ ω, hC ω φ' = h ω (bmp i) + QuantumZipper.chiC κ * ∫ w, ℓ (t.2.1 w) * φ' w := fun ω => by
      have := (hct ω).apply_eq hconf φ'
      rw [hφ', one_mul, zero_mul, add_zero] at this
      exact this
    have h2 := (hg.2 u hub).centered φ'
    have h3 : Integrable (fun ω => hC ω φ' - ∫ z, u z * φ' z) ν := ((hg.2 u hub).gaussian.hasGaussianLaw_eval φ').integrable
    have h4 : ∫ ω, h ω (bmp i) ∂ν = (∫ z, u z * φ' z) - QuantumZipper.chiC κ * ∫ w, ℓ (t.2.1 w) * φ' w := by
      have e : ∀ ω, h ω (bmp i) = (hC ω φ' - ∫ z, u z * φ' z) +
          ((∫ z, u z * φ' z) - QuantumZipper.chiC κ * ∫ w, ℓ (t.2.1 w) * φ' w) := fun ω => by rw [h1]; ring
      simp_rw [e]
      rw [integral_add h3 (integrable_const _), h2, zero_add, integral_const, probReal_univ, one_smul]
    have h5 : ∫ z, (u (t.1 z) - QuantumZipper.chiC κ * ℓ z) * bmp i z =
        (∫ z, u z * φ' z) - QuantumZipper.chiC κ * ∫ w, ℓ (t.2.1 w) * φ' w := by
      rw [← hφ', Chart.integral_mul_pushTest hconf φ' (fun z => u (t.1 z) - QuantumZipper.chiC κ * ℓ z), ← integral_const_mul,
        ← integral_sub (Coupling.MartMeans2.integrable_mul_test_of_continuousOn huc φ' φ'.tsupport_subset)
          ((Coupling.MartMeans2.integrable_mul_test_of_continuousOn hℓc φ' φ'.tsupport_subset).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ QH
      · have : t.1 (t.2.1 w) = w := hconf.2.2 w hw
        simp only [this]; ring
      · have : φ' w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (φ'.tsupport_subset h)
        simp [this]
    have hi1 : Integrable fun z => m z * bmp i z := LocalSets.integrable_mul_test hCo hm (bmp i) hi
    have hi2 : Integrable fun z => (u (t.1 z) - QuantumZipper.chiC κ * ℓ z) * bmp i z :=
      LocalSets.integrable_mul_test hCo ((huc.comp ht.1.continuousOn ht.2.1).sub (continuousOn_const.mul hℓ.2.2.2.2.2.1)) (bmp i) hi
    simp_rw [sub_mul (m _)]
    rw [integral_sub hi1 hi2, h5, ← h4, hmean i hi, sub_self]
  -- the difference is constant
  have hne : ∀ z ∈ C, deriv t.1 z ≠ 0 := by
    intro z hz h0
    have hw : t.1 z ∈ QH := ht.2.1 hz
    have e1 : t.2.1 (t.1 z) = z := ht.2.2.2.1.1 hz
    have d1 : HasDerivAt t.1 (deriv t.1 z) (t.2.1 (t.1 z)) := by
      rw [e1]; exact (ht.1.differentiableAt (hCo.mem_nhds hz)).hasDerivAt
    have d2 : HasDerivAt t.2.1 (deriv t.2.1 (t.1 z)) (t.1 z) :=
      (hconf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)).hasDerivAt
    have d3 := d1.comp (t.1 z) d2
    have d4 : HasDerivAt (t.1 ∘ t.2.1) 1 (t.1 z) := (hasDerivAt_id (t.1 z)).congr_of_eventuallyEq (by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with w hw using ht.2.2.2.1.2 hw)
    have := d3.unique d4
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hexp : ∀ z ∈ C, ∃ n : ℤ, ℓ z - t.2.2 z = n * fullTurn := fun z hz =>
    N27_1Fin.argOf_diff (w := deriv t.1 z) ⟨hne z hz, hℓ.2.2.2.2.2.2 z hz⟩ ⟨hne z hz, ht.2.2.2.2.2.2 z hz⟩
  have hD : ∀ z ∈ C, ∀ z' ∈ C, ℓ z - t.2.2 z = ℓ z' - t.2.2 z' := fun z hz z' hz' =>
    N29_1.connected_turn_constant hCc (hℓ.2.2.2.2.2.1.sub ht.2.2.2.2.2.1) hexp hz hz'
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 < x ∧ x ∉ Eℝ ∪ ↑jC ∪ ↑jT := by
    have hfin : (Eℝ ∪ ↑jC ∪ ↑jT).Finite := (hE.union jC.finite_toSet).union jT.finite_toSet
    obtain ⟨x, hx, hx'⟩ := ((Ioi_infinite (0 : ℝ)).sdiff hfin).nonempty
    exact ⟨x, hx, hx'⟩
  simp only [mem_union, not_or] at hx
  have hnb : (𝓝[QH] (x : ℂ)).NeBot := N6_6.neBot_real x
  obtain ⟨p, hp, -⟩ := ht.2.2.2.2.1 x
  have hbb : bT x = bC x := by
    rw [(hdT x hx.2 p hp).1 hx0, (hd x hx.1.2 p hp).1 hx0]
  intro z hz
  have h1 : Tendsto (fun w => m (t.2.1 w) + QuantumZipper.chiC κ * t.2.2 (t.2.1 w)) (𝓝[QH] (x : ℂ))
      (𝓝 (bC x - QuantumZipper.chiC κ * (ℓ z - t.2.2 z))) := by
    refine ((hub.2.2 x hx.1.2).sub_const (QuantumZipper.chiC κ * (ℓ z - t.2.2 z))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hwC : t.2.1 w ∈ C := ht.2.2.1 hw
    have e1 : t.1 (t.2.1 w) = w := ht.2.2.2.1.2 hw
    rw [key _ hwC, e1, hD z hz _ hwC]; ring
  have h2 := tendsto_nhds_unique h1 (hlim x hx.1.1)
  rw [hbb] at h2
  have h3 : QuantumZipper.chiC κ * (ℓ z - t.2.2 z) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hκ)

variable {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens}
  {W' : ℝ≥0 → Ω → ℝ} {ζ' : Ω → ℝ≥0∞} {E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}

/-- **The component kernels with the lift of the walks.** -/
theorem pinned (S : Setting κ b jumps P h W' ζ' E) :
    ∀ᵐ ω₀ ∂P, ∃ (T : Set ℂ → InteractingSLE.Chart × (ℝ → ℝ) × Finset ℝ) (hC : Set ℂ → Ω → DistOn upperHalfPlaneOpens)
        (WC : Set ℂ → ℝ≥0 → Ω → ℝ) (ζC : Set ℂ → Ω → ℝ≥0∞),
      (∀ C ∈ betweenComponents (rgt κ b jumps E ω₀) (lft κ b jumps E ω₀),
        IsNormChart κ b jumps (walkRuns κ b jumps E ω₀) C (T C) ∧
        (∀ ω, IsChartTransport (T C).1 1 0 (QuantumZipper.chiC κ) (h ω) (hC C ω)) ∧
        (∃ (bC : ℝ → ℝ) (jC : Finset ℝ), IsPiecewiseConstantBoundaryData bC jC ∧
          IsComponentBoundaryData κ b (ordOf (walkRuns κ b jumps E ω₀).1) (ordOf (walkRuns κ b jumps E ω₀).2) (T C).1.2.1 bC jC ∧
          IsGFFWithBoundaryData (knl κ b jumps P E ω₀) (hC C) bC jC) ∧
        IsCenteredCounterflowDriver κ (knl κ b jumps P E ω₀) (hC C) (WC C) (ζC C) ∧
        ∀ᵐ ω ∂(knl κ b jumps P E ω₀), ζC C ω = ⊤ ∧ IsComponentTraversal (T C).1.2.1 (fun t => W' t ω) (fun t => WC C t ω)) ∧
      iIndepFun (fun (C : betweenComponents (rgt κ b jumps E ω₀) (lft κ b jumps E ω₀)) ω => (hC C ω, fun t => WC C t ω))
        (knl κ b jumps P E ω₀) := by
  classical
  set u₀ := bddExt b jumps with hu
  have hu₀ : IsBoundedHarmonicExtension b jumps u₀ := isBoundedHarmonicExtension_bddExt S.pc
  obtain ⟨A', g, hA'm, hA'ae, hAo, hg, hmom⟩ := ae_moment S hu₀
  have hcomp := IsCenteredCounterflowDriver.componentKernels S.pos S.lt b jumps S.pc S.gff S.flow S.life E S.hist S.reg
  have hN := walk_facts.2.2 κ S.pos S.lt b jumps S.pc P h S.gff W' ζ' S.flow S.life E S.hist S.reg S.drv
  have hT := norm_tendsto S.pos S.lt S.pc S.gff S.flow S.life S.hist S.reg S.drv hu₀ hA'm hA'ae hg
  filter_upwards [hcomp, hN, hT, hA'ae, hAo, hg.2.1, ae_all_iff.2 fun i => hmom (bmp i)]
    with ω₀ hcomp hN hT hA'ω hAo hharm hmom
  set r := walkRuns κ b jumps E ω₀ with hr
  let T : Set ℂ → InteractingSLE.Chart × (ℝ → ℝ) × Finset ℝ := fun C => normSel κ b jumps r C
  have hTn : ∀ C ∈ betweenComponents (rgt κ b jumps E ω₀) (lft κ b jumps E ω₀), IsNormChart κ b jumps r C (T C) :=
    fun C hC => isNormChart_normSel (hN C hC)
  obtain ⟨ℓ, hC, WC, ζC, hdata, hind⟩ := hcomp.2 (fun C => (T C).1) fun C hC => (hTn C hC).1
  refine ⟨T, hC, WC, ζC, fun C hCm => ?_, hind⟩
  obtain ⟨h1, h2, ⟨bC, jC, hbC, hbd, hgC⟩, h4, h5⟩ := hdata C hCm
  have hAw : A' ω₀ = QH ∩ (rgt κ b jumps E ω₀ ∪ lft κ b jumps E ω₀) := by
    rw [hA'ω, walkUnionSet, walkSet, walkSet, ← union_inter_distrib_right, inter_comm]
    rfl
  have hUo : IsOpen (QH \ (rgt κ b jumps E ω₀ ∪ lft κ b jumps E ω₀)) := by
    have := hAo
    rwa [hAw, sdiff_self_inter] at this
  have hCsub : C ⊆ QH \ (rgt κ b jumps E ω₀ ∪ lft κ b jumps E ω₀) := (subset_betweenUnion hCm).trans betweenUnion_subset
  obtain ⟨z₀, -, hz₀⟩ := GW3Joint.exists_eq_connectedComponentIn_of_mem_betweenComponents hCm
  have hCo : IsOpen C := by rw [hz₀]; exact hUo.connectedComponentIn
  have hCc : IsPreconnected C := by rw [hz₀]; exact isPreconnected_connectedComponentIn
  have hCH : C ⊆ QH := fun z hz => (hCsub hz).1
  have hCA : C ⊆ QH \ A' ω₀ := fun z hz => ⟨hCH hz, fun h => (hCsub hz).2 (hAw ▸ h).2⟩
  obtain ⟨v, hv, hvg⟩ := hharm
  obtain ⟨Eℝ, hEf, hlim⟩ := hT C hCm (T C) (hTn C hCm) v hv hvg
  have hvc : ContinuousOn v C := fun z hz => (hv z (hCA hz)).1.continuousAt.continuousWithinAt
  have hu₀c : ContinuousOn u₀ C := hu₀.1.continuousOn.mono hCH
  have hχ : QuantumZipper.chiC κ ≠ 0 := (Sec4.chiC_pos S.pos S.lt).ne'
  have heq := lift_eq hχ hCo hCH hCc (hTn C hCm).1 h1 h2 hbC hbd (hTn C hCm).2.2.1 hgC (m := fun z => v z + u₀ z)
    (hvc.add hu₀c) (fun i hi => by
      refine (hmom i (hi.trans (subset_betweenUnion hCm))).trans ?_
      rw [hvg _ (hi.trans hCA)]
      simp_rw [add_mul]
      exact (integral_add (LocalSets.integrable_mul_test hCo hvc _ hi) (LocalSets.integrable_mul_test hCo hu₀c _ hi)).symm) hEf hlim
  refine ⟨hTn C hCm, fun ω φ φ' hs hφ => ?_, ⟨bC, jC, hbC, hbd, hgC⟩, h4, h5⟩
  rw [h2 ω φ φ' hs hφ]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ QH
  · change ℓ C ((T C).1.2.1 w) * φ' w = (T C).1.2.2 ((T C).1.2.1 w) * φ' w
    rw [heq _ ((hTn C hCm).1.2.2.1 hw)]
  · have : φ' w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (φ'.tsupport_subset h)
    simp [this]

end IGBlueprint.Lib.N47_2FinLaw
