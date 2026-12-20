import IGBlueprint.Lib.N29_1CenteredTransport
import IGBlueprint.Lib.N29_1HistoryConditional

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2 N21_3

/-- When the two transported tests have equal mass, centering their difference
by the normalized restart mean is exactly centering their individual readings
by the original real lifted mean. -/
theorem centered_difference_eq {p : Seed} (hp : p.good) (e : PlaneRay) (s : ℝ)
    (K : Fld punctured) (ψ χ : Test punctured) (hmass : mass ψ = mass χ) :
    let m := (e.lifted p.ρ s).harmonic p.q p.C
    K (ψ-χ) - (∫ z, (e.initial p.ρ s).harmonic p.q p.C z*(ψ-χ : Test punctured) z) =
      (K ψ-(∫ z, m z*ψ z))-(K χ-(∫ z, m z*χ z)) := by
  intro m
  let M := (e.initial p.ρ s).harmonic p.q p.C
  let d := (fracTurn (e.U s)-e.U s)*(p.r/fullTurn)
  have hmc : ContinuousOn m (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact (harmonicOnNhd_harmonic _ _ _).continuousOn.mono diff_subset
  have hMc : ContinuousOn M (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact (harmonicOnNhd_harmonic _ _ _).continuousOn.mono diff_subset
  have he (z : ℂ) : M z = m z+d := by
    have hraw : m z = M z-d := harmonic_raw_normalized hp e s z
    rw [hraw]
    ring
  have hInt (φ : Test punctured) : (∫ z, M z*φ z) = (∫ z, m z*φ z)+d*mass φ := by
    have hEq : (fun z => M z*φ z) = fun z => m z*φ z+d*φ z := funext fun z => by rw [he]; ring
    rw [hEq,integral_add (N4_6FieldCompose.integrable_mul_test hmc φ)
      (N4_6FieldCompose.integrable_mul_test continuousOn_const φ),integral_const_mul,mass]
  change K (ψ-χ)-(∫ z, M z*(ψ z-χ z)) = _
  have hEq : (fun z => M z*(ψ z-χ z)) = fun z => M z*ψ z-M z*χ z := funext fun z => by ring
  rw [hEq,integral_sub (N4_6FieldCompose.integrable_mul_test hMc ψ) (N4_6FieldCompose.integrable_mul_test hMc χ),
    hInt ψ,hInt χ,hmass,map_sub]
  ring

/-- Short intervals of the driver admit a comparison by a history-determined
mass-zero test in the later restart. The deterministic difference between this
comparison and the actual real bank increment tends to zero. -/
theorem short_bank_comparison {p : Seed} (hp : p.good) :
    ∃ ε > 0, ∃ τ > 0, ∀ (e : PlaneRay) (s t : ℝ) (H : PlaneField), e.generated → e.normalized →
      e.coherentTo t → 0 ≤ s → s < t → t-s ≤ τ →
      (∀ u ∈ Icc s t, |e.U u-e.U s| ≤ ε/4) →
      let T := (t-s).toNNReal
      Tendsto (fun n => cutBankRead p e t H n-cutBankRead p e s H n-
        (cutExteriorField p e t H (historyBankDifference p s t T n (e.past t))-
          comparisonMean p s t T n (e.record p.ρ t))) atTop (𝓝 0) := by
  obtain ⟨ε,hε,τ,hτ,hshort⟩ := short_bank_transport hp
  refine ⟨ε,hε,τ,hτ,fun e s t H he hN hc hs hst ht hosc => ?_⟩
  intro T
  let W := (e.inward s).W
  let G := radialInv W T
  let a := cutOpeningCode p e s
  let b := cutOpeningCode p e t
  let o := cutOpening p e s
  let ψ := fun n => puncturedBankTest (e.w s) (e.v s) p.ρ a n
  let ψt := fun n => puncturedBankTest (e.w t) (e.v t) p.ρ b n
  let χ := fun n => transferredTest punctured G (ψ n)
  let K := cutExteriorField p e s H
  let Kt := cutExteriorField p e t H
  let m := (e.lifted p.ρ s).harmonic p.q p.C
  let mt := (e.lifted p.ρ t).harmonic p.q p.C
  have hT : s+(T : ℝ) = t := by
    change s+↑((t-s).toNNReal) = t
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst.le)]
    ring
  obtain ⟨hv,hu,hI,hm⟩ := cutOpening_ready hp he s
  obtain ⟨hv',hu',hI',hm'⟩ := cutOpening_ready hp he t
  obtain ⟨hsup,hMean⟩ := hshort e s t he hc hst ht hosc
  have hMass := BankTest.eventually_mass_bankTest hv
  have hMass' := BankTest.eventually_mass_bankTest hv'
  rw [hI] at hMass
  rw [hI'] at hMass'
  have hsBias := cutBank_centered_bias hp he s H
  have htBias := cutBank_centered_bias hp he t H
  have hErr := (htBias.sub hsBias).sub hMean
  simp only [sub_self] at hErr
  refine hErr.congr' ?_
  filter_upwards [hsup,hMass,hMass'] with n hsu hms hmt
  rw [hI] at hsu
  have hS : tsupport (ψ n : ℂ → ℝ) ⊆ G '' points punctured :=
    (diskBankTest_support (e.w s) (e.v s) p.ρ a n).trans hsu
  have hW := inward_continuous he s T
  obtain ⟨hd,hi,hG⟩ := radialInv_punctured hW
  have hB : Bornology.IsBounded (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact Metric.isBounded_ball.subset diff_subset
  have htrans := transferredTest_spec hB hd hi hG (ψ n) hS
  have hχmass : mass (χ n) = 1 := htrans.2.1.trans
    ((bankPush_pairing (e.w s) (e.v s) p.ρ p.q p.b a n).2.2.trans hms)
  have hψtmass : mass (ψt n) = 1 := (bankPush_pairing (e.w t) (e.v t) p.ρ p.q p.b b n).2.2.trans hmt
  have hGread := historyInverse_past he hN hs hst.le T hT
  have hGread' : EqOn (historyInverse s T (e.past t)) G (points punctured) :=
    hGread.mono (by rw [PlaneTurn.points_punctured]; exact diff_subset)
  have hReady : historyBankReady p s t T a b n (e.past t) := by
    unfold historyBankReady
    rw [historyW_past he hN hs hst.le,historyV_past he hN hs hst.le,hGread'.image_eq]
    exact ⟨hms,hmt,hsu⟩
  have htest : historyBankDifference p s t T n (e.past t) = ψt n-χ n := by
    unfold historyBankDifference
    rw [historyBankCode_past he hN p hs hst.le,historyBankCode_past he hN p (hs.trans hst.le) le_rfl]
    unfold historyBankDifferenceFixed
    rw [if_pos hReady,historyW_past he hN hs hst.le,historyV_past he hN hs hst.le,
      historyW_past he hN (hs.trans hst.le) le_rfl,historyV_past he hN (hs.trans hst.le) le_rfl,
      transferredTest_eqOn hGread']
  have hrecord : recordHarmonic p (e.record p.ρ t) = (e.initial p.ρ t).harmonic p.q p.C := rfl
  have hcomp : Kt (historyBankDifference p s t T n (e.past t))-comparisonMean p s t T n (e.record p.ρ t) =
      (Kt (ψt n)-(∫ z, mt z*ψt n z))-(Kt (χ n)-(∫ z, mt z*χ n z)) := by
    unfold comparisonMean
    change Kt (historyBankDifference p s t T n (e.past t))-
      (∫ z, recordHarmonic p (e.record p.ρ t) z*historyBankDifference p s t T n (e.past t) z) = _
    rw [htest,hrecord]
    exact centered_difference_eq hp e t Kt (ψt n) (χ n) (hψtmass.trans hχmass.symm)
  have hrel := centered_test_transport (p := p) he s T H (ψ n) hS
  change _ = _ at hrel
  rw [hT] at hrel
  have hInt := transported_old_mean_integral (p := p) he s T (ψ n) hS
  change _ = _ at hInt
  rw [hT] at hInt
  have hInt' := (bankPush_pairing (e.w s) (e.v s) p.ρ p.q p.b a n).2.1
    (fun z => meanDisc e p t (radialMap W T z)-meanDisc e p s z)
  have hMeanEq : (∫ z, (meanDisc e p t z-meanDisc e p s (G z))*χ n z) =
      ∫ z, (meanDisc e p t (radialMap W T (o.f z))-meanDisc e p s (o.f z))*
        bankTest (hCap (2*o.R)) (bumpIn o.interval) n z := by
    rw [hI]
    exact hInt.trans hInt'
  change Kt (χ n)-(∫ z, mt z*χ n z) = K (ψ n)-(∫ z, m z*ψ n z)-_ at hrel
  rw [hMeanEq] at hrel
  rw [hcomp,hrel]
  ring

end IGBlueprint.Lib.N29_1
