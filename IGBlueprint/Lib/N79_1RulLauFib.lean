import IGBlueprint.Lib.N79_1RulLauFld
import IGBlueprint.Lib.N79_1RulRsdArg
import IGBlueprint.Lib.N79_1RulEgzRng
import IGBlueprint.Lib.N43_5FinWnd

/-!
# `HeightsStep`: one line of the edge and one law of the field

`heights_of_fibre`: if a law `κ` of the field is in the window off `L` the free field with mean `n`, and almost every field has the heights at `L`
(`FieldAt`), then `n` has them (`Heights`). As `N79_1RulRsdFib.sides_of_fibre`, also at the inner edge: there the mean of the cut is bounded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1Pos (corr harmonic_corr)
open IGBlueprint.Lib.N79_1PosSta (map_facts maps_window harmonic_mean mean_spec read_mean)
open IGBlueprint.Lib.N46_3Fin.RdX (Tr tr_of_bank tr_odd)
open IGBlueprint.Lib.N26_2 (chartBound isOpen_halfDisk halfDisk_mono)
open IGBlueprint.Lib.N79_1Rul.Rsd (arg_half lift_harm)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {L : Curve}

/-- The mean of the cut, read in the strip, is bounded in each box. -/
theorem mean_bound (p : PairParameters) (hI : I.marked) (y : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ I.openStrip, |w.im - y| < 1 → |I.physicalMean p (look I w) + corr p I w| ≤ C := by
  obtain ⟨-, -, ⟨C, hC⟩, -⟩ := mean_spec p hI
  refine ⟨|C| + |AnnularCut.γ p| * (|y| + 1) + 1, by positivity, fun w hw hy => ?_⟩
  have h1 := read_mean p hI hw
  have h2 : I.physicalMean p (look I w) + corr p I w = I.regularMean p w - AnnularCut.γ p * w.im := by
    rw [← h1]; show I.physicalMean p (look I w) + (-AnnularCut.γ p * _ - _) = I.physicalMean p (look I w) - _ - _; ring
  rw [h2]
  have h3 : |w.im| ≤ |y| + 1 := by
    have := abs_sub_abs_le_abs_sub w.im y; linarith
  have h4 : |AnnularCut.γ p * w.im| ≤ |AnnularCut.γ p| * (|y| + 1) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have h5 := abs_sub (I.regularMean p w) (AnnularCut.γ p * w.im)
  linarith [hC w hw, le_abs_self C]

/-- **The mean of a law under which the field has the heights at the line of the edge.** -/
theorem heights_of_fibre (hI : I.marked) {n : ℂ → ℝ} (hn : Harmonic (points (off I L)) n)
    (hlog : N26_2.logBound (Egz.rest p I n) (points (Egz.ringOf I (off I L))) (points (Egz.ringOf I (off I L)))ᶜ)
    {κ : Measure (Fld I.window)} (hκ : IsProbabilityMeasure κ) (hlaw : κ.map (restrictField (off I L)) = gffLaw (off I L) n)
    (hw : ∀ᵐ h ∂κ, FieldAt p I s L h) : Heights p I s L n := by
  obtain ⟨h₀, S, hS, hS0, -⟩ := hw.exists
  refine ⟨S, hS, hS0, fun e r f T α hf hT => ?_⟩
  obtain ⟨ρ, hρ, him, hFi, hch⟩ := edge_rim hI hf
  set F : ℂ → ℂ := fun w => look I (f w) with hF
  have hVa : LQGMetric.ZBAdmissible (off I L) := InteractingSLE.GFF.zbAdmissible_mono (off_le I L) (N79_1PosSta.greenian_window hI).2
  obtain ⟨hr, hc, hi, hd, hmap, -, -⟩ := id hf
  -- the turn of the chart
  have hL : Lift (halfDisk r) f α := by
    obtain ⟨α', h1, h2⟩ := N27_6Fin.diag_lift (isOpen_halfDisk r) hd (hi.mono subset_closure) (N27_3Fin.pairLift_mono hT.1 subset_closure)
    have h3 : EqOn α α' (halfDisk r) := fun z hz => tendsto_nhds_unique (hT.2.1 z hz) (h2 z hz)
    exact ⟨h1.1.congr h3, fun z hz => by rw [h3 hz]; exact h1.2 z hz⟩
  have hαb := arg_half hd (hi.mono subset_closure) hL
  have hαh := lift_harm hd hL
  have hfs : ∀ z ∈ halfDisk ρ, f z ∈ I.openStrip := fun z hz => (hmap (halfDisk_mono hρ.2.le hz)).1
  have hfA : ∀ z ∈ halfDisk ρ, AnalyticAt ℂ f z := fun z hz =>
    hd.analyticAt ((isOpen_halfDisk r).mem_nhds (halfDisk_mono hρ.2.le hz))
  have hcoh : Harmonic (halfDisk ρ) fun w => corr p I (f w) := fun z hz => N4_1.harmonicAt_comp (harmonic_corr p hI _ (hfs z hz)) (hfA z hz)
  set τ : ℂ → ℝ := fun w => chi p.q * α w - corr p I (f w) with hτ
  have hτh : Harmonic (halfDisk ρ) τ := fun z hz =>
    ((hαh z (halfDisk_mono hρ.2.le hz)).const_smul (c := chi p.q)).sub (hcoh z hz)
  have hτc : ContinuousOn τ (halfDisk ρ) := fun z hz => (hτh z hz).1.continuousAt.continuousWithinAt
  have ht : ∀ᵐ h ∂κ, ∀ q : ℚ, (q : ℝ) ∈ Ioc 0 ρ → Tr q (fun z => n (F z) - 1 * τ z) (coordField (hCap q) F τ 1 h) :=
    ae_all_iff.2 fun q => by
      by_cases hq : (q : ℝ) ∈ Ioc 0 ρ
      · filter_upwards [tr_of_bank (off_le I L) hVa hn hlaw (hch q hq) (hτc.mono (halfDisk_mono hq.2)) 1] with h h1 _ using h1
      · exact Eventually.of_forall fun h h1 => absurd h1 hq
  obtain ⟨h, ⟨S', k1, k2, k3⟩, h2⟩ := (hw.and ht).exists
  have hT' : Turns L e 0 1 r f S' T α := ⟨hT.1, hT.2.1, fun x hx y hy a ha b hb e1 e2 hab => by
    rw [turn_unique k1 hS k2 hS0 ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab]; exact hT.2.2 x hx y hy a ha b hb e1 e2 hab⟩
  obtain ⟨r', hr', h3⟩ := k3 e r f T α hf hT'
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (show 0 < min r' ρ from lt_min hr'.1 hρ.1)
  have hqr : (q : ℝ) ∈ Ioo 0 r' := ⟨hq0, hq1.trans_le (min_le_left _ _)⟩
  have hqρ : (q : ℝ) ∈ Ioc 0 ρ := ⟨hq0, hq1.le.trans (min_le_right _ _)⟩
  have hsub := halfDisk_mono hqρ.2
  have hFh : Harmonic (halfDisk ρ) fun z => n (F z) := fun z hz =>
    N4_1.harmonicAt_comp (hn _ ((hch ρ ⟨hρ.1, le_rfl⟩).2.2.2.1 hz)) ((hch ρ ⟨hρ.1, le_rfl⟩).2.1.analyticAt ((isOpen_halfDisk ρ).mem_nhds hz))
  have hmh : Harmonic (halfDisk q) fun z => n (F z) - 1 * τ z := fun z hz => by
    simp only [one_mul]
    exact (hFh z (hsub hz)).sub (hτh z (hsub hz))
  -- growth of the mean
  have hbd : chartBound (fun z => n (F z) - I.physicalMean p (F z)) ρ := by
    set g : ℂ → ℂ := fun w => Complex.exp (f w - (I.modulus : ℂ)) with hg
    have hgd : DifferentiableOn ℂ g (halfDisk ρ) := ((hd.mono (halfDisk_mono hρ.2.le)).sub_const _).cexp
    have hgl : ∀ w, localCoord I.map (g w) = F w := fun w => rfl
    have hgi : InjOn g (halfDisk ρ) := fun x hx y hy hxy => hFi hx hy (by show F x = F y; rw [← hgl x, ← hgl y, hxy])
    have h4 := N26_2.chartBound_of_logBound' hlog hgd hgi fun z hz => by
      have h5 : g z ∈ points (Egz.ringOf I (off I L)) := by
        rw [Egz.points_ringOf hI]
        exact ⟨N79_2.exp_mem_ringSet (hfs z hz), (hch ρ ⟨hρ.1, le_rfl⟩).2.2.2.1 hz⟩
      exact ⟨h5, fun h6 => h6 h5⟩
    exact h4
  obtain ⟨C, hC0, hC⟩ := mean_bound p hI (f ((0 : ℝ) : ℂ)).im
  have hbd' : chartBound (fun z => I.physicalMean p (F z) + corr p I (f z) - Rai.level p s e) ρ := fun u hu =>
    ⟨C + |Rai.level p s e|, by positivity, fun z hz => by
      have hz' := halfDisk_mono hu.2.le hz
      have h4 := hC _ (hfs z hz') (him z (subset_closure hz'))
      have h5 := abs_sub (I.physicalMean p (F z) + corr p I (f z)) (Rai.level p s e)
      have h6 : 0 ≤ (C + |Rai.level p s e|) * max 0 (-Real.log z.im) := by positivity
      have h7 : |I.physicalMean p (F z) + corr p I (f z)| ≤ C := h4
      linarith⟩
  have hD : chartBound (fun z => n (F z) - 1 * τ z - Rai.level p s e) q := by
    have h4 := N43_5Fin.chartBound_add (N43_5Fin.chartBound_add hbd hbd') (N43_5Fin.chartBound_smul (N43_5Fin.chartBound_mono hαb hρ.2.le) (-chi p.q))
    refine N43_5Fin.chartBound_mono ((congrArg (fun g => chartBound g ρ) (funext fun z => ?_)).mp h4) hqρ.2
    simp only [hτ]; ring
  have hodd := tr_odd hq0 (h2 q hqρ) (h3 q hqr) hmh (fun _ _ => InnerProductSpace.harmonicAt_const _)
    (N26_2.locallyIntegrableOn_oddExt (fun z hz => (hmh z hz).sub (InnerProductSpace.harmonicAt_const _)) hD)
  have h5 := N27_3.odd_zero_limit hodd (t := 0) ⟨by linarith, hq0⟩
  have h6 := h5.add_const (Rai.level p s e)
  rw [zero_add, Complex.ofReal_zero] at h6
  refine h6.congr fun w => ?_
  simp only [hτ, turned, corr]
  ring

end IGBlueprint.Lib.N79_1Rul.Lau
