import IGBlueprint.Lib.N29_1BankBias
import IGBlueprint.Lib.N29_1CutExteriorStep

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2 N21_3

/-- The selected bank reading differs from the regular exterior field paired
against its centered disk test by a deterministic bias tending to zero. -/
theorem cutBank_centered_bias {p : Seed} (hp : p.good) {e : PlaneRay} (he : e.generated)
    (s : ℝ) (H : PlaneField) :
    let a := cutOpeningCode p e s
    let K := cutExteriorField p e s H
    let ψ := fun n => puncturedBankTest (e.w s) (e.v s) p.ρ a n
    let m := (e.lifted p.ρ s).harmonic p.q p.C
    Tendsto (fun n => cutBankRead p e s H n-(K (ψ n)-∫ z, m z*ψ n z)) atTop (𝓝 0) := by
  intro a K ψ m
  let o := cutOpening p e s
  let φ := fun n => bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
  let M := (e.initial p.ρ s).harmonic p.q p.C
  let D := (fracTurn (e.U s)-e.U s)*(p.r/fullTurn)
  let b := o.word.heights p.q o.x
  obtain ⟨hv,hu,hI,hm⟩ := cutOpening_ready hp he s
  have hmass := BankTest.eventually_mass_bankTest hv
  rw [hI] at hmass
  have hc := cutBank_bias_integral hp he s
  refine hc.congr' ?_
  filter_upwards [hmass] with n hn
  obtain ⟨hpair,hint,hMass⟩ := bankPush_pairing (e.w s) (e.v s) p.ρ p.q p.b a n
  have hψmass : mass (ψ n) = 1 := hMass.trans hn
  have hraw (w : ℂ) : m w = M w-D := harmonic_raw_normalized hp e s w
  have hmraw : ContinuousOn m (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact (harmonicOnNhd_harmonic _ _ _).continuousOn.mono diff_subset
  have hmnorm : ContinuousOn M (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact (harmonicOnNhd_harmonic _ _ _).continuousOn.mono diff_subset
  have hMnorm := N4_6FieldCompose.integrable_mul_test hmnorm (ψ n)
  have hconst := N4_6FieldCompose.integrable_mul_test (continuousOn_const (c := D)) (ψ n)
  have he : (∫ w, m w*ψ n w) = (∫ w, M w*ψ n w)-D := by
    have hEq : (fun w => m w*ψ n w) = fun w => M w*ψ n w-D*ψ n w := funext fun w => by rw [hraw]; ring
    rw [hEq,integral_sub hMnorm hconst,integral_const_mul,show (∫ w, ψ n w) = 1 from hψmass,mul_one]
  have hchart := PlaneTurn.opening_chart (e.w s) (e.v s) p.ρ (target a) (radius a) (anchor a) (opening_parameters a).1 (opening_parameters a).2.1
  have hMean : ContinuousOn (M ∘ o.f) (points (hCap (2*radius a))) := hmnorm.comp hchart.1.continuousOn hchart.2.2
  have hCorr : ContinuousOn (o.correction p.q p.b) (points (hCap (2*radius a))) :=
    (PlaneTurn.continuousOn_correction (e.w s) (e.v s) p.ρ (target a) (radius a) (anchor a)
      (opening_parameters a).1 (opening_parameters a).2.1 p.q p.b).mono (fun z hz =>
        mem_ball_zero_iff.2 (by linarith [(PlaneTurn.mem_of_points_hCap hz).2,(opening_parameters a).1]))
  have hiM : Integrable (fun z => M (o.f z)*φ n z) := N4_6FieldCompose.integrable_mul_test hMean (φ n)
  have hiC := N4_6FieldCompose.integrable_mul_test hCorr (φ n)
  have hib := N4_6FieldCompose.integrable_mul_test (continuousOn_const (c := b)) (φ n)
  have hEq : (fun z => (M (o.f z)+o.correction p.q p.b z-b)*φ n z) =
      fun z => (M (o.f z)*φ n z+o.correction p.q p.b z*φ n z)-b*φ n z := funext fun z => by ring
  change (∫ z, (M (o.f z)+o.correction p.q p.b z-b)*φ n z) =
    cutBankRead p e s H n-(K (ψ n)-∫ z, m z*ψ n z)
  have hI₁ : (∫ z, (M (o.f z)*φ n z+o.correction p.q p.b z*φ n z)-b*φ n z) =
      (∫ z, M (o.f z)*φ n z+o.correction p.q p.b z*φ n z)-(∫ z, b*φ n z) :=
    integral_sub (hiM.add hiC) hib
  have hI₂ : (∫ z, M (o.f z)*φ n z+o.correction p.q p.b z*φ n z) =
      (∫ z, M (o.f z)*φ n z)+(∫ z, o.correction p.q p.b z*φ n z) := integral_add hiM hiC
  have hNorm : (∫ z, M z*ψ n z) = ∫ z, M (o.f z)*φ n z := hint M
  rw [hEq,hI₁,hI₂,integral_const_mul,
    show (∫ z, φ n z) = 1 from hn,mul_one,← hNorm,he]
  have hHeight : b = if anchor a < 0 then -lam p.q else lam p.q := heights_at_unforced hu p.q
  unfold cutBankRead capBankRead capBankMass
  change _ = (pullAdd (hCap (2*radius a)) o.f (o.correction p.q p.b) K (φ n)-
    (if anchor a < 0 then -lam p.q else lam p.q)+D*mass (φ n))-(K (ψ n)-((∫ w, M w*ψ n w)-D))
  -- The test mass is one and the bank height is the exact unforced chordal height.
  have hPair : pullAdd (hCap (2*radius a)) o.f (o.correction p.q p.b) K (φ n) =
      K (ψ n)+∫ z, o.correction p.q p.b z*φ n z := hpair K
  rw [← hHeight,hPair,show mass (φ n) = 1 from hn,mul_one]
  ring

end IGBlueprint.Lib.N29_1
