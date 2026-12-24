import IGBlueprint.Lib.PrintedP4UnionLaw
import IGBlueprint.Lib.N27_1_FamilyLog
import IGBlueprint.Lib.N27_3K9Rec
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N28_4FinHist
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N31_2FinG
import IGBlueprint.Lib.N31_7FinHeRay
import IGBlueprint.Lib.N43_2FinAsm

/-!
# Exit stops of an interior line in the upper half plane

The line leaves every compact set. Its end times are increasing live times, and each is read from the
line stopped at any time.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The end time of level `n` of the interior line. -/
def exitStop (z : ℂ) (γ : Ω → Ray) (n : ℕ) (ω : Ω) : ℝ := Ray.endTime (around hWin z) (γ ω) n

/-- The law of the ray and the moved field. -/
private theorem stop_law {k θ : ℝ} {b : Steps} {h : Ω → HField} {z : ℂ} {γ : Ω → Ray}
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    HasLawOn P (fun x => (γ x, moveField (around hWin z) z (θ * (Seed.flow k 0 0).σ) (h x)))
      (maximal (.flow k 0 0) (around hWin z) fun w => b.mean (w + z) + θ * (Seed.flow k 0 0).σ) :=
  Eq.mp (ite_eq_right (c := hWin = ⊤) N43_1Fin.half_greenian.2.1) hγ.2.2

/-- **The line leaves every compact set.** -/
theorem ae_ray_escapes (k θ : ℝ) (b : Steps) (h : Ω → HField) (z : ℂ) (γ : Ω → Ray) (hk : flowing k)
    (hb : b.valid) (_hlaw : HasLawOn P h b.law) (hz : z ∈ H) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, Ray.escapes hWin z (γ ω) := by
  obtain ⟨g1, g2, g3, -⟩ := N43_1Fin.half_greenian
  have h2 := N31_2Fin.n31_2.1 hWin b.mean k ⟨g1, g2, g3, (N25_6Fin.mean_spec hb).1⟩ hk z hz θ
  change ∀ᵐ x ∂maximal (.flow k 0 0) (around hWin z) (fun w => b.mean (w + z) + θ * (Seed.flow k 0 0).σ),
    _ at h2
  have h1 := stop_law hγ
  rw [← h1.2] at h2
  filter_upwards [ae_of_ae_map h1.1 h2] with x h3 using h3

/-- The exit times are the same for walking rays and their logarithm is continuous. -/
private theorem ae_regular {k θ : ℝ} {b : Steps} {h : Ω → HField} {z : ℂ} {γ : Ω → Ray}
    (hk : flowing k) (hb : b.valid) (hlaw : HasLawOn P h b.law) (hz : z ∈ H)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, N27_1.regularLog (around hWin z) (γ ω) := by
  have hP := N43_2Fin.isProb_law hk hb
  have hv := N43_2Fin.version (θ := θ) hk hb hz
  have hl : (Background.proper hWin b.mean).law = b.law := ite_eq_right N43_1Fin.half_greenian.2.1
  have hfam : OrdinaryFamily (.proper hWin b.mean) k b.law (fun _ : ℕ => z) (fun _ => θ) id
      (fun f (_ : ℕ) => halfRay k θ b z f) :=
    ⟨hk, N43_1Fin.half_fits hb, hP, ⟨aemeasurable_id, Measure.map_id.trans hl.symm⟩,
      fun _ => hv.2, N28_4Fin.indep_graph measurable_id (measurable_pi_iff.2 fun _ => hv.1)⟩
  have h1 : ∀ᵐ f ∂b.law, N27_1.regularLog (around hWin z) (halfRay k θ b z f) :=
    (N27_1.FamilyLog hfam).mono fun _ hx => hx 0
  have h2 : ∀ᵐ x ∂P, N27_1.regularLog (around hWin z) (halfRay k θ b z (h x)) :=
    ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact h1)
  obtain ⟨g1, g2, g3, -⟩ := N43_1Fin.half_greenian
  have hm : properMean hWin b.mean := ⟨g1, g2, g3, (N42_1WordField.steps_mean_spec hb).1⟩
  filter_upwards [h2, N31_7Fin.ray_eq hk hm hv.1 hv.2 hlaw hγ] with x hx he
  rw [he]; exact hx

/-- The condition on the stopped line which says that level `W` has ended by time `t`. -/
private def Ended (W : Set ℂ) (t : ℝ) (f : ℚ → ℂ) : Prop :=
  ∃ c : ℕ, ∀ m : ℕ, ∃ q : ℚ, -(c : ℝ) ≤ q ∧ (q : ℝ) ≤ t ∧
    infDist (Complex.exp (f q)) Wᶜ < 1 / (m + 1)

private theorem measurableSet_ended (W : Set ℂ) (t : ℝ) : MeasurableSet {f | Ended W t f} := by
  have : {f : ℚ → ℂ | Ended W t f} = ⋃ c : ℕ, ⋂ m : ℕ, ⋃ q : ℚ, ⋃ (_ : -(c : ℝ) ≤ q),
      ⋃ (_ : (q : ℝ) ≤ t), {f | infDist (Complex.exp (f q)) Wᶜ < 1 / (m + 1)} := by
    ext f
    simp only [Ended, mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  rw [this]
  refine .iUnion fun c => .iInter fun m => .iUnion fun q => .iUnion fun _ => .iUnion fun _ => ?_
  exact measurableSet_lt (((continuous_infDist_pt _).measurable.comp
    (Complex.measurable_exp.comp (measurable_pi_apply q)))) measurable_const

private theorem ended_iff {k θ : ℝ} {z : ℂ} {γ : Ω → Ray} {ω : Ω}
    (hw : N25_6Fin.Walks (around hWin z) (γ ω)) (hr : N27_1.regularLog (around hWin z) (γ ω))
    (n : ℕ) (t : ℝ) :
    exitStop z γ n ω ≤ t ↔
      Ended (points (exhauster (around hWin z) n)) t (rayPast z γ k θ t ω) := by
  set V := around hWin z with hV
  set ρ := Ray.endTime V (γ ω) n with hρ
  set g := (γ ω n).η with hg
  set W := points (exhauster V n) with hW
  have hgc : Continuous g := N25_6Fin.Walks.continuous_η hw n
  have hout : g ρ ∉ W := (N27_3K9.endTime_le_iff hw n ρ).1 le_rfl
  have hin : ∀ s < ρ, g s ∈ W := fun s hs => by_contra fun hn =>
    absurd ((N27_3K9.endTime_le_iff hw n s).2 hn) (not_le.2 hs)
  -- the stopped line reads the path of level `n`
  have hread : ∀ q : ℚ, (q : ℝ) ≤ t → (q : ℝ) ≤ ρ →
      Complex.exp (rayPast z γ k θ t ω q) = g q := by
    intro q hqt hqρ
    have hlive : Ray.live V (γ ω) q := ⟨n, hqρ⟩
    have h1 : rayPast z γ k θ t ω q = Ray.logPath V (γ ω) q := by
      have hlive' : min (q : ℝ) t ∈ (Passage.ray hWin z (γ ω) k θ).I := by
        rw [min_eq_left hqt]; exact hlive
      unfold rayPast
      rw [ite_eq_left hlive', min_eq_left hqt]
    rw [h1, hr.2.2.2.2.2.2 q hlive]
    exact (hw.read hqρ).2
  have hd : Continuous fun s => infDist (g s) Wᶜ := (continuous_infDist_pt _).comp hgc
  change ρ ≤ t ↔ _
  constructor
  · intro hρt
    refine ⟨⌈-ρ⌉₊ + 1, fun m => ?_⟩
    have h0 : infDist (g ρ) Wᶜ < 1 / (m + 1) := by
      rw [infDist_zero_of_mem (show g ρ ∈ Wᶜ from hout)]; positivity
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 (hd.continuousAt.eventually_lt_const h0)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (ρ - δ) (ρ - 1) < ρ from
      max_lt (by linarith) (by linarith))
    have hq3 : ρ - δ < q := (le_max_left _ _).trans_lt hq1
    have hq4 : ρ - 1 < q := (le_max_right _ _).trans_lt hq1
    refine ⟨q, ?_, hq2.le.trans hρt, ?_⟩
    · push_cast
      linarith [Nat.le_ceil (-ρ)]
    · rw [hread q (hq2.le.trans hρt) hq2.le]
      refine hsub ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  · rintro ⟨c, hc⟩
    by_contra htρ
    rw [not_le] at htρ
    obtain ⟨q0, hq0, hq0', -⟩ := hc 0
    have hne : (Icc (-(c : ℝ)) t).Nonempty := ⟨q0, hq0, hq0'⟩
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hne hd.continuousOn
    have hpos : 0 < infDist (g s) Wᶜ :=
      ((exhauster V n).isOpen.isClosed_compl.notMem_iff_infDist_pos ⟨g ρ, hout⟩).1
        (not_not_intro (hin s (hs.2.trans_lt htρ)))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    obtain ⟨q, hq1, hq2, hq3⟩ := hc m
    rw [hread q hq2 (hq2.trans htρ.le)] at hq3
    exact absurd (isMinOn_iff.1 hmin q ⟨hq1, hq2⟩) (not_le.2 (hq3.trans hm))

/-- **The exit stops.** -/
theorem exitStop_spec (k θ : ℝ) (b : Steps) (h : Ω → HField) (z : ℂ) (γ : Ω → Ray) [IsProbabilityMeasure P]
    (hk : flowing k) (hb : b.valid) (hlaw : HasLawOn P h b.law) (hz : z ∈ H)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    (∀ n, AEMeasurable (exitStop z γ n) P) ∧
    (∀ᵐ ω ∂P, Monotone fun n => exitStop z γ n ω) ∧
    (∀ n ω, exitStop z γ n ω ∈ (Passage.ray hWin z (γ ω) k θ).I) ∧
    (∀ n t, Known P (observed (rayPast z γ k θ t)) {ω | exitStop z γ n ω ≤ t}) := by
  obtain ⟨g1, g2, g3, -⟩ := N43_1Fin.half_greenian
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hV := N30_2Around.properData_around (θ * (Seed.flow k 0 0).σ)
    (m := b.mean) g1 g2 g3 (N25_6Fin.mean_spec hb).1 hz
  have hrg : ∀ᵐ x ∂P, N25_1Fin.Rg (.flow k 0 0) (around hWin z) (γ x) :=
    N25_1Fin.rg_proper (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hV) (stop_law hγ)
  have hw : ∀ᵐ x ∂P, N25_6Fin.Walks (around hWin z) (γ x) :=
    hrg.mono fun _ hx => N28_2Fin.walks_of_rg hx
  refine ⟨fun n => ?_, ?_, fun n ω => ⟨n, le_rfl⟩, fun n t => ?_⟩
  · exact N27_3K9.aem_endTime hγ.2.1 (hrg.mono fun x hx => N27_3K9.good_of hx) n
  · exact hw.mono fun x hx i j hij => (hx.past hij).1
  · refine ⟨rayPast z γ k θ t ⁻¹' {f | Ended (points (exhauster (around hWin z) n)) t f},
      ⟨_, measurableSet_ended _ _, rfl⟩, ?_⟩
    filter_upwards [hw, ae_regular hk hb hlaw hz hγ] with ω h1 h2
    exact ended_iff h1 h2 n t

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.ae_ray_escapes
#print axioms IGBlueprint.PrintedIV.exitStop_spec
