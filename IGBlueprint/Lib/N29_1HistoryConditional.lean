import IGBlueprint.Lib.N29_1HistoryComparison

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The harmonic mean of the reciprocal word of a record, using its driver
and the first force mark. On entrance records this is the actual disk mean. -/
def recordHarmonic (p : Seed) (z : ExteriorRecord) : ℂ → ℝ :=
  (CircleWord.reciprocal z.2.2.w (RMk.headV z.2.2) p.ρ).harmonic p.q p.C

theorem measurable_recordHarmonic (p : Seed) :
    Measurable fun y : ExteriorRecord × ℂ => recordHarmonic p y.1 y.2 := by
  let a := fun y : ExteriorRecord × ℂ => y.1.2.2.w
  let b := fun y : ExteriorRecord × ℂ => RMk.headV y.1.2.2
  have hword : Measurable fun y : ExteriorRecord × ℂ => y.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have ha : Measurable a := RMk.measurable_cw.comp hword
  have hb : Measurable b := RMk.measurable_headV.comp hword
  have h1 : Measurable (fun y : ExteriorRecord × ℂ => (1-y.2*cis (-a y)).arg) :=
    Complex.measurable_arg.comp (measurable_const.sub (measurable_snd.mul (N21_2.continuous_cis.measurable.comp ha.neg)))
  have h2 : Measurable (fun y : ExteriorRecord × ℂ => (1-y.2*cis (-b y)).arg) :=
    Complex.measurable_arg.comp (measurable_const.sub (measurable_snd.mul (N21_2.continuous_cis.measurable.comp hb.neg)))
  have he (y : ExteriorRecord × ℂ) : recordHarmonic p y.1 y.2 =
      p.C-(a y+p.ρ*b y/2)/Real.sqrt p.q-2/Real.sqrt p.q*(1-y.2*cis (-a y)).arg-
        p.ρ/Real.sqrt p.q*(1-y.2*cis (-b y)).arg := by
    unfold recordHarmonic CircleWord.harmonic
    change p.C-(a y+(∑ i : Fin 1, p.ρ*b y)/2)/Real.sqrt p.q-2/Real.sqrt p.q*(1-y.2*cis (-a y)).arg-
      ∑ i : Fin 1, p.ρ/Real.sqrt p.q*(1-y.2*cis (-b y)).arg = _
    rw [Fin.sum_univ_one,Fin.sum_univ_one]
  simp_rw [he]
  exact ((measurable_const.sub ((ha.add ((hb.const_mul _).div_const _)).div_const _)).sub
    (h1.const_mul _)).sub (h2.const_mul _)

/-- Center the recorded mass-zero comparison by the harmonic mean of the
later disk word. This centering depends measurably only on that record. -/
def comparisonMean (p : Seed) (s t : ℝ) (T : ℝ≥0) (n : ℕ) (z : ExteriorRecord) : ℝ :=
  ∫ u, recordHarmonic p z u*historyBankDifference p s t T n z.2.1 u

theorem measurable_integral_test {Ω : Type} [MeasurableSpace Ω]
    (m : Ω → ℂ → ℝ) (hm : Measurable fun y : Ω × ℂ => m y.1 y.2)
    (φ : Ω → Test punctured) (hφ : ∀ z, Measurable fun ω => φ ω z) :
    Measurable fun ω => ∫ u, m ω u*φ ω u := by
  have hj : Measurable (fun y : ℂ × Ω => φ y.2 y.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (φ ω).continuous) hφ
  have hφ' : Measurable (fun y : Ω × ℂ => φ y.1 y.2) := hj.comp measurable_swap
  exact ((hm.mul hφ').stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_comparisonMean (p : Seed) (s t : ℝ) (T : ℝ≥0) (n : ℕ) :
    Measurable (comparisonMean p s t T n) := by
  let φ := fun z : ExteriorRecord => historyBankDifference p s t T n z.2.1
  have hφ (u : ℂ) : Measurable fun z : ExteriorRecord => φ z u :=
    (measurable_historyBankDifference p s t T n u).comp (measurable_fst.comp measurable_snd)
  exact measurable_integral_test (recordHarmonic p) (measurable_recordHarmonic p) φ hφ

/-- At every pair of nonnegative deterministic cuts, the later restart's
centered comparison converges to zero in measure. The support test makes the
comparison zero when transport is not possible. -/
theorem entrance_comparison_tendsto {p : Seed} (hp : p.good) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    let T := (t-s).toNNReal
    TendstoInMeasure (entrance p) (fun n x =>
      (x.1.rechart p t x.2).rep (historyBankDifference p s t T n (x.1.past t)) -
        comparisonMean p s t T n (x.1.record p.ρ t)) atTop (fun _ => 0) ∧
    (∀ n, AEMeasurable (fun x : PlanePair p =>
      (x.1.rechart p t x.2).rep (historyBankDifference p s t T n (x.1.past t))-
        comparisonMean p s t T n (x.1.record p.ρ t)) (entrance p)) := by
  intro T
  let R := fun x : PlanePair p => x.1.record p.ρ t
  let Φ := fun n (z : ExteriorRecord) => historyBankDifference p s t T n z.2.1
  let M := comparisonMean p s t T
  haveI := N24_5.isProb_entrance hp
  obtain ⟨K,hG,hK⟩ := entrance_disk_restart hp t
  have hφ (n : ℕ) (z : ℂ) : Measurable fun r : ExteriorRecord => Φ n r z :=
    (measurable_historyBankDifference p s t T n z).comp (measurable_fst.comp measurable_snd)
  have hM (n : ℕ) : ∀ᵐ z ∂(entrance p).map R, M n z = ∫ u, z.2.2.harmonic p.q p.C u*Φ n z u := by
    filter_upwards [hK] with z hz
    have hr := eq_reciprocal_of_mem hz.1
    change (∫ u, recordHarmonic p z u*Φ n z u) = _
    have he (u : ℂ) : recordHarmonic p z u = z.2.2.harmonic p.q p.C u := congrArg (fun a : CircleWord => a.harmonic p.q p.C u) hr.symm
    simp_rw [he]
  let A := {z : ExteriorRecord | Tendsto (fun n => greenCov (points dWin) (Φ n z) (Φ n z)) atTop (𝓝 0)}
  have hA : MeasurableSet A := measurableSet_tendsto _ fun n => measurable_fullDisk_variance (Φ n) (hφ n)
  have hlim : ∀ᵐ z ∂(entrance p).map R, z ∈ A := by
    refine (ae_map_iff hG.1 hA).2 ?_
    filter_upwards [(N24_5.isEntrance hp).2.2.1] with x hx
    have he : x.1.generated := fun u => (hx.2 u).1
    exact historyBankDifference_variance_tendsto hp he hx.1 hs hst T
  have hsub : punctured ≤ dWin := interior_mono diff_subset
  have hne : (points punctured).Nonempty := by
    rw [PlaneTurn.points_punctured]
    refine ⟨(1/2 : ℂ),?_,?_⟩
    · change (1/2 : ℂ) ∈ ball (0 : ℂ) 1
      norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    · norm_num
  refine ⟨given_mass_zero_tendstoInMeasure hsub hne (N21_2.seed_r_pos hp) hG
    (fun z => z.2.2.harmonic p.q p.C) (hK.mono fun _ hz => hz.2) Φ hφ
    (fun n z => historyBankDifference_mass_zero p s t T n z.2.1) M
    (measurable_comparisonMean p s t T) hM hlim,?_⟩
  intro n
  have hEval : Measurable fun z : ExteriorRecord × ModField punctured p.r => z.2.rep (Φ n z.1) :=
    (N29_2.measurable_pairing_of_testEval (Φ n) (hφ n)).comp
      (((measurable_rep_window hne (N21_2.seed_r_pos hp)).comp measurable_snd).prodMk measurable_fst)
  have hZ := hEval.sub ((measurable_comparisonMean p s t T n).comp measurable_fst)
  exact hZ.comp_aemeasurable (hG.1.prodMk hG.2.1)

end IGBlueprint.Lib.N29_1
