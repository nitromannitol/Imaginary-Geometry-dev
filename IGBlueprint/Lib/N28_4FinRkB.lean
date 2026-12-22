import IGBlueprint.Lib.N28_4FinRkA
import IGBlueprint.Lib.N28_4FinAlign
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N28_3EqualAngleOrder
import IGBlueprint.Lib.N28_3RankAssembly
import IGBlueprint.Lib.N28_3Rank
import IGBlueprint.S21Entrance

/-!
# Node 28.4: bank transport of an entrance pair, with proved inputs

See `N28_4FinRkA`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N28_4Fin.Rk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

/-! From `N29_1HistoryConditional`. -/

section

open IGBlueprint.Lib.N29_1

open Set Filter Topology MeasureTheory ProbabilityTheory Metric

open scoped NNReal Real

open IGBlueprint N29_2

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
  haveI := N24_5.Closed.isProb_entrance hp
  obtain ⟨K,hG,hK⟩ := disk_restart hp t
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
    filter_upwards [(N24_5.Closed.isEntrance hp).2.2.1] with x hx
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

end

/-! From `N29_1BankIncrement`. -/

section

open IGBlueprint.Lib.N29_1

open Set Filter Topology MeasureTheory ProbabilityTheory Metric

open scoped ENNReal NNReal

open IGBlueprint

/-- On a measurable event of short driving oscillation, the difference of the
actual bank readings at the two deterministic cuts converges to zero in
measure. All witnesses are observations of the fixed original representatives. -/
theorem short_bank_increment_inMeasure {p : Seed} (hp : p.good)
    (B : ℝ → ℕ → PlaneRay × PlaneField → ℝ) (hB : ∀ s n, Measurable (B s n))
    (hBe : ∀ s n e (he : e.generated) H, B s n (e,H) = cutBankRead p e s H n) :
    ∃ ε > 0, ∃ τ > 0, ∀ {s t : ℝ} (E : Set (PlanePair p)),
      0 ≤ s → s < t → t-s ≤ τ →
      (∀ᵐ x ∂(entrance p).restrict E, ∀ u ∈ Icc s t, |x.1.U u-x.1.U s| ≤ ε/4) →
      TendstoInMeasure ((entrance p).restrict E) (fun n x => B t n (x.1,x.2.rep)-B s n (x.1,x.2.rep)) atTop (fun _ => 0) := by
  obtain ⟨ε,hε,τ,hτ,hshort⟩ := short_bank_comparison hp
  refine ⟨ε,hε,τ,hτ,?_⟩
  intro s t E hs hst ht hosc
  let T := (t-s).toNNReal
  let P := entrance p
  let Z := fun n (x : PlanePair p) => (x.1.rechart p t x.2).rep
    (historyBankDifference p s t T n (x.1.past t))-comparisonMean p s t T n (x.1.record p.ρ t)
  let Y := fun n (x : PlanePair p) => B t n (x.1,x.2.rep)-B s n (x.1,x.2.rep)
  haveI := N24_5.Closed.isProb_entrance hp
  obtain ⟨hZ,hZm⟩ := entrance_comparison_tendsto hp hs hst.le
  have hZm' (n : ℕ) : AEMeasurable (Z n) P := hZm n
  have hZ' : TendstoInMeasure (P.restrict E) Z atTop (fun _ => 0) := tendstoInMeasure_restrict_measure hZ E
  have hY (n : ℕ) : Measurable (Y n) := by
    have hrep : Measurable (fun x : PlanePair p => (x.1,x.2.rep)) := measurable_fst.prodMk
      ((N21_2.measurable_rep (N21_2.seed_r_pos hp)).comp measurable_snd)
    exact ((hB t n).comp hrep).sub ((hB s n).comp hrep)
  have hErrMeas (n : ℕ) : AEStronglyMeasurable (fun x => Y n x-Z n x) (P.restrict E) :=
    ((hY n).aemeasurable.sub (hZm' n)).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hVne : (points punctured).Nonempty := by
    rw [PlaneTurn.points_punctured]
    refine ⟨(1/2 : ℂ),?_,?_⟩
    · change (1/2 : ℂ) ∈ ball (0 : ℂ) 1
      norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    · norm_num
  have hError : ∀ᵐ x ∂P.restrict E, Tendsto (fun n => Y n x-Z n x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (N24_5.Closed.isEntrance hp).2.2.1,hosc] with x hx hOsc
    have he : x.1.generated := fun r => (hx.2 r).1
    have h := hshort x.1 s t x.2.rep he hx.1 (hx.2 t).2.1 hs hst ht hOsc
    refine h.congr' (Eventually.of_forall fun n => ?_)
    let φ := historyBankDifference p s t T n (x.1.past t)
    have hm : mass φ = 0 := historyBankDifference_mass_zero p s t T n (x.1.past t)
    have hQ : (x.1.rechart p t x.2).rep φ = cutExteriorField p x.1 t x.2.rep φ := by
      change (reduceField p.r (cutExteriorField p x.1 t x.2.rep)).rep φ = _
      exact rep_reduce_apply_mass_zero hVne (N21_2.seed_r_pos hp) _ hm
    change cutBankRead p x.1 t x.2.rep n-cutBankRead p x.1 s x.2.rep n-
      (cutExteriorField p x.1 t x.2.rep φ-comparisonMean p s t T n (x.1.record p.ρ t)) = Y n x-Z n x
    unfold Y Z
    rw [hBe t n x.1 he x.2.rep,hBe s n x.1 he x.2.rep,hQ]
  have hErr : TendstoInMeasure (P.restrict E) (fun n x => Y n x-Z n x) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae hErrMeas hError
  have hSum := tendstoInMeasure_add_zero hErr hZ'
  have hEq : (fun n x => Y n x-Z n x+Z n x) = Y := by funext n x; ring
  rwa [hEq] at hSum

end

/-! From `N28_3BankTransport`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory ProbabilityTheory

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- The real bank agreement through a dyadic capacity interval is valid on
the actual entrance pairs, independently of any field determination.
The finite partition is chosen according to the observed driver path. -/
theorem ae_cut_bank_limits_equal {p : Seed} (hp : p.good) {u v : PlanePair p → ℝ}
    (hends : ∀ᵐ x ∂entrance p,
      Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => cutBankRead p x.1 (Real.log 2) x.2.rep n) atTop (𝓝 (v x))) :
    ∀ᵐ x ∂entrance p, u x = v x := by
  choose R hRm hRe using fun s n => exists_measurable_cutBankRead p s n
  obtain ⟨ε,hε,τ,hτ,hInc⟩ := short_bank_increment_inMeasure hp R hRm hRe
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let P := entrance p
  let E := fun m => bankPartitionEvent (p := p) c ε τ m
  let V := fun n (x : PlanePair p) => R c n (x.1,x.2.rep)
  let U := fun n (x : PlanePair p) => R 0 n (x.1,x.2.rep)
  haveI := N24_5.Closed.isProb_entrance hp
  have hE (m : ℕ) : MeasurableSet (E m) := measurableSet_bankPartitionEvent c ε τ m
  have hcanon := (N24_5.Closed.isEntrance hp).2.2.1
  have hcover : ∀ᵐ x ∂P, ∃ m, x ∈ E m := by
    filter_upwards [hcanon] with x hx
    exact exists_bankPartitionEvent hc hε hτ (N24_5.continuous_U_of_generated (fun t => (hx.2 t).1))
  have hUV : ∀ᵐ x ∂P, Tendsto (fun n => U n x) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => V n x) atTop (𝓝 (v x)) := by
    filter_upwards [hends,hcanon] with x hx hcan
    have he : x.1.generated := fun t => (hcan.2 t).1
    exact ⟨hx.1.congr' (Eventually.of_forall fun n => (hRe 0 n x.1 he x.2.rep).symm),
      hx.2.congr' (Eventually.of_forall fun n => (hRe c n x.1 he x.2.rep).symm)⟩
  have hlocal (m : ℕ) : ∀ᵐ x ∂P.restrict (E m), u x = v x := by
    let Z := fun n j (x : PlanePair p) => R (bankPartition c m j) n (x.1,x.2.rep)
    by_cases hw : c/(m+1 : ℕ) ≤ τ
    · have hz (j : ℕ) (hj : j < m+1) : TendstoInMeasure (P.restrict (E m))
          (fun n x => Z n (j+1) x-Z n j x) atTop (fun _ => 0) := by
        have hs := (bankPartition_mem hc.le (m := m) (j := j) hj.le).1
        have hgap := bankPartition_gap c m j
        have ht : bankPartition c m j < bankPartition c m (j+1) := by
          have hp' : 0 < c/(m+1 : ℕ) := by positivity
          linarith
        refine hInc (E m) hs ht (hgap.trans_le hw) ?_
        filter_upwards [ae_restrict_mem (hE m),ae_restrict_of_ae hcanon] with x hx hcan
        exact fun t ht' => bankPartitionEvent_osc hx (N24_5.continuous_U_of_generated (fun r => (hcan.2 r).1)) hj ht'
      have hh := tendstoInMeasure_telescoping (m+1) hz
      have ht : TendstoInMeasure (P.restrict (E m)) (fun n x => V n x-U n x) atTop (fun _ => 0) := by
        simpa only [Z,bankPartition_end,bankPartition_zero,U,V] using hh
      obtain ⟨ns,hns,hns'⟩ := ht.exists_seq_tendsto_ae
      filter_upwards [ae_restrict_of_ae hUV,hns'] with x hx h'
      have hl := tendsto_nhds_unique ((hx.2.sub hx.1).comp hns.tendsto_atTop) h'
      linarith
    · have hEmpty : E m = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => hw hx.1
      rw [hEmpty,Measure.restrict_empty,ae_zero]
      simp
  have hall : ∀ᵐ x ∂P, ∀ m, x ∈ E m → u x = v x :=
    ae_all_iff.2 fun m => (ae_restrict_iff' (hE m)).1 (hlocal m)
  have hEq : ∀ᵐ x ∂P, u x = v x := by
    filter_upwards [hall,hcover] with x hx ⟨m,hm⟩
    exact hx m hm
  exact hEq

/-- Shift the actual sampled ray and regular field together. The late bank
limit, after dilation and height normalization, is read at the new zero cut. -/
theorem dyadic_pair_bank_limits {p : Seed} (hp : p.good)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) (J : PlanePair p → ℤ)
    (hlim : ∀ᵐ x ∂entrance p, Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r))) :
    ∀ᵐ x ∂entrance p,
      Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r)) ∧
      Tendsto (fun n => cutBankRead p x.1 (Real.log 2) x.2.rep n) atTop
        (𝓝 (((J (dyadicJoint p x) : ℝ)+(scaledOffset p x.2 : ℝ))*p.r+
          (fracTurn (x.1.U (Real.log 2))-x.1.U (Real.log 2))*(p.r/fullTurn))) := by
  let c := Real.log 2
  let D := dyadicField p
  have hLate := ae_of_ae_map (p := fun x : PlanePair p =>
      Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r)))
    hInv.1 (by rw [hInv.2]; exact hlim)
  have hcanon := (N24_5.Closed.isEntrance hp).2.2.1
  filter_upwards [hlim,hLate,hcanon] with x h0 h1 hcan
  let e := x.1
  let y := x.2
  let e' := e.viewedAt c
  have he : e.generated := fun t => (hcan.2 t).1
  have he' := N24_5Scale.viewedAt_generated c he
  have hN' : e'.normalized := by
    unfold PlaneRay.normalized
    change fracTurn (e.U c) + (e.U (0+c)-e.U c) = _
    rw [zero_add,sub_self,add_zero]
    have hU : e'.U 0 = fracTurn (e.U c) := by simp [e',PlaneRay.viewedAt]
    rw [hU]
    exact (N24_5Scale.fracTurn_congr (N24_5Scale.cis_fracTurn (e.U c))).symm
  refine ⟨h0,?_⟩
  let G := scaledRepresentative p y
  let m := scaledOffset p y
  have hscale : G = pullAdd ⊤ (fun z : ℂ => (Real.exp c : ℂ)*z) (fun _ => -p.b*c) y.rep := by
    dsimp [G,scaledRepresentative,c]
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rfl
  have hrep : shift (D y).rep ((m : ℝ)*p.r) = G := rep_actual_shift hp G
  have hread : Tendsto (fun n => selectedBankRead p n (⟨e',he'⟩,(D y).rep)) atTop
      (𝓝 ((J (dyadicJoint p x) : ℝ)*p.r)) := by
    apply h1.congr
    intro n
    exact cutBankRead_zero he' hN' (D y).rep n
  have hshift := selectedBankRead_shift hp e' he' (D y).rep ((m : ℝ)*p.r)
  rw [hrep] at hshift
  have hcut := cutBankRead_viewedAt hp he c y.rep
  rw [← hscale] at hcut
  have hl := (hread.add_const ((m : ℝ)*p.r)).add_const ((fracTurn (e.U c)-e.U c)*(p.r/fullTurn))
  have ht := hl.congr' (show ∀ᶠ n in atTop,
    selectedBankRead p n (⟨e',he'⟩,(D y).rep)+(m : ℝ)*p.r+(fracTurn (e.U c)-e.U c)*(p.r/fullTurn) =
      cutBankRead p e c y.rep n from by
    filter_upwards [hshift,hcut] with n hs hc
    rw [← hs,← hc])
  simpa only [add_mul,D,e,c,m,y] using ht

/-- The actual bank calibration at zero and the dyadic cut satisfies the
integer transport relation on entrance pairs. -/
theorem ae_selected_index_transport {p : Seed} (hp : p.good)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) (J : PlanePair p → ℤ)
    (hlim : ∀ᵐ x ∂entrance p, Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((J x : ℝ)*p.r))) :
    ∀ᵐ x ∂entrance p,
      fracTurn (x.1.U (Real.log 2))+(J (dyadicJoint p x) : ℝ)*fullTurn-
        (x.1.U (Real.log 2)+(J x : ℝ)*fullTurn) = -(scaledOffset p x.2 : ℝ)*fullTurn := by
  have h := ae_cut_bank_limits_equal hp (dyadic_pair_bank_limits hp hInv J hlim)
  have hTurn : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hr := (N21_2.seed_r_pos hp).ne'
  filter_upwards [h] with x hx
  field_simp [hTurn,hr] at hx
  linear_combination -hx

end

end IGBlueprint.Lib.N28_4Fin.Rk
