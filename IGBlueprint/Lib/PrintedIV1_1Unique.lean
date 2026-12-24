import IGBlueprint.Lib.PrintedIV1_1UniqueDefs
import IGBlueprint.Lib.PrintedIV1_1UniqueChain
import IGBlueprint.Lib.N21_2FinBase
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1AeFst
import IGBlueprint.Lib.N22_1AeMap
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1FinCongr
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N22_1PosteriorRead
import IGBlueprint.Lib.N22_1StopPull
import IGBlueprint.Lib.N25_2GffLaw

/-!
# Theorem 1.1 in a proper domain: uniqueness given the path

`printed_unique` derives the uniqueness of the law of the path and the field from the two lift
statements `LiftLawStmt` and `LiftSameStmt`. The lifted coupling has the prescription of node 22.1 at
the clock times, which determines it (`clock_exit_unique`), and forgetting the lift gives back the
printed coupling.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N25_2
  LQGMetric InteractingSLE.GFF

/-- Two couplings with the prescription at clock times are equal. -/
theorem clock_exit_unique {p : Seed} (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) {J J' : Measure (ExitPair U)} (hJ : ExitPrescriptionClock p m V J)
    (hJ' : ExitPrescriptionClock p m V J') : J = J' := by
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  let := mΩ
  let := hP
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0, subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U ≤ U)
  obtain ⟨S, hS, hField, _, hRet⟩ := reverse_absolute_exit_retained_clk hh hU hV G hJ
  obtain ⟨S', hS', hField', _, hRet'⟩ := reverse_absolute_exit_retained_clk hh hU hV G hJ'
  have he := absolute_exit_unique_clk hh.1 hp hV hS' hS hField' hField
  rw [he] at hRet'
  have hPair : J'.map (fun z => (z.1, restrictDist G.A z.2)) =
      J.map (fun z => (z.1, restrictDist G.A z.2)) := hRet'.symm.trans hRet
  obtain ⟨Lw, hLw, Lp, hLp, hLwG, hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  let := hLw
  let := hLp
  rw [proper_retained_reconstruct_clk hh hU hV G Lw hLwG Lp hLpG hJ,
    proper_retained_reconstruct_clk hh hU hV G Lw hLwG Lp hLpG hJ', hPair]

/-! ## The exit time is a stop of the record without the lift -/

/-- The histories whose path has left `V` by the time `t`, read from the positions only. -/
private def leftBy (V : Window) (t : ℝ) {α β : Type} : Set (ℝ → α × β × ℂ) :=
  {f | ∃ n : ℕ, ∀ k : ℕ, ∃ q : ℚ, -(n : ℝ) ≤ q ∧ (q : ℝ) ≤ t ∧
    infDist (f q).2.2 (points V)ᶜ < 1 / ((k : ℝ) + 1)}

private theorem measurableSet_leftBy (V : Window) (t : ℝ) {α β : Type} [MeasurableSpace α]
    [MeasurableSpace β] : MeasurableSet (leftBy V t : Set (ℝ → α × β × ℂ)) := by
  have he : (leftBy V t : Set (ℝ → α × β × ℂ)) = ⋃ n : ℕ, ⋂ k : ℕ, ⋃ q : ℚ,
      {f | -(n : ℝ) ≤ q ∧ (q : ℝ) ≤ t ∧ infDist (f q).2.2 (points V)ᶜ < 1 / ((k : ℝ) + 1)} := by
    ext f
    simp [leftBy]
  rw [he]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  exact measurableSet_lt ((continuous_infDist_pt _).measurable.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _)))) measurable_const

private theorem past_mem_leftBy {e : PlaneRay} {V : Window} (hc : Continuous e.η) {T : ℝ}
    (hhit : e.η T ∉ points V) (hprev : ∀ u < T, e.η u ∈ points V) (t : ℝ) :
    e.past t ∈ leftBy V t ↔ T ≤ t := by
  have hK : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
  have hne : ((points V)ᶜ).Nonempty := ⟨_, hhit⟩
  have hval : ∀ q : ℚ, (q : ℝ) ≤ t → (e.past t q).2.2 = e.η q := by
    intro q hq
    change e.η (min (q : ℝ) t) = e.η q
    rw [min_eq_left hq]
  constructor
  · rintro ⟨n, hn⟩
    choose q hq1 hq2 hq3 using hn
    obtain ⟨u, hu, φ, hφ, hl⟩ := (isCompact_Icc (a := -(n : ℝ)) (b := t)).tendsto_subseq
      (x := fun k => ((q k : ℚ) : ℝ)) fun k => ⟨hq1 k, hq2 k⟩
    have h1 : Tendsto (fun k => infDist (e.η (q (φ k))) (points V)ᶜ) atTop
        (𝓝 (infDist (e.η u) (points V)ᶜ)) :=
      (((continuous_infDist_pt _).comp hc).tendsto u).comp hl
    have h2 : Tendsto (fun k => infDist (e.η (q (φ k))) (points V)ᶜ) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => infDist_nonneg) (fun k => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      rw [← hval _ (hq2 _)]
      exact (hq3 _).le
    have h3 : e.η u ∈ (points V)ᶜ :=
      (hK.mem_iff_infDist_zero hne).2 (tendsto_nhds_unique h1 h2)
    by_contra hT
    exact h3 (hprev u (lt_of_le_of_lt hu.2 (not_le.1 hT)))
  · intro hT
    obtain ⟨n, hn⟩ := exists_nat_ge (1 - T)
    refine ⟨n, fun k => ?_⟩
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hcont : ContinuousAt (fun u => infDist (e.η u) (points V)ᶜ) T :=
      ((continuous_infDist_pt _).comp hc).continuousAt
    have h0 : infDist (e.η T) (points V)ᶜ = 0 := infDist_zero_of_mem hhit
    have hev : ∀ᶠ u in 𝓝 T, infDist (e.η u) (points V)ᶜ < 1 / ((k : ℝ) + 1) :=
      hcont.eventually_lt_const (show infDist (e.η T) (points V)ᶜ < 1 / ((k : ℝ) + 1) by rw [h0]; exact hk)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (T - δ) (T - 1) < T from
      max_lt (by linarith) (by linarith))
    have hqt : (q : ℝ) ≤ t := hq2.le.trans hT
    refine ⟨q, ?_, hqt, ?_⟩
    · have := (le_max_right (T - δ) (T - 1)).trans_lt hq1
      linarith
    · rw [hval q hqt]
      refine hball ?_
      rw [Real.dist_eq, abs_lt]
      have := (le_max_left (T - δ) (T - 1)).trans_lt hq1
      exact ⟨by linarith, by linarith⟩

private theorem exit_time_recordStop_past {P : Measure PlaneRay} {V : Window}
    (hP : ∀ᵐ e ∂P, e ∈ planeCont ∧ e.stoppedAt V) :
    RecordStop P PlaneRay.past (fun e => e.exitTime V) := by
  refine ⟨aemeasurable_exitTime measurable_id (hP.mono fun _ h => h.1) V, fun t => ?_⟩
  refine ⟨(fun e : PlaneRay => e.past t) ⁻¹' leftBy V t,
    MeasurableSpace.measurableSet_comap.2 ⟨_, measurableSet_leftBy V t, rfl⟩, ?_⟩
  filter_upwards [hP] with e he
  exact (past_mem_leftBy he.1.1.2 he.2.1 he.2.2.1 t).symm

private theorem exit_clock_recordStop_past {P : Measure PlaneRay} {V : Window}
    (hP : ∀ᵐ e ∂P, e ∈ planeCont ∧ e.stoppedAt V) (s : ℝ) :
    RecordStop P PlaneRay.past (fun e => min s (e.exitTime V)) := by
  refine ⟨aemeasurable_const.min (aemeasurable_exitTime measurable_id (hP.mono fun _ h => h.1) V),
    fun t => ?_⟩
  by_cases hst : s ≤ t
  · exact ⟨univ, @MeasurableSet.univ _ (observed fun e : PlaneRay => e.past t),
      ae_of_all _ fun e => by simp [hst]⟩
  · refine ⟨(fun e : PlaneRay => e.past t) ⁻¹' leftBy V t,
      MeasurableSpace.measurableSet_comap.2 ⟨_, measurableSet_leftBy V t, rfl⟩, ?_⟩
    filter_upwards [hP] with e he
    change min s (e.exitTime V) ≤ t ↔ e.past t ∈ leftBy V t
    rw [min_le_iff, past_mem_leftBy he.1.1.2 he.2.1 he.2.2.1]
    simp [hst]

private theorem clockStop_recordStop_past {P : Measure PlaneRay} {V : Window}
    (hP : ∀ᵐ e ∂P, e ∈ planeCont ∧ e.stoppedAt V) {τ : PlaneRay → ℝ} (hτ : clockStop V τ) :
    RecordStop P PlaneRay.past τ := by
  rcases hτ with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact exit_time_recordStop_past hP
  · exact exit_clock_recordStop_past hP s
  · exact N21_2Fin.recordStop_time P s

/-! ## Full turns added to a path -/

private theorem liftRay_zero (e : PlaneRay) : liftRay e 0 = e := by
  cases e
  simp [liftRay]

private theorem liftRay_liftRay (e : PlaneRay) (i j : ℤ) : liftRay (liftRay e i) j = liftRay e (i + j) := by
  cases e
  simp [liftRay, add_mul, add_assoc]

/-- A stopped path with `n` turns added to its normalised lift is the path itself with some turns
added. -/
private theorem lift_noLift_eq {e : PlaneRay} {t : ℝ} (he : e.absolute t = e) (n : ℤ) :
    liftRay (e.noLift t) n = liftRay e (n - e.index t) := by
  have h := liftRay_noLift e 0 t
  rw [liftRay_zero, he, add_zero] at h
  calc liftRay (e.noLift t) n = liftRay (e.noLift t) (e.index t + (n - e.index t)) := by
        congr 1
        ring
    _ = liftRay (liftRay (e.noLift t) (e.index t)) (n - e.index t) := (liftRay_liftRay _ _ _).symm
    _ = _ := by rw [← h]

private theorem noLift_liftRay (e : PlaneRay) (i : ℤ) (t : ℝ) : (liftRay e i).noLift t = e.noLift t := by
  unfold PlaneRay.noLift
  congr 1
  funext s
  rw [liftRay_frac]
  simp only [liftRay]
  ring

private theorem liftRay_admissibleTo {e : PlaneRay} {T : ℝ} (he : e.admissibleTo T) (i : ℤ) :
    (liftRay e i).admissibleTo T := by
  refine ⟨liftRay_geometric he.1 i, ?_⟩
  have h := he.2
  unfold PlaneRay.coherentTo at h ⊢
  simpa only [liftRay_oldPoint, show ∀ s, (liftRay e i).cut s = e.cut s from fun _ => rfl] using h

private theorem liftRay_passiveTo {e : PlaneRay} {T : ℝ} (he : e.passiveTo T) (i : ℤ) :
    (liftRay e i).passiveTo T := by
  unfold PlaneRay.passiveTo PlaneRay.coherentTo at he ⊢
  simpa only [liftRay_oldPoint, show ∀ s, (liftRay e i).cut s = e.cut s from fun _ => rfl] using he

private theorem liftRay_stoppedAt {e : PlaneRay} {V : Window} (he : e.stoppedAt V) (i : ℤ) :
    (liftRay e i).stoppedAt V := by
  refine ⟨he.1, he.2.1, ?_⟩
  change (liftRay e i).absolute (e.exitTime V) = liftRay e i
  rw [liftRay_absolute]
  exact congrArg (fun a => liftRay a i) he.2.2

private theorem clockStop_liftRay {V : Window} {τ : PlaneRay → ℝ} (hτ : clockStop V τ) (e : PlaneRay)
    (i : ℤ) : τ (liftRay e i) = τ e := by
  rcases hτ with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> rfl

/-! ## Uniqueness -/

private theorem lifted_coupling (law : LiftLawStmt) (same : LiftSameStmt) {p : Seed} (hp : p.good)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {J : Measure (ExitPair U)}
    (hJ : PrintedExitPrescription p m V J) :
    let q := fun x : ExitPair U => (x.1.noLift (x.1.exitTime V), x.2)
    AEMeasurable q J ∧ ∃ Js : Measure (ExitPair U), ExitPrescriptionClock p m V Js ∧
      AEMeasurable q Js ∧ Js.map q = J.map q := by
  intro q
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have := hJ.1.1
  have hc : ∀ᵐ x ∂J, x.1 ∈ planeCont :=
    hJ.2.1.mono fun x hx => continuous_stopped_plane hx.1 hx.2.1
  have hPr : ∀ᵐ e ∂J.map Prod.fst, e ∈ planeCont ∧ e.stoppedAt V := by
    refine ae_fst_pred (A := fun e => e ∈ planeCont ∧ e.stoppedAt V) ?_
    filter_upwards [hc, hJ.2.1] with x hx hy
    exact ⟨hx, hy.1⟩
  have hT : AEMeasurable (fun x : ExitPair U => x.1.exitTime V) J :=
    aemeasurable_exitTime measurable_fst hc V
  have hq : AEMeasurable q J :=
    (N22_1.aemeasurable_noLift measurable_fst hc hT).prodMk measurable_snd.aemeasurable
  refine ⟨hq, ?_⟩
  -- the turns at the exit time, and the coupling of the lifted path with the field
  have hstopT := exit_time_recordStop_past hPr
  obtain ⟨NT, hNT⟩ := law p hp U m hU V hV J hJ (fun e => e.exitTime V) hstopT
    (ae_of_all _ fun _ => le_rfl)
  let E : ExitPair U → ExitPair U := fun x =>
    (liftRay (x.1.noLift (x.1.exitTime V)) (NT x), x.2)
  have hE : AEMeasurable E J := by
    have hF : AEMeasurable (fun x : ExitPair U =>
        (x.1.exitTime V, liftRay (x.1.noLift (x.1.exitTime V)) (NT x))) J := hNT.1
    exact hF.snd.prodMk measurable_snd.aemeasurable
  have hEk : ∀ᵐ x ∂J, ∃ k : ℤ, (E x).1 = liftRay x.1 k := by
    filter_upwards [hJ.2.1] with x hx
    exact ⟨_, lift_noLift_eq hx.1.2.2 (NT x)⟩
  have hcE : ∀ᵐ x ∂J, (E x).1 ∈ planeCont := by
    filter_upwards [hc, hEk] with x hx ⟨k, hk⟩
    rw [hk]
    exact liftRay_cont hx k
  let Js := J.map E
  have : IsProbabilityMeasure Js := (Measure.isProbabilityMeasure_map_iff hE).2 inferInstance
  have hcs : ∀ᵐ x ∂Js, x.1 ∈ planeCont := ae_map_exitPair_pred hE hc hcE hcE
  have hgeo : ∀ᵐ x ∂Js, let t := x.1.exitTime V
      x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t) := by
    refine ae_map_exitPair_pred hE hc hcE (A := fun y => y.1.stoppedAt V ∧
      y.1.admissibleTo (y.1.exitTime V) ∧ (p.ρ = 0 → y.1.passiveTo (y.1.exitTime V))) ?_
    filter_upwards [hJ.2.1, hEk] with x hx ⟨k, hk⟩
    rw [hk]
    exact ⟨liftRay_stoppedAt hx.1 k, liftRay_admissibleTo hx.2.1 k,
      fun h0 => liftRay_passiveTo (hx.2.2 h0) k⟩
  have hGFF : GFF Js Prod.snd m := by
    have hml : LocallyIntegrableOn m (points U) :=
      (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
    refine (gff_iff hml).2 ⟨inferInstance, measurable_snd, ?_⟩
    apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq ((gff_iff hml).1 hJ.1).2.2
      ((measurable_sub_fld _).comp measurable_snd)
    exact AEMeasurable.map_map_of_aemeasurable
      ((measurable_sub_fld _).comp measurable_snd).aemeasurable hE
  have hclock : ExitPrescriptionClock p m V Js := by
    refine ⟨hGFF, hgeo, fun τ hτ hstop => ?_⟩
    intro H
    have hτE : ∀ᵐ x ∂J, τ (E x).1 = τ x.1 := by
      filter_upwards [hEk] with x ⟨k, hk⟩
      rw [hk, clockStop_liftRay hτ]
    have hτp := clockStop_recordStop_past hPr hτ
    have hτle : ∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V := by
      filter_upwards [ae_of_ae_map hE hstop.2, hτE, hEk] with x hx hy ⟨k, hk⟩
      rw [← hy]
      refine hx.trans_eq ?_
      rw [hk]
      rfl
    obtain ⟨N, hN⟩ := law p hp U m hU V hV J hJ τ hτp hτle
    have hsame := same p hp U m hU V hV J hJ τ hτp hτle N NT hN hNT
    obtain ⟨hF, M, hg, hG⟩ := hN
    let F : ExitPair U → ℝ × PlaneRay := fun x =>
      (τ x.1, liftRay (x.1.noLift (τ x.1)) (N x))
    have hτs : AEMeasurable (fun x : ExitPair U => τ x.1) Js :=
      hstop.1.1.comp_measurable measurable_fst
    have hH : AEMeasurable H Js := hτs.prodMk (aemeasurable_absolute measurable_fst hcs hτs)
    have hFH : F =ᵐ[J] H ∘ E := by
      filter_upwards [hτE, hsame] with x hx hy
      change (τ x.1, liftRay (x.1.noLift (τ x.1)) (N x)) =
        (τ (E x).1, (E x).1.absolute (τ (E x).1))
      rw [hx, hy]
    let A (x : ExitPair U) := points U \ x.1.trace (τ x.1)
    have hAB : A =ᵐ[J] A ∘ E := by
      filter_upwards [hτE, hEk] with x hx ⟨k, hk⟩
      change points U \ x.1.trace (τ x.1) = points U \ (E x).1.trace (τ (E x).1)
      rw [hx, hk]
      rfl
    obtain ⟨N', hMN, hNG⟩ := greenGiven_push_exit hE hc hcE hF hH hFH (ae_of_all _ fun _ => rfl) hAB hG
    refine ⟨N', ?_, hNG⟩
    have hgr : ∀ᵐ x ∂J, (E x).1.grounded p m (τ (E x).1) (N' (E x)) := by
      filter_upwards [hg, hMN, hsame, hτE, hcE, hEk, hJ.2.1] with x hx hy hz hτx hcx ⟨k, hk⟩ hgx
      rw [hτx, ← show M x = N' (E x) from hy]
      have h0 : Tendsto (E x).1.η atBot (𝓝 0) := by
        rw [hk]
        exact hgx.2.1.1.1
      have hz' : liftRay (x.1.noLift (τ x.1)) (N x) = (E x).1.absolute (τ x.1) := hz
      rw [hz'] at hx
      have hsp := (N22_1Fin.SamePast.absolute (E x).1 (τ x.1)).symm
      refine hsp.grounded (h0.congr' ?_) ?_ le_rfl p hx
      · filter_upwards [eventually_le_atBot (τ x.1)] with u hu
        change (E x).1.η u = (E x).1.η (min (τ x.1) u)
        rw [min_eq_right hu]
      · exact (hcx.1.2.comp (continuous_const.min continuous_id)).continuousOn
    exact ae_map_exitPair_pred hE hc hcE hgr
  have hqs : AEMeasurable q Js :=
    (N22_1.aemeasurable_noLift measurable_fst hcs
      (aemeasurable_exitTime measurable_fst hcs V)).prodMk measurable_snd.aemeasurable
  refine ⟨Js, hclock, hqs, ?_⟩
  rw [show Js.map q = J.map (q ∘ E) from AEMeasurable.map_map_of_aemeasurable hqs hE]
  refine Measure.map_congr ?_
  filter_upwards [hEk] with x ⟨k, hk⟩
  change ((E x).1.noLift ((E x).1.exitTime V), x.2) = (x.1.noLift (x.1.exitTime V), x.2)
  rw [hk, noLift_liftRay]
  rfl

/-- **Theorem 1.1 in a proper domain, uniqueness**, from the two lift statements. -/
theorem printed_unique (law : LiftLawStmt) (same : LiftSameStmt) : PrintedUniqueStmt := by
  intro p hp U m hU V hV J J' hJ hJ' q
  obtain ⟨hq, Js, hs, _, he⟩ := lifted_coupling law same hp hU hV hJ
  obtain ⟨hq', Js', hs', _, he'⟩ := lifted_coupling law same hp hU hV hJ'
  refine ⟨hq, hq', ?_⟩
  rw [← he, ← he', clock_exit_unique hp hU hV hs hs']

end IGBlueprint.PrintedIV
