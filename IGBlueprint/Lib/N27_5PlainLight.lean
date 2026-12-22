import IGBlueprint.Lib.N27_5PlainSample
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N27_5RunsHelper
import IGBlueprint.Lib.N27_3_OwnProper
import IGBlueprint.Lib.N25_6MaxLevelReadMeas
import IGBlueprint.Lib.N25_6SeparatedCuts
import IGBlueprint.Lib.N25_6ChartCapCoordinates
import IGBlueprint.Lib.N27_1CommonDecoder
import IGBlueprint.Lib.N27_1ChordalStep
import IGBlueprint.Lib.N27_1OpeningWord
import IGBlueprint.Lib.N27_4_ArcRead

/-!
# 27.5, the tests succeed on the bare launch

A strictly earlier rational time of the ray from zero is cut, the future is drawn
independently, and the opening at the cut is tested against the bare launch.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1

/-- Almost every value of a measurable map has a preimage with any almost sure property. -/
theorem ae_exists_preimage {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableEq β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) {Q : α → Prop} (hQ : ∀ᵐ h ∂μ, Q h) :
    ∀ᵐ g ∂μ.map f, ∃ h, f h = g ∧ Q h := by
  have hf' := hf.measurable_mk
  set f' := hf.mk f with hf'def
  have hQ' : ∀ᵐ h ∂μ, Q h ∧ f h = f' h := hQ.and hf.ae_eq_mk
  obtain ⟨S, hSsub, hSm, hS0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 hQ')
  rw [Measure.map_congr hf.ae_eq_mk]
  set κ := condDistrib id f' μ with hκ
  have hcomp : (μ.map f') ⊗ₘ κ = μ.map (fun x => (f' x, x)) :=
    compProd_map_condDistrib hf'.aemeasurable aemeasurable_id
  have hT : MeasurableSet {p : β × α | p.2 ∉ S ∧ f' p.2 = p.1} :=
    (hSm.compl.preimage measurable_snd).inter
      (measurableSet_eq_fun (hf'.comp measurable_snd) measurable_fst)
  have hae : ∀ᵐ p ∂(μ.map f') ⊗ₘ κ, p.2 ∉ S ∧ f' p.2 = p.1 := by
    rw [hcomp]
    refine (ae_map_iff (hf'.aemeasurable.prodMk aemeasurable_id) hT).2 ?_
    have h1 : ∀ᵐ x ∂μ, x ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
    exact h1.mono fun x hx => ⟨hx, rfl⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd hae] with g hg
  obtain ⟨h, hhS, hhg⟩ := hg.exists
  have hh : Q h ∧ f h = f' h := by
    by_contra hc
    exact hhS (hSsub hc)
  exact ⟨h, hh.2.trans hhg, hh.1⟩

/-- The unit disk carries proper data with zero mean. -/
theorem properData_dWin : properData dWin (fun _ => 0) := by
  have hpt : points dWin = Metric.ball (0 : ℂ) 1 := points_win_ball 0 1
  have h0 : (0 : ℂ) ∈ points dWin := by rw [hpt]; exact Metric.mem_ball_self one_pos
  have hdisj : Disjoint (points dWin) (Metric.ball (3 : ℂ) 1) := by
    rw [hpt]
    refine Metric.ball_disjoint_ball ?_
    rw [dist_zero_left]
    norm_num
  refine ⟨⟨⟨0, h0⟩, N22_1.zbAdmissible_of_disjoint_ball one_pos hdisj⟩, ?_, h0, ?_,
    fun x _ => InnerProductSpace.harmonicAt_const 0⟩
  · rw [hpt]
    exact (convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.2 one_pos)
  · intro h
    have h3 : (3 : ℂ) ∈ points dWin := by rw [h]; exact mem_univ _
    rw [hpt, mem_ball_zero_iff] at h3
    norm_num at h3

theorem restrictField_twice {U M A : Window} (hAM : A ≤ M) (hMU : M ≤ U) (h : Fld U) :
    restrictField A (restrictField M h) = restrictField A h := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [N4_7.restrictField_apply hAM, N4_7.restrictField_apply hMU,
    N4_7.restrictField_apply (hAM.trans hMU)]
  have h1 : asTest U (asTest M φ) = asTest U φ := by
    rw [N2_3R.asTest_eq hAM, N2_3R.asTest_eq (hAM.trans hMU), N2_3R.asTest_eq hMU]
    refine DFunLike.ext _ _ fun z => ?_
    simp [N2_3R.incl, TestFunction.monoCLM_apply, hAM, hMU, hAM.trans hMU]
  rw [h1]

/-- The carried statement reads the ray only through its chart and trace at the cut. -/
theorem carried_congr {k : ℝ} {R : Test} {e e' : PlaneRay} {s : ℝ} (o : Opening) (N : Nest)
    (hinv : e.inv s = e'.inv s) (htr : e.trace s = e'.trace s) :
    Carried k R e s o N = Carried k R e' s o N := by
  have hj : e.j s = e'.j s := by unfold PlaneRay.j; rw [hinv]
  have hext : e.exterior s = e'.exterior s := by
    unfold PlaneRay.exterior PlaneRay.domain; rw [htr]
  have hjc : e.jCoord s = e'.jCoord s := by unfold PlaneRay.jCoord; rw [hj]
  have hlog : e.extLog s = e'.extLog s := by
    funext f; unfold PlaneRay.extLog; rw [hext]
  have hF : physF e s o = physF e' s o := by unfold physF; rw [hinv]
  have hI : physInv e s o = physInv e' s o := by funext z; unfold physInv; rw [hjc]
  have hP : N25_6.exteriorPhase e s = N25_6.exteriorPhase e' s := by
    funext z; unfold N25_6.exteriorPhase; rw [hjc, hlog]
  have hT : physTheta e s o N = physTheta e' s o N := by
    funext w; unfold physTheta; rw [hP, hF]
  funext A g
  unfold Carried
  rw [hF, hI, hT]

/-- **`plainLight` of node 27.5.** -/
theorem plainLight {k : ℝ} {R : Test} (hk : flowing k) (hr : Sites k R)
    (hz : ZeroLight k R) (ht : Travel k R) : PlainLight k R := by
  intro N hN
  set p : Seed := Seed.flow k 0 0 with hpdef
  set U : Window := dWin with hUdef
  have hU : properData U (fun _ => 0) := properData_dWin
  have hDU : Disk U := disk_win_ball 0 one_pos
  have h0U : (0 : ℂ) ∈ points U := hU.2.2.1
  have hp : p.good := N25_6.ordinary_seed_good hk
  have h22 := N25_1.n22_1_hyp
  have hpq : p.q = k := rfl
  have hρ : -2 < p.ρ := by
    have h : p.ρ = 2 - k := by simp [hpdef, Seed.flow]
    rw [h]; linarith [hk.2]
  have hEx : Exhausts U (exhauster U) := N27_1.exhausts_exhauster h22 hp hU
  have hMax := N27_1.maximal_spec h22 hp hU
  set Pm := maximal p U (fun _ => 0) with hPm
  haveI : IsProbabilityMeasure Pm := hMax.1
  have hPres : ∀ i, ExitPrescription p (fun _ => 0) (exhauster U i)
      (exitJoint p (fun _ => 0) (exhauster U i) U) :=
    fun i => N27_1.exitJoint_spec h22 hp hU (hEx.1 i).1
  have hl : ∀ i, HasLawOn Pm (fun y => (y.1 i, y.2))
      (exitJoint p (fun _ => 0) (exhauster U i) U) :=
    N27_1.hasLawOn_maximal h22 hp hU
  have hC : ∀ᵐ y ∂Pm, Ray.consistent (exhauster U) y.1 := hMax.2.1
  have hfacts : ∀ᵐ y ∂Pm, ∀ i, y.1 i ∈ N20_0.planeCont ∧ (y.1 i).stoppedAt (exhauster U i) ∧
      (y.1 i).admissibleTo (Ray.endTime U y.1 i) := by
    rw [ae_all_iff]
    intro i
    have h2 : ∀ᵐ z ∂Pm.map (fun y => (y.1 i, y.2)),
        z.1.stoppedAt (exhauster U i) ∧ z.1.admissibleTo (z.1.exitTime (exhauster U i)) := by
      rw [(hl i).2]
      exact (hPres i).2.1.mono fun z hz => ⟨hz.1, hz.2.1⟩
    filter_upwards [ae_of_ae_map (hl i).1 h2] with y hy
    exact ⟨N22_1.continuous_stopped_plane hy.1 hy.2, hy.1, hy.2⟩
  have hgen : ∀ᵐ y ∂Pm, ∀ i, ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
      y.1 i = e.exitRay (exhauster U i) := by
    rw [ae_all_iff]
    intro i
    have hrep := N27_3.candidateRep_exit hp hU (hEx.1 i).1
    have h2 := N27_1.RayMarginal.ae_marginal_generated hp hrep
    rw [← (hl i).2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hl i).1]
      at h2
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable (hl i).1) h2
  have hReg : ∀ᵐ y ∂Pm, RayReg U y.1 := (ae_rayReg_maximal hk hU).2
  have hZero := hz U hDU h0U
  have hCont : ∀ᵐ y ∂Pm, ∀ i, y.1 i ∈ N20_0.planeCont := hfacts.mono fun y h i => (h i).1
  have hAd : ∀ᵐ y ∂Pm, ∀ i, (y.1 i).admissibleTo (Ray.endTime U y.1 i) :=
    hfacts.mono fun y h i => (h i).2.2
  have hsep := N25_6.maximal_rational_separated p hp hU hEx hMax
  -- a rational time strictly before the first exit
  obtain ⟨s, hsne⟩ : ∃ s : ℚ, Pm {y | (s : ℝ) < Ray.endTime U y.1 0} ≠ 0 := by
    by_contra hc
    push_neg at hc
    have h1 : Pm (⋃ s : ℚ, {y : MaxPair U | (s : ℝ) < Ray.endTime U y.1 0}) = 0 :=
      measure_iUnion_null hc
    have h2 : (⋃ s : ℚ, {y : MaxPair U | (s : ℝ) < Ray.endTime U y.1 0}) = univ := by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨s, hs⟩ := exists_rat_lt (Ray.endTime U y.1 0)
      exact mem_iUnion.2 ⟨s, hs⟩
    rw [h2, measure_univ] at h1
    exact one_ne_zero h1
  -- the cut at level zero and the independent future
  set Rc : MaxPair U → ℝ × PlaneRay := fun y => N25_6.levelCut U s 0 y.1 with hRdef
  set B := N25_6.beforeLevel (exhauster U 0) with hBdef
  have hBm : MeasurableSet B := N25_6.measurableSet_beforeLevel _
  obtain ⟨K, hKm, hK, htest⟩ := N25_6.maximal_cut_tests hp hU (N25_6.interior_complete hk.1)
    hEx hMax hPres hAd hCont 0 s
  haveI := hKm
  have hRm : AEMeasurable Rc Pm := hK.1
  have hcut : ∀ᵐ y ∂Pm, Rc y ∈ B ↔ (s : ℝ) < Ray.endTime U y.1 0 := by
    filter_upwards [hC, hfacts] with y hCy hfy
    exact (N25_6.levelCut_common hEx hCy (fun i => (hfy i).2.2) (fun i => (hfy i).1) le_rfl
      (s : ℝ)).1
  have hRcont : ∀ᵐ y ∂Pm, (Rc y).2 ∈ N20_0.planeCont :=
    hfacts.mono fun y h => CodedAE.cont_absolute (h 0).1 _
  have hqcont : ∀ᵐ q ∂Pm.map Rc, q.2 ∈ N20_0.planeCont :=
    (ae_map_iff hRm (N20_0.measurableSet_planeCont.preimage measurable_snd)).2 hRcont
  have hExact : ∀ᵐ q ∂Pm.map Rc, ∀ᵐ y ∂K q, Rc y = q := by
    have hCode := N25_6.given_concentrated_code hK N25_6.measurable_historyCode
    filter_upwards [hqcont, hCode, N25_6.given_full_ae hK hRcont] with q hq hC' hRc
    filter_upwards [hC', hRc] with y hy hrc
    have hh := congrArg N25_6.historyDecode hy
    rwa [N25_6.historyDecode_code hrc, N25_6.historyDecode_code hq] at hh
  have htest' : ∀ᵐ q ∂Pm.map Rc, q ∈ B → ∀ i : ℕ,
      N25_6.cutTested p (exhauster U (0 + i)) q ((K q).map (N25_6.maxLevelRead (0 + i))) := by
    refine (ae_restrict_iff' hBm).1 ?_
    rw [Measure.restrict_map_of_aemeasurable hRm hBm]
    exact htest
  have hfq := N25_6.given_full_ae hK
    (hfacts.and (hgen.and (hC.and (hReg.and (hZero.and hsep)))))
  have hBpos : (Pm.map Rc) B ≠ 0 := by
    rw [Measure.map_apply_of_aemeasurable hRm hBm]
    intro h0
    refine hsne (le_antisymm ?_ zero_le)
    rw [← h0]
    refine measure_mono_ae ?_
    filter_upwards [hcut] with y hy h
    exact hy.2 h
  haveI : NeZero ((Pm.map Rc).restrict B) := ⟨fun h => hBpos (Measure.restrict_eq_zero.1 h)⟩
  obtain ⟨q, hqB, hqt, hqE, hqc, hqf⟩ : ∃ q, q ∈ B ∧
      (q ∈ B → ∀ i : ℕ, N25_6.cutTested p (exhauster U (0 + i)) q
        ((K q).map (N25_6.maxLevelRead (0 + i)))) ∧
      (∀ᵐ y ∂K q, Rc y = q) ∧ q.2 ∈ N20_0.planeCont ∧ _ :=
    ((ae_restrict_mem hBm).and (ae_restrict_of_ae
      (htest'.and (hExact.and (hqcont.and hfq))))).exists
  -- the facts of one future over the chosen past
  have hwit : ∀ x : MaxPair U, Rc x = q → (∀ i, x.1 i ∈ N20_0.planeCont ∧
        (x.1 i).stoppedAt (exhauster U i) ∧ (x.1 i).admissibleTo (Ray.endTime U x.1 i)) →
      (∀ i, ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧ x.1 i = e.exitRay (exhauster U i)) →
      Ray.consistent (exhauster U) x.1 →
      (s : ℝ) < Ray.endTime U x.1 0 ∧ q = ((s : ℝ), (x.1 0).absolute s) ∧
      ∃ e0 : PlaneRay, e0.generated ∧ x.1 0 = e0.absolute (e0.exitTime (exhauster U 0)) ∧
        Ray.endTime U x.1 0 = e0.exitTime (exhauster U 0) ∧
        (x.1 0).absolute s = e0.absolute s := by
    intro x hxq hfx hgx hCx
    have hsT : (s : ℝ) < Ray.endTime U x.1 0 :=
      (N25_6.levelCut_common hEx hCx (fun i => (hfx i).2.2) (fun i => (hfx i).1) le_rfl
        (s : ℝ)).1.1 (by
          show Rc x ∈ B
          rw [hxq]; exact hqB)
    have hq : q = ((s : ℝ), (x.1 0).absolute s) := by
      rw [← hxq]
      show N25_6.levelCut U s 0 x.1 = _
      unfold N25_6.levelCut
      simp only [min_eq_left hsT.le]
    obtain ⟨e0, hg, -, he⟩ := hgx 0
    have hT : Ray.endTime U x.1 0 = e0.exitTime (exhauster U 0) := by
      show (x.1 0).exitTime (exhauster U 0) = _
      rw [he]
      exact ExitChainAE.exitTime_exitRay hg (hEx.1 0).1.1
        ((hEx.1 0).1.2.2.1.isBounded.subset subset_closure)
    refine ⟨hsT, hq, e0, hg, he, hT, ?_⟩
    rw [he]
    show (e0.absolute (e0.exitTime (exhauster U 0))).absolute s = _
    rw [N22_1.absolute_absolute, min_eq_right (hsT.le.trans_eq hT)]
  -- the past
  obtain ⟨x0, hx0q, hx0f, hx0g, hx0C, -, -, hx0s⟩ :=
    (hqE.and hqf).exists.imp fun x h => (⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ :
      Rc x = q ∧ _ ∧ _ ∧ _ ∧ _)
  obtain ⟨hsT0, hq0, e1, hg1, he1, hT1, habs1⟩ := hwit x0 hx0q hx0f hx0g hx0C
  set e : PlaneRay := q.2 with hedef
  have hq1 : q.1 = (s : ℝ) := by rw [hq0]
  have heq : e = e1.absolute s := by
    rw [hedef, hq0]; exact habs1
  have hsT1 : (s : ℝ) ≤ e1.exitTime (exhauster U 0) := (hsT0.trans_eq hT1).le
  have hslt : (s : ℝ) < e1.exitTime (exhauster U 0) := hsT0.trans_eq hT1
  have hfrec : reciprocalDisk (e.trace s) s (e.inv s) := by
    rw [heq, N27_1.StopAgree.trace_absolute le_rfl, N27_1.StopAgree.inv_absolute le_rfl]
    exact ((hg1 (s : ℝ)).2.2.2 s le_rfl).2.1.1
  have hXs : e.X s ∈ Ioo 0 fullTurn := by
    have h := hx0s s ⟨0, hsT0.le⟩
    have h1 : Ray.atClock U x0.1 s = (x0.1 0).absolute s := by
      unfold Ray.atClock
      have h2 : sInf {n | (s : ℝ) ≤ Ray.endTime U x0.1 n} = 0 :=
        Nat.sInf_eq_zero.2 (Or.inl hsT0.le)
      rw [h2]
    rw [h1] at h
    have h3 : e = (x0.1 0).absolute s := by rw [heq, habs1]
    rw [h3]; exact h
  obtain ⟨o0, ho0a, ho0v, ho0u, -⟩ := N25_6.separated_opening_choice hk hXs
  have hw : ∀ i, cis (o0.a.v i) ≠ cis o0.a.w := by
    rw [ho0a]
    intro i hc
    obtain rfl : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hgap : (e.lifted p.ρ s).v ⟨0, Nat.one_pos⟩ - (e.lifted p.ρ s).w = -e.X s := by
      change -(e.U s + e.X s) - (-e.U s) = _
      ring
    unfold cis at hc
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
    have hn' : (e.lifted p.ρ s).v ⟨0, Nat.one_pos⟩ - (e.lifted p.ρ s).w = n * (2 * π) := by
      have h := congrArg Complex.im hn
      simp at h
      exact sub_eq_of_eq_add' h
    rw [hgap] at hn'
    have hπ := Real.pi_pos
    have h1 : (n : ℝ) < 0 := by
      have h2 : (n : ℝ) * (2 * π) < 0 * (2 * π) := by
        rw [← hn', zero_mul]
        linarith [hXs.1]
      exact lt_of_mul_lt_mul_right h2 (by positivity)
    have h4 : (-1 : ℝ) < n := by
      have h5 : (-1 : ℝ) * (2 * π) < (n : ℝ) * (2 * π) := by
        have h3 : e.X s < 2 * π := hXs.2
        rw [← hn']
        linarith
      exact lt_of_mul_lt_mul_right h5 (by positivity)
    have h6 : n < 0 := by exact_mod_cast h1
    have h7 : (-1 : ℤ) < n := by exact_mod_cast h4
    omega
  -- shrink the opening until it fits inside the first window
  have hV0 : (0 : ℂ) ∈ points (exhauster U 0) := (hEx.1 0).1.1
  have hVb : Bornology.IsBounded (points (exhauster U 0)) :=
    (hEx.1 0).1.2.2.1.isBounded.subset subset_closure
  set S : Set ℂ := {v | ‖v‖ ≤ 1 → localCoord (e.inv s) v ∈ points (exhauster U 0)} with hSdef
  have hS : S ∈ 𝓝 (cis o0.a.w) := by
    have hstep : e1.step s 0 := by
      have h1 : (s : ℝ) ≤ s + ((0 : ℝ≥0) : ℝ) + 1 := by simp
      obtain ⟨-, -, -, h2⟩ := (hg1 ((s : ℝ) + ((0 : ℝ≥0) : ℝ) + 1)).2.2.2 s h1
      exact h2 0 (by simp)
    have hw0 : o0.a.w = (e1.lifted p.ρ s).w := by
      rw [ho0a, heq, N27_1.ExitChainStep.lifted_absolute le_rfl]
    have htip : (e1.inward s).tip 0 = cis o0.a.w := by
      rw [hw0]; exact N27_1.CapExit.inward_tip_zero hg1 s p.ρ
    have hinv1 : e.inv s = e1.inv s := by
      rw [heq, N27_1.StopAgree.inv_absolute le_rfl]
    have hval : e.inv s (pt (cis o0.a.w)) = pt (e1.η s) := by
      rw [hinv1, ← htip]
      have h := hstep.2.1
      rw [NNReal.coe_zero, add_zero] at h
      exact h
    have hcl : ∀ w : ℂ, ‖w‖ ≤ 1 → pt w ∈ closure (disc : Set Sph) := by
      intro w hw'
      have h1 : w ∈ closure D := by
        rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]
        simpa using hw'
      exact map_mem_closure OnePoint.continuous_coe h1 fun z hz' => ⟨z, hz', rfl⟩
    have hv0 : ‖cis o0.a.w‖ ≤ 1 := by
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I]
    have h1 : ContinuousWithinAt (fun v => e.inv s (pt v)) {v : ℂ | ‖v‖ ≤ 1}
        (cis o0.a.w) := by
      have h2 := hfrec.1.2 _ (hcl _ hv0)
      exact h2.comp (f := pt) OnePoint.continuous_coe.continuousWithinAt fun w hw' => hcl w hw'
    have h2 : ContinuousAt value (e.inv s (pt (cis o0.a.w))) := by
      rw [hval]
      show ContinuousAt value ((e1.η s : ℂ) : OnePoint ℂ)
      rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff]
      exact continuousAt_id
    have h3 : ContinuousWithinAt (fun v => localCoord (e.inv s) v) {v : ℂ | ‖v‖ ≤ 1}
        (cis o0.a.w) := ContinuousAt.comp_continuousWithinAt
      (f := fun v => e.inv s (pt v)) h2 h1
    have h4 : localCoord (e.inv s) (cis o0.a.w) = e1.η s := by
      show value (e.inv s (pt (cis o0.a.w))) = _
      rw [hval]
      rfl
    have h5 := h3 ((exhauster U 0).isOpen.mem_nhds (show localCoord (e.inv s) (cis o0.a.w) ∈
      points (exhauster U 0) by
        rw [h4]
        exact N27_1.ExitChainStep.eta_mem_of_lt_exitTime hg1 hV0 hslt))
    exact mem_nhdsWithin_iff_eventually.1 h5
  obtain ⟨c, hc0, hov, hou, huse, hmapsS, hno⟩ := exists_good_scale ho0v ho0u hw hN hS
  set o : Opening := scaleO o0 c with hodef
  have hoa : o.a = e.lifted p.ρ s := ho0a
  have hz0 : 0 < o.z.im := by
    have h1 : 0 < o.R := huse.1.2.1
    have h2 : 8 * o.R < o.z.im := huse.1.2.2.1
    linarith
  have hzN : o.z ∉ closure (points N.inner.inside) := fun h => huse.2.2
    (closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2)) h)
  have hmaps : MapsTo (localCoord (e.inv s) ∘ o.f) (closure (points N.outer.inside))
      (points (exhauster U 0)) := by
    intro w hwm
    refine hmapsS hwm ?_
    refine N27_1.OpeningLift.norm_f_le_one o hz0 ?_
    have h1 : closure (points N.outer.inside) ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z hz' => by
          have h2 : z ∈ points hWin := N4_1.inside_le_hWin hN.2.2.1 hz'
          have h3 : 0 < z.im := h2
          exact h3.le)
        (isClosed_le continuous_const Complex.continuous_im)
    exact h1 hwm
  -- the opening is matched with the bare launch
  have hready : o.word.ready := N27_1.OpeningWord.word_ready_lifted o hov hz0 hρ hoa
  have hmatch : o.model.matchesOn N k (N4_6.idLaunch .bare) :=
    N27_1.model_matches_bare hN k hready.1 hno
  have hB : (N4_6.idLaunch .bare).valid N := N4_6.idLaunch_valid hN N4_6.ready_bare
  have hequiv := (N27_1.launch41_of hk.1 N o.model (N4_6.idLaunch .bare) hN
    (N27_1.model_valid hN hready) hB hmatch).1
  -- the tested law of the opening over the chosen past
  have hsub : points (exhauster U 0) ⊆ points (exhauster U 1) :=
    subset_closure.trans (hEx.1 0).2.2
  have htst := hqt hqB 1 o N (by rw [hq1]; exact hoa) huse hou
    (by rw [hq1]; exact hmaps.mono_right hsub)
  set P := K q with hPdef
  have hfut : ∀ᵐ x ∂P, Rc x = q ∧ _ := hqE.and hqf
  have hstep : ∀ᵐ x ∂P, (x.1 1).stoppedAt (exhauster U 1) ∧
      (s : ℝ) ≤ (x.1 1).exitTime (exhauster U 1) ∧
      (x.1 1).admissibleTo ((x.1 1).exitTime (exhauster U 1)) ∧ (x.1 1).absolute s = e := by
    filter_upwards [hfut] with x hx
    obtain ⟨hxq, hxf, hxg, hxC, -, -, -⟩ := hx
    obtain ⟨hsT, hqx, -⟩ := hwit x hxq hxf hxg hxC
    have hord := N25_6.ordered_absolute_record hEx hxC (fun i => (hxf i).2.2) (Nat.zero_le 1)
    refine ⟨(hxf 1).2.1, hsT.le.trans hord.1, (hxf 1).2.2, ?_⟩
    rw [← hord.2 s hsT.le, hedef, hqx]
  have hVU1 : exhauster U 1 ≤ U := fun z hz => (hEx.1 1).1.2.2.2 (subset_closure hz)
  have hfm := N25_6.aemeasurable_maxLevel_fromExit (p := p) (j := 1) hVU1 hfrec huse hoa
    (hmaps.mono_right hsub) (hfut.mono fun x hx => fun n => (hx.2.1 n).1) hstep
  set F : MaxPair U → Curve × Fld N.middle.inside :=
    fun x => o.fromExit N p s (N25_6.maxLevelRead 1 x) with hFdef
  have hF : AEMeasurable F P := hfm.comp_aemeasurable (N25_6.measurable_maxLevelRead 1).aemeasurable
  set J := (P.map (N25_6.maxLevelRead 1)).map (o.fromExit N p s) with hJdef
  have hJF : J = P.map F :=
    AEMeasurable.map_map_of_aemeasurable hfm (N25_6.measurable_maxLevelRead 1).aemeasurable
  have hJt : Equivalent J (o.model.experiment N k) := by
    have h := htst.1
    rw [zero_add, hq1] at h
    exact h
  have hbare : (Launch.mk Word.bare id (fun _ => 0)).experiment N k =
      (N4_6.idLaunch .bare).experiment N k := rfl
  rw [hbare]
  set bare := (N4_6.idLaunch .bare).experiment N k with hbaredef
  have hJb : J ≪ bare := hJt.1.trans hequiv.1
  have hbJ : bare ≪ J := hequiv.2.trans hJt.2
  -- what the bare launch gives
  have hsimp : ∀ᵐ y ∂bare, y.1.Simple := by
    refine (ae_map_iff (N4_1.experiment_aemeasurable hN hB hk.1)
      (N4_5I.measurableSet_simple.preimage measurable_fst)).2 ?_
    have hord := N4_6.ready_bare.1
    have hc : ∀ᵐ x ∂paired k Word.bare, x.1.Simple := by
      refine ae_of_ae_map measurable_fst.aemeasurable (p := fun c : Curve => c.Simple) ?_
      rw [N4_5ZT.paired_fst hk.1 hord]
      exact N5_2.ae_chordal_simple_ready hk N4_6.ready_bare
    filter_upwards [hc, N4_1.ae_paired_geom hk.1 hord] with x hx hg
    show ((N4_6.idLaunch .bare).segment N x.1).Simple
    rw [N4_6.segment_id hN N4_6.ready_bare hg.1 hg.2]
    have h0 : x.1.run 0 ∉ N.inner.edge.trace := by
      have h1 : x.1.run 0 = pt 0 := hg.1
      rw [h1]
      exact N27_1.CapExit.zero_not_mem_edge hN.1
    exact N4_5B.simple_part hx le_rfl
      (N27_4.firstTime_pos (N4_1.isCompact_trace _).isClosed h0)
      (N15_3G1Cut.firstTime_mem _ _).2
  have hMH : N.middle.inside ≤ hWin := N4_1.inside_le_hWin hN.2.1
  set At : ℚ × ℚ × ℚ → Window :=
    fun t => win (Metric.ball (⟨t.1, t.2.1⟩ : ℂ) (t.2.2 : ℝ)) with hAt
  have hcar : ∀ t : ℚ × ℚ × ℚ, ∀ᵐ y ∂bare, 0 < t.2.2 →
      insideCompactly (At t) N.middle.inside →
      ∃ h : Fld (At t), h = restrictField (At t) y.2 ∧ Carried k R e s o N (At t) h := by
    intro t
    by_cases ht0 : 0 < t.2.2 ∧ insideCompactly (At t) N.middle.inside
    swap
    · exact Eventually.of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ ht0
    obtain ⟨ht0, htin⟩ := ht0
    set c0 : ℂ := ⟨t.1, t.2.1⟩ with hc0'
    set r0 : ℝ := (t.2.2 : ℝ) with hr0
    have hr0p : 0 < r0 := by rw [hr0]; exact_mod_cast ht0
    have hpA : points (At t) = Metric.ball c0 r0 := points_win_ball c0 r0
    have hclA : closure (points (At t)) = Metric.closedBall c0 r0 := by
      rw [hpA, closure_ball c0 hr0p.ne']
    have hcb : Metric.closedBall c0 r0 ⊆ points N.middle.inside := hclA ▸ htin.2
    obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall c0 r0).exists_cthickening_subset_open
      N.middle.inside.isOpen hcb
    rw [cthickening_closedBall hδ.le hr0p.le] at hδs
    set W : Window := win (Metric.ball c0 (δ + r0)) with hWdef
    have hpW : points W = Metric.ball c0 (δ + r0) := points_win_ball _ _
    have hAW : insideCompactly (At t) W :=
      insideCompactly_ball c0 (by
        rw [hpW]
        exact Metric.closedBall_subset_ball (by linarith))
    have hWM : points W ⊆ points N.middle.inside := by
      rw [hpW]; exact Metric.ball_subset_closedBall.trans hδs
    have hWH : W ≤ hWin := fun z hz => hMH (hWM hz)
    have hAM : At t ≤ N.middle.inside := fun z hz => htin.2 (subset_closure hz)
    have hAH : At t ≤ hWin := hAM.trans hMH
    have hAWle : At t ≤ W := fun z hz => hAW.2 (subset_closure hz)
    have hcar0 := carried_ae (R := R) ht hfrec hz0 hN huse (disk_win_ball c0 hr0p)
      (disk_win_ball c0 (show 0 < δ + r0 by linarith)) (A := At t) (W := W)
      (fun z hz => htin.2 (subset_closure hz)) hAW
    have hGW : LQGMetric.ZBAdmissible W :=
      InteractingSLE.GFF.zbAdmissible_mono hWH N37_3.hWin_adm
    have hPW : IsProbabilityMeasure (gffLaw W fun _ => 0) :=
      N25_2.isProbabilityMeasure_gffLaw hGW locallyIntegrableOn_zero
    have hmeas : AEMeasurable (restrictField (U := W) (At t)) (gffLaw W fun _ => 0) :=
      (N2_3R.measurable_restrictField hAWle).aemeasurable
    have h1 := ae_exists_preimage hmeas hcar0
    have hequ := N25_2.proper_equiv_ref (U := hWin) (W := W) (V := At t) N37_3.hWin_adm
      (N37_3A.harmonic_mean Word.bare k) hWH htin.1 (hclA.trans_subset (by
        rw [hpW]; exact Metric.closedBall_subset_ball (by linarith)))
      ⟨c0, by rw [hpW]; exact Metric.mem_ball_self (by linarith)⟩
    set ν := (gffLaw W fun _ => 0).map (restrictField (U := W) (At t)) with hν
    set bad : Set (Fld (At t)) := {g | ¬ ∃ h : Fld W, restrictField (At t) h = g ∧
      Carried k R e s o N (At t) (restrictField (At t) h)} with hbad
    have hbad0 : ν bad = 0 := ae_iff.1 h1
    set T : Set (Fld (At t)) := (toMeasurable ν bad)ᶜ with hT
    have hTm : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
    have hTν : ∀ᵐ g ∂ν, g ∈ T :=
      measure_eq_zero_iff_ae_notMem.1 (by rw [measure_toMeasurable]; exact hbad0)
    have hTH : ∀ᵐ g ∂(gffLaw hWin (Word.bare.mean k)).map (restrictField (U := hWin) (At t)),
        g ∈ T := hequ.1.ae_le hTν
    have hmH : AEMeasurable (restrictField (U := hWin) (At t))
        (gffLaw hWin (Word.bare.mean k)) := (N2_3R.measurable_restrictField hAH).aemeasurable
    have hTh : ∀ᵐ h ∂gffLaw hWin (Word.bare.mean k), restrictField (At t) h ∈ T :=
      ae_of_ae_map hmH hTH
    have hTx : ∀ᵐ x ∂paired k Word.bare, restrictField (At t) x.2 ∈ T := by
      refine ae_of_ae_map measurable_snd.aemeasurable
        (p := fun h : HField => restrictField (At t) h ∈ T) ?_
      rw [N37_3.paired_snd hk.1 N4_6.ready_bare.1]
      exact hTh
    have hTy : ∀ᵐ y ∂bare, restrictField (At t) y.2 ∈ T := by
      refine (ae_map_iff (N4_1.experiment_aemeasurable hN hB hk.1)
        (hTm.preimage ((N2_3R.measurable_restrictField hAM).comp measurable_snd))).2 ?_
      filter_upwards [hTx] with x hx
      show restrictField (At t) ((N4_6.idLaunch .bare).localField N k x.2) ∈ T
      rw [N4_6.localField_id hN k, restrictField_twice hAM hMH]
      exact hx
    filter_upwards [hTy] with y hy _ _
    have h2 : restrictField (At t) y.2 ∉ bad := fun h => hy (subset_toMeasurable _ _ h)
    obtain ⟨h, hh1, hh2⟩ := not_not.1 h2
    exact ⟨_, rfl, hh1 ▸ hh2⟩
  have hall : ∀ᵐ y ∂bare, y.1.Simple ∧ ∀ t : ℚ × ℚ × ℚ, 0 < t.2.2 →
      insideCompactly (At t) N.middle.inside →
      ∃ h : Fld (At t), h = restrictField (At t) y.2 ∧ Carried k R e s o N (At t) h :=
    hsimp.and (ae_all_iff.2 hcar)
  -- conclude on the tested law
  refine hbJ.ae_le ?_
  have hallJ := hJb.ae_le hall
  rw [hJF] at hallJ ⊢
  have hallP := ae_of_ae_map hF hallJ
  refine (ae_map_iff hF (measurableSet_shines hr _)).2 ?_
  filter_upwards [hfut, hallP] with x hx hax
  obtain ⟨hxq, hxf, hxg, hxC, hxR, hxZ, -⟩ := hx
  obtain ⟨hsT, hqx, e0, hg0, he0, hT0, habs0⟩ := hwit x hxq hxf hxg hxC
  have hee : e = e0.absolute s := by rw [hedef, hqx]; exact habs0
  have hsT0' : (s : ℝ) ≤ e0.exitTime (exhauster U 0) := (hsT.trans_eq hT0).le
  have hxabs : e = (x.1 0).absolute s := by rw [hee, habs0]
  have hrec0 : (x.1 0).inv s = e.inv s := by
    rw [hxabs, N27_1.StopAgree.inv_absolute le_rfl]
  have h0a : o.a = (x.1 0).lifted p.ρ s := by
    rw [hoa, hxabs, N27_1.ExitChainStep.lifted_absolute le_rfl]
  have hmapsx : MapsTo (localCoord ((x.1 0).inv s) ∘ o.f) (closure (points N.outer.inside))
      (points (exhauster U 0)) := by rw [hrec0]; exact hmaps
  have hstep1 : o.fromExit N p s ((x.1 1, x.2) : ExitPair U) =
      o.fromExit N p s ((x.1 0, x.2) : ExitPair U) :=
    N27_3.fromExit_level hEx hxC (fun i => (hxf i).2.2) (j := 0) (hxf 0).2.1 (hxg (0 + 1)) hN o p
      hz0 hzN hsT h0a hmapsx x.2
  have hinv0 : e0.inv s = e.inv s := by
    rw [hee, N27_1.StopAgree.inv_absolute le_rfl]
  have hoa0 : o.a = e0.lifted p.ρ s := by
    rw [hoa, hee, N27_1.ExitChainStep.lifted_absolute le_rfl]
  have hmaps0 : MapsTo (localCoord (e0.inv s) ∘ o.f) (closure (points N.outer.inside))
      (points (exhauster U 0)) := by rw [hinv0]; exact hmaps
  have hmapsInner : MapsTo (localCoord (e0.inv s) ∘ o.f) (closure (points N.inner.inside))
      (points (exhauster U 0)) :=
    hmaps0.mono_left (closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2)))
  have hstep2 : o.fromExit N p s ((x.1 0, x.2) : ExitPair U) =
      o.fromExit N p s ((e0, x.2) : ExitPair U) := by
    have h0e : (e0.inward s).tip 0 = cis o.a.w := by
      rw [hoa0]; exact N27_1.CapExit.inward_tip_zero hg0 s p.ρ
    have good := N27_1.MapBack.inward_good_at hg0 s
    have hmem := N27_1.CapExit.exit_mem o hz0 N hN.1 good.2.1 good.2.2 good.1 h0e hzN
    have hcl := N27_1.ExitChainStep.cap_exit_le_exitTime_of_le hg0 o hz0 N hN.1 hV0 hVb h0e
      hmapsInner hsT0'
    rw [he0]
    exact N27_1.StopAgree.fromExit_absolute (e := e0) (T := e0.exitTime (exhauster U 0)) o N p
      hsT0' hmem hcl x.2
  have hFx : F x = o.fromExit N p s ((e0, x.2) : ExitPair U) := hstep1.trans hstep2
  rw [hFx] at hax ⊢
  -- the sample along the ray from zero
  have hAU : around U 0 = U := around_zero U
  have hR0 : RayReg (around U 0) x.1 := by rw [hAU]; exact hxR
  have hE0 : Exhausts (around U 0) (exhauster (around U 0)) := by rw [hAU]; exact hEx
  have hord := N27_1.StageOrder hE0 hR0.cons hR0.cont
  have harc := N27_1.ArcSample (k := k) (θ := 0) (N27_1.ClockLog hord hE0 hR0.stage)
  set a : Passage := Passage.ray U 0 x.1 k 0 with hadef
  have hI : ∀ t ≤ e0.exitTime (exhauster U 0), t ∈ a.I := by
    intro t ht'
    refine ⟨0, ?_⟩
    rw [hAU]
    exact ht'.trans_eq hT0.symm
  have hposa : ∀ t ≤ e0.exitTime (exhauster U 0), a.pos t = e0.η t := by
    intro t ht'
    have htT : t ≤ Ray.endTime (around U 0) x.1 0 := by rw [hAU]; exact ht'.trans_eq hT0.symm
    rw [harc.2 t (hI t ht')]
    show (Ray.atClock (around U 0) x.1 t).η t + 0 = _
    rw [(N27_1.ReadLogStage (fun m => hord m) (n := 0) (t := t) htT).2, add_zero]
    show (x.1 0).η (min t t) = _
    rw [min_self, he0]
    show e0.η (min (e0.exitTime (exhauster U 0)) t) = _
    rw [min_eq_right ht']
  have hoff : a.offset = 0 := by
    show -(0 : ℝ) * _ - ((0 : ℤ) : ℝ) * _ = 0
    simp
  have hinv0' : e.inv s = e0.inv s := hinv0.symm
  have htr0 : e.trace s = e0.trace s := by
    rw [hee, N27_1.StopAgree.trace_absolute le_rfl]
  have hfinal := shines_fromExit (k := k) hk (R := R) (e := e0) hg0 (s := s) o N hN huse hoa0
    (V := exhauster U 0) hV0 hVb
    (by
      have h : physF e0 s o = physF e s o := by unfold physF; rw [hinv0]
      rw [h]; exact hmaps)
    (hsT.trans_eq hT0) (U := U)
    (subset_closure.trans (hEx.1 0).1.2.2.2) x.2 a hoff hI hposa harc.1.2.2.2.1
    (fun t ht' => (harc.1.2.2.2.2.2 t ht').2)
    hxZ hax.1
    (fun A hA hAin => by
      obtain ⟨u, v, r, hr0, hAp⟩ := hA
      have hAeq : A = At (u, v, r) := by
        refine TopologicalSpace.Opens.ext ?_
        show points A = points (At (u, v, r))
        rw [hAp]
        exact (points_win_ball _ _).symm
      subst hAeq
      obtain ⟨h, hh1, hh2⟩ := hax.2 (u, v, r) hr0 hAin
      rw [hh1] at hh2
      rw [← carried_congr (k := k) (R := R) o N hinv0' htr0]
      exact hh2)
  exact hfinal

end IGBlueprint.Lib.N27_5
