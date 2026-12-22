import IGBlueprint.Lib.N27_3_TemplateRead
import IGBlueprint.Lib.N27_3_OwnCore
import IGBlueprint.Lib.N25_6MaxCutTests
import IGBlueprint.Lib.N25_6MaxCutRead
import IGBlueprint.Lib.N25_6FiberEvents
import IGBlueprint.Lib.N25_6Clock
import IGBlueprint.Lib.N25_6PlaneFiberCode
import IGBlueprint.Lib.N25_6InteriorComplete
import IGBlueprint.Lib.N25_6ProperSeed
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N27_1ExitChainStep
import IGBlueprint.Lib.N27_1CapExit
import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1CodedAE

/-! Node 27.3, `ownTests`, proper background: the opening test of the maximal ray at an inward
stop strictly before the exit of level `j` lies in the decoder's set.

The maximal disintegration is at level `j`, the measurable read at level `j + 1`, and the result is
carried back to level `j` since both rays have the same cap read. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1

/-- The cap read of the ray of level `j + 1` is that of the ray of level `j`, at an inward stop
strictly before the exit of level `j`. -/
theorem fromExit_level {U : Window} (hEx : Exhausts U (exhauster U)) {γ : Ray}
    (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ i, (γ i).admissibleTo (Ray.endTime U γ i)) {j : ℕ}
    (hstop : (γ j).stoppedAt (exhauster U j))
    (hgen : ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
      γ (j + 1) = e.exitRay (exhauster U (j + 1)))
    {N : Nest} (hN : N.valid) (o : Opening) (p : Seed) (hz : 0 < o.z.im)
    (hzN : o.z ∉ closure (points N.inner.inside)) {s : ℝ} (hs : s < Ray.endTime U γ j)
    (h0 : o.a = (γ j).lifted p.ρ s)
    (hmaps : MapsTo (localCoord ((γ j).inv s) ∘ o.f) (closure (points N.outer.inside))
      (points (exhauster U j))) (h : Fld U) :
    o.fromExit N p s ((γ (j + 1), h) : ExitPair U) =
      o.fromExit N p s ((γ j, h) : ExitPair U) := by
  obtain ⟨e, hg, hX, he⟩ := hgen
  set Vj := exhauster U j with hVj
  set t := Ray.endTime U γ j with ht
  have hV0 : ∀ i, (0 : ℂ) ∈ points (exhauster U i) := fun i => (hEx.1 i).1.1
  have hbd : ∀ i, Bornology.IsBounded (points (exhauster U i)) := fun i =>
    (hEx.1 i).1.2.2.1.isBounded.subset subset_closure
  obtain ⟨hle, habs⟩ := N25_6.ordered_absolute_record hEx hC hAd (Nat.le_succ j)
  set T := Ray.endTime U γ (j + 1) with hT
  have hTe : T = e.exitTime (exhauster U (j + 1)) := by
    show (γ (j + 1)).exitTime (exhauster U (j + 1)) = _
    rw [he]
    exact ExitChainAE.exitTime_exitRay hg (hV0 (j + 1)) (hbd (j + 1))
  have he1 : γ (j + 1) = e.absolute T := by rw [he, hTe]; rfl
  have htself : (γ j).absolute t = γ j := hstop.2.2
  have hej : γ j = e.absolute t := by
    rw [← htself, habs t le_rfl, he1, N22_1.absolute_absolute, min_eq_right hle]
  have heta : ∀ u ≤ t, (γ j).η u = e.η u := by
    intro u hu
    rw [hej]
    show e.η (min t u) = e.η u
    rw [min_eq_right hu]
  have htV : e.exitTime Vj = t := by
    refine IsLeast.csInf_eq ⟨?_, fun u hu => ?_⟩
    · show e.η t ∉ points Vj
      rw [← heta t le_rfl]
      exact hstop.1
    · by_contra hlt
      have hlt' : u < t := lt_of_not_ge hlt
      apply hu
      rw [← heta u hlt'.le]
      exact hstop.2.1 u hlt'
  have h0e : (e.inward s).tip 0 = cis o.a.w := by
    rw [h0, hej, ExitChainStep.lifted_absolute hs.le]
    exact CapExit.inward_tip_zero hg s p.ρ
  have hinn : closure (points N.inner.inside) ⊆ closure (points N.outer.inside) :=
    closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2))
  have hmapsf : MapsTo (localCoord (e.inv s) ∘ o.f) (closure (points N.inner.inside))
      (points Vj) := by
    have h1 := hmaps.mono_left hinn
    rwa [hej, StopAgree.inv_absolute hs.le] at h1
  have hc : s + (o.exitClock N (e.inward s) : ℝ) ≤ t := by
    rw [← htV]
    exact ExitChainStep.cap_exit_le_exitTime_of_le hg o hz N hN.1 (hV0 j) (hbd j) h0e hmapsf
      (hs.le.trans_eq htV.symm)
  have good := MapBack.inward_good_at hg s
  have hmem : pt (o.inv ((e.inward s).tip (o.exitClock N (e.inward s)))) ∈ N.inner.edge.trace :=
    CapExit.exit_mem o hz N hN.1 good.2.1 good.2.2 good.1 h0e hzN
  have h1 := StopAgree.fromExit_absolute (e := e) (T := t) o N p hs.le hmem hc h
  have h2 := StopAgree.fromExit_absolute (e := e) (T := T) o N p (hs.le.trans hle) hmem
    (hc.trans hle) h
  rw [he1, hej, h1, h2]

/-- **`ownTests`, proper background.** -/
theorem own_proper {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid) {U : Window} {m : ℂ → ℝ}
    (hU : properData U m) {T' : Set (Curve × Fld N.middle.inside)} (hT' : MeasurableSet T')
    (hown : ∀ (o : Opening) (e : PlaneRay) (ρ s : ℝ)
      (J : Measure (Curve × Fld N.middle.inside)), -2 < ρ → o.a = e.lifted ρ s →
      o.usable N → (ρ = 0 ∨ baseLaunch.matchesOn N k o.model) →
      o.tested N k J → ∀ᵐ y ∂J, y ∈ T')
    (s : ℝ) (j : ℕ) (w : ℂ) (r x : ℝ) :
    ∀ᵐ y ∂maximal (Seed.flow k 0 0) U m, s < Ray.endTime U y.1 j →
      ∀ o : Opening, o = ⟨(y.1 j).lifted (Seed.flow k 0 0).ρ s, w, r, x⟩ →
      o.usable N → o.unforced →
      ((Seed.flow k 0 0).ρ = 0 ∨ baseLaunch.matchesOn N k o.model) →
      MapsTo (localCoord ((y.1 j).inv s) ∘ o.f)
        (closure (points N.outer.inside)) (points (exhauster U j)) →
      o.fromExit N (Seed.flow k 0 0) s ((y.1 j, y.2) : ExitPair U) ∈ T' := by
  set p := Seed.flow k 0 0 with hpdef
  set T : CapOpening.Template := ⟨w, r, x⟩ with hTdef
  have hp : p.good := N25_6.ordinary_seed_good hk
  have h22 := N25_1.n22_1_hyp
  have hpq : p.q = k := rfl
  have hρ : -2 < p.ρ := by
    have h : p.ρ = 2 - k := by simp [hpdef, Seed.flow]
    rw [h]; linarith [hk.2]
  have hEx : Exhausts U (exhauster U) := N27_1.exhausts_exhauster h22 hp hU
  have hMax := N27_1.maximal_spec h22 hp hU
  set Pm := maximal p U m with hPm
  haveI : IsProbabilityMeasure Pm := hMax.1
  have hPres : ∀ i, ExitPrescription p m (exhauster U i) (exitJoint p m (exhauster U i) U) :=
    fun i => N27_1.exitJoint_spec h22 hp hU (hEx.1 i).1
  have hl : ∀ i, HasLawOn Pm (fun y => (y.1 i, y.2)) (exitJoint p m (exhauster U i) U) :=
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
    have hrep := candidateRep_exit hp hU (hEx.1 i).1
    have h2 := N27_1.RayMarginal.ae_marginal_generated hp hrep
    rw [← (hl i).2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hl i).1]
      at h2
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable (hl i).1) h2
  have hop : ∀ a : PlaneRay, a ∈ N20_0.planeCont → ∀ t : ℝ,
      CapOpening.opening p.ρ T (t, a) = ⟨a.lifted p.ρ t, w, r, x⟩ := by
    intro a ha t
    change (⟨(CapOpening.opening p.ρ T (t, a)).a, w, r, x⟩ : Opening) = _
    rw [CapOpening.opening_a ha]
  by_cases hex : ∃ x' : ℝ × PlaneRay, (CapOpening.opening p.ρ T x').usable N
  swap
  · filter_upwards [hfacts] with y hy _ o ho hu
    refine absurd ⟨(s, y.1 j), ?_⟩ hex
    rw [hop _ (hy j).1, ← ho]
    exact hu
  obtain ⟨y0, hu0⟩ := hex
  have hz : 0 < w.im := by
    have h1 : 0 < r := hu0.1.2.1
    have h2 : 8 * r < w.im := hu0.1.2.2.1
    linarith
  have hzN : w ∉ closure (points N.inner.inside) := fun h => hu0.2.2
    (closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2)) h)
  obtain ⟨A, hAm, hAin, hAread⟩ := exists_template_read hp hU hEx j hN T hu0 s
  obtain ⟨c0⟩ : Nonempty (Curve × Fld N.middle.inside) := inferInstance
  set σ := cutStop (exhauster U (j + 1)) s with hσ
  have hτ : Measurable fun e : N24_5.Good => σ e.1 := measurable_cutStop _ _
  set o := CapOpening.opening p.ρ T with ho
  set G : ExitPair U → Curve × Fld N.middle.inside :=
    fun z => readOn A o N p c0 (stopData σ z) z with hGdef
  set E := exitJoint p m (exhauster U (j + 1)) U with hE
  have hcontE : ∀ᵐ z ∂E, z.1 ∈ N20_0.planeCont :=
    (hPres (j + 1)).2.1.mono fun z hz => N22_1.continuous_stopped_plane hz.1 hz.2.1
  have hsdm : Measurable (CodedAE.sdMeas σ (U := U)) := CodedAE.measurable_sdMeas hτ
  have hG : AEMeasurable G E := by
    have hΦ : AEMeasurable (fun z : ExitPair U => (stopData σ z, id z)) E :=
      hsdm.aemeasurable.congr (hcontE.mono fun z hz => CodedAE.sdMeas_eq hz)
    exact (hAread c0).comp_aemeasurable hΦ
  set G' := hG.mk G with hG'def
  have hGG : ∀ᵐ z ∂E, z.1 ∈ N20_0.planeCont ∧ G z = G' z := hcontE.and hG.ae_eq_mk
  obtain ⟨Z, hZm, hZ, hZP⟩ : ∃ Z : Set (ExitPair U), MeasurableSet Z ∧ (∀ᵐ z ∂E, z ∈ Z) ∧
      ∀ z ∈ Z, z.1 ∈ N20_0.planeCont ∧ G z = G' z := by
    refine ⟨(toMeasurable E {z | ¬(z.1 ∈ N20_0.planeCont ∧ G z = G' z)})ᶜ,
      (measurableSet_toMeasurable _ _).compl, ?_, fun z hz => ?_⟩
    · exact measure_eq_zero_iff_ae_notMem.1 (by
        rw [measure_toMeasurable]; exact ae_iff.1 hGG)
    · by_contra h
      exact hz (subset_toMeasurable _ _ h)
  set R : MaxPair U → ℝ × PlaneRay := fun y => N25_6.levelCut U s j y.1 with hRdef
  set ml : MaxPair U → ExitPair U := N25_6.maxLevelRead (j + 1) with hmldef
  have hmlm : Measurable ml := N25_6.measurable_maxLevelRead _
  set B := N25_6.beforeLevel (exhauster U j) with hBdef
  have hBm : MeasurableSet B := N25_6.measurableSet_beforeLevel _
  have hCont : ∀ᵐ y ∂Pm, ∀ i, y.1 i ∈ N20_0.planeCont := hfacts.mono fun y h i => (h i).1
  have hAd : ∀ᵐ y ∂Pm, ∀ i, (y.1 i).admissibleTo (Ray.endTime U y.1 i) :=
    hfacts.mono fun y h i => (h i).2.2
  have hcut := N25_6.maximal_cut_tests hp hU (N25_6.interior_complete hk.1) hEx hMax hPres hAd
    hCont j s
  obtain ⟨K, hKm, hK, htest⟩ := hcut
  haveI := hKm
  have hRm : AEMeasurable R Pm := hK.1
  have hread : ∀ᵐ y ∂Pm, R y ∈ B →
      R y = (s, (y.1 j).absolute s) ∧ stopData σ (ml y) = R y ∧ RadCap.Reg (R y) := by
    filter_upwards [hC, hfacts, hgen] with y hCy hfy hgy hyB
    have hsT : s < Ray.endTime U y.1 j :=
      (N25_6.levelCut_common hEx hCy (fun i => (hfy i).2.2) (fun i => (hfy i).1) le_rfl s).1.1 hyB
    have h2 := (N25_6.levelCut_common hEx hCy (fun i => (hfy i).2.2) (fun i => (hfy i).1)
      (Nat.le_succ j) s).2 hsT
    have hR : R y = (s, (y.1 j).absolute s) := by
      show N25_6.levelCut U s j y.1 = _
      unfold N25_6.levelCut
      simp only [min_eq_left hsT.le]
    have h3 : N25_6.levelCut U s (j + 1) y.1 = (s, (y.1 j).absolute s) := h2.trans hR
    have hmin : min s (Ray.endTime U y.1 (j + 1)) = s := congrArg Prod.fst h3
    have habs : (y.1 (j + 1)).absolute s = (y.1 j).absolute s := by
      have h4 := congrArg Prod.snd h3
      change (y.1 (j + 1)).absolute (min s (Ray.endTime U y.1 (j + 1))) = _ at h4
      rwa [hmin] at h4
    have hσs : σ (y.1 (j + 1)) = s := by
      obtain ⟨e, hg, hX, he⟩ := hgy (j + 1)
      have hex := exitSet_exitRay hg (hEx.1 (j + 1)).1.1
        ((hEx.1 (j + 1)).1.2.2.1.isBounded.subset subset_closure)
      rw [← he] at hex
      rw [hσ, cutStop_eq_min hex.1 hex.2]
      exact hmin
    refine ⟨hR, ?_, ?_⟩
    · show (σ (y.1 (j + 1)), (y.1 (j + 1)).absolute (σ (y.1 (j + 1)))) = R y
      rw [hσs, habs, hR]
    · obtain ⟨e, hg, hX, he⟩ := hgy j
      have hT : Ray.endTime U y.1 j = e.exitTime (exhauster U j) := by
        show (y.1 j).exitTime (exhauster U j) = _
        rw [he]
        exact ExitChainAE.exitTime_exitRay hg (hEx.1 j).1.1
          ((hEx.1 j).1.2.2.1.isBounded.subset subset_closure)
      refine ⟨e, hg, RadStop.good_cont (RadCap.good_of_generated hg hX), ?_⟩
      rw [hR]
      show (y.1 j).absolute s = e.absolute s
      rw [he]
      show (e.absolute (e.exitTime (exhauster U j))).absolute s = _
      rw [N22_1.absolute_absolute, min_eq_right (hsT.le.trans_eq hT)]
  have hRcont : ∀ᵐ y ∂Pm, (R y).2 ∈ N20_0.planeCont :=
    hfacts.mono fun y h => CodedAE.cont_absolute (h j).1 _
  have hqcont : ∀ᵐ q ∂Pm.map R, q.2 ∈ N20_0.planeCont :=
    (ae_map_iff hRm (N20_0.measurableSet_planeCont.preimage measurable_snd)).2 hRcont
  have hExact : ∀ᵐ q ∂Pm.map R, ∀ᵐ y ∂K q, R y = q := by
    have hCode := N25_6.given_concentrated_code hK N25_6.measurable_historyCode
    filter_upwards [hqcont, hCode, N25_6.given_full_ae hK hRcont] with q hq hC' hRc
    filter_upwards [hC', hRc] with y hy hrc
    have hh := congrArg N25_6.historyDecode hy
    rwa [N25_6.historyDecode_code hrc, N25_6.historyDecode_code hq] at hh
  have hfull : ∀ᵐ y ∂Pm, ml y ∈ Z ∧
      (R y ∈ B → stopData σ (ml y) = R y ∧ RadCap.Reg (R y)) := by
    have h1 : ∀ᵐ y ∂Pm, ml y ∈ Z :=
      ae_of_ae_map (hl (j + 1)).1 (by rw [(hl (j + 1)).2]; exact hZ)
    filter_upwards [h1, hread] with y hy h2
    exact ⟨hy, fun h => ⟨(h2 h).2.1, (h2 h).2.2⟩⟩
  have htest' : ∀ᵐ q ∂Pm.map R, q ∈ B → ∀ i : ℕ,
      N25_6.cutTested p (exhauster U (j + i)) q ((K q).map (N25_6.maxLevelRead (j + i))) := by
    refine (ae_restrict_iff' hBm).1 ?_
    rw [Measure.restrict_map_of_aemeasurable hRm hBm]
    exact htest
  set bad : Set (MaxPair U) := {y | G' (ml y) ∉ T'} with hbad
  have hbadm : MeasurableSet bad := ((hG.measurable_mk.comp hmlm) hT').compl
  set cond : ℝ × PlaneRay → Prop := fun q =>
    (o q).usable N ∧ (o q).unforced ∧ (p.ρ = 0 ∨ baseLaunch.matchesOn N k (o q).model) ∧
      MapsTo (localCoord (q.2.inv q.1) ∘ (o q).f) (closure (points N.outer.inside))
        (points (exhauster U j)) with hcond
  have hKq : ∀ᵐ q ∂Pm.map R, q ∈ B → cond q → K q bad = 0 := by
    filter_upwards [htest', N25_6.given_full_ae hK hfull, hExact, hqcont]
      with q hq hfq hex hqc hqB hcq
    have hoq : o q = ⟨q.2.lifted p.ρ q.1, w, r, x⟩ := hop _ hqc _
    obtain ⟨y, hy1, hy2⟩ := (hfq.and hex).exists
    have hReg : RadCap.Reg q := by
      have := (hy1.2 (by rw [hy2]; exact hqB)).2
      rwa [hy2] at this
    have hqA : q ∈ A := hAin q hReg hcq.2.2.2
    have hsub : points (exhauster U j) ⊆ points (exhauster U (j + 1)) :=
      subset_closure.trans (hEx.1 j).2.2
    have htst := hq hqB 1 (o q) N (by rw [hoq]) hcq.1 hcq.2.1 (hcq.2.2.2.mono_right hsub)
    set μq := (K q).map (N25_6.maxLevelRead (U := U) (j + 1)) with hμq
    have : IsProbabilityMeasure μq :=
      (Measure.isProbabilityMeasure_map_iff hmlm.aemeasurable).2 inferInstance
    have hZq : ∀ᵐ z ∂μq, N25_6.historyCode (CodedAE.sdMeas σ z).1 = N25_6.historyCode q ∧
        z ∈ Z := by
      have hmset : MeasurableSet {z : ExitPair U |
          N25_6.historyCode (CodedAE.sdMeas σ z).1 = N25_6.historyCode q ∧ z ∈ Z} :=
        ((N25_6.measurable_historyCode.comp (measurable_fst.comp hsdm))
          (measurableSet_singleton _)).inter hZm
      refine (ae_map_iff hmlm.aemeasurable hmset).2 ?_
      filter_upwards [hfq, hex] with y hy hRy
      have hy' := (hy.2 (by rw [hRy]; exact hqB)).1
      refine ⟨?_, hy.1⟩
      rw [CodedAE.sdMeas_eq (hZP _ hy.1).1]
      show N25_6.historyCode (stopData σ (ml y)) = _
      rw [hy', hRy]
    have hgG : ∀ᵐ z ∂μq, (o q).fromExit N p q.1 z = G' z := by
      refine hZq.mono fun z hz' => ?_
      obtain ⟨hcode, hzZ⟩ := hz'
      have hzc := hZP z hzZ
      have hsd : stopData σ z = q := by
        rw [CodedAE.sdMeas_eq hzc.1] at hcode
        change N25_6.historyCode (stopData σ z) = N25_6.historyCode q at hcode
        have h1 : (stopData σ z).2 ∈ N20_0.planeCont := CodedAE.cont_absolute hzc.1 _
        have := congrArg N25_6.historyDecode hcode
        rwa [N25_6.historyDecode_code h1, N25_6.historyDecode_code hqc] at this
      rw [← hzc.2]
      show _ = readOn A o N p c0 (stopData σ z) z
      rw [hsd]
      unfold readOn
      rw [if_pos hqA]
    have hfm : AEMeasurable ((o q).fromExit N p q.1 : ExitPair U → _) μq :=
      hG.measurable_mk.aemeasurable.congr (hgG.mono fun _ h => h.symm)
    have h0 := hown (o q) q.2 p.ρ q.1 _ hρ (by rw [hoq]) hcq.1 hcq.2.2.1 (hpq ▸ htst)
    have h1 := ae_of_ae_map hfm h0
    have h2 : ∀ᵐ z ∂μq, G' z ∈ T' := by
      filter_upwards [h1, hgG] with z a b
      rwa [← b]
    exact ae_iff.1 (ae_of_ae_map hmlm.aemeasurable h2)
  set S : Set (ℝ × PlaneRay) := {q | K q bad = 0} with hS
  have hSm : MeasurableSet S := (K.measurable_coe hbadm) (measurableSet_singleton 0)
  have hnull : Pm {y | R y ∈ S ∧ id y ∈ bad} = 0 := by
    rw [hK.2.2.2.2 S bad hSm hbadm,
      ← lintegral_map' (f := fun q => K q bad) (g := R) (μ := Pm.restrict (R ⁻¹' S))
        (K.measurable_coe hbadm).aemeasurable hRm.restrict,
      ← Measure.restrict_map_of_aemeasurable hRm hSm]
    exact setLIntegral_eq_zero hSm fun q hq => hq
  have hfin : ∀ᵐ y ∂Pm, G' (ml y) ∉ T' → R y ∉ S := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hnull
    simp only [Classical.not_imp, not_not, mem_setOf_eq] at hy
    exact ⟨hy.2, hy.1⟩
  filter_upwards [hfin, ae_of_ae_map hRm hKq, hread, hfull, hC, hfacts, hgen]
    with y h1 h2 h3 h4 hCy hfy hgy hsT q hq husable hunforced hmatch hmaps
  have hyB : R y ∈ B :=
    (N25_6.levelCut_common hEx hCy (fun i => (hfy i).2.2) (fun i => (hfy i).1) le_rfl s).1.2 hsT
  obtain ⟨hR, hsd, hReg⟩ := h3 hyB
  have hoR : o (R y) = q := by
    rw [hR, hop _ (CodedAE.cont_absolute (hfy j).1 s), hq,
      ExitChainStep.lifted_absolute le_rfl]
  have hinv : (R y).2.inv (R y).1 = (y.1 j).inv s := by
    rw [hR]; exact StopAgree.inv_absolute le_rfl
  have hcR : cond (R y) := by
    show (o (R y)).usable N ∧ (o (R y)).unforced ∧
        (p.ρ = 0 ∨ baseLaunch.matchesOn N k (o (R y)).model) ∧
      MapsTo (localCoord ((R y).2.inv (R y).1) ∘ (o (R y)).f) (closure (points N.outer.inside))
        (points (exhauster U j))
    rw [hoR, hinv]
    exact ⟨husable, hunforced, hmatch, hmaps⟩
  have hAy : R y ∈ A := hAin _ hReg hcR.2.2.2
  have hG'T : G' (ml y) ∈ T' := by
    by_contra h
    exact h1 h (h2 hyB hcR)
  have hval : G (ml y) = q.fromExit N p s (ml y) := by
    show readOn A o N p c0 (stopData σ (ml y)) (ml y) = _
    rw [hsd]
    unfold readOn
    rw [if_pos hAy, hoR, hR]
  rw [← (hZP _ h4.1).2, hval] at hG'T
  have hq0 : q.a = (y.1 j).lifted p.ρ s := by rw [hq]
  have hqz : q.z = w := by rw [hq]
  have hlev := fromExit_level hEx hCy (fun i => (hfy i).2.2) (hfy j).2.1 (hgy (j + 1)) hN q p
    (by rw [hqz]; exact hz) (by rw [hqz]; exact hzN) hsT hq0 hmaps y.2
  rw [← hlev]
  exact hG'T

end IGBlueprint.Lib.N27_3
