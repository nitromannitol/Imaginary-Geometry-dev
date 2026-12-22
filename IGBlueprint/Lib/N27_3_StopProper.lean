import IGBlueprint.Lib.N27_3_DiskStop
import IGBlueprint.Lib.N27_3_OwnProper
import IGBlueprint.Lib.N25_6MaxCutTests

/-! Node 27.3, slit reading, proper background: the opening tests of the maximal ray at the disk
stop strictly before the exit of level `j`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1
open IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N21_2 IGBlueprint.Lib.N25_6
open QuantumZipper (Hbar)

local instance : BorelSpace Sph := ⟨rfl⟩

theorem aemeasurable_levelStop {U : Window} {P : Measure (MaxPair U)}
    (hc : ∀ᵐ x ∂P, ∀ n, x.1 n ∈ N20_0.planeCont) {K : Set ℂ} (hK : IsClosed K) (r s : ℝ)
    (n : ℕ) : AEMeasurable (fun x : MaxPair U => levelStop K r s U n x.1) P := by
  have hm : Measurable fun x : MaxPair U => x.1 n := (measurable_pi_apply n).comp measurable_fst
  have hC : ∀ᵐ x ∂P, x.1 n ∈ N20_0.planeCont := hc.mono fun _ h => h n
  have ht : AEMeasurable (fun x : MaxPair U => diskStop K r s (exhauster U n) (x.1 n)) P := by
    refine ((CodedAE.measurable_τG (measurable_diskStop hK r s (exhauster U n))).comp
      hm).aemeasurable.congr (hC.mono fun x hx => ?_)
    have hg : x.1 n ∈ N24_5.Good := ⟨hx.1.1, hx.1.2, hx.2⟩
    exact if_pos hg
  exact ht.prodMk (N22_1.aemeasurable_absolute hm hC ht)

/-- The tested predicate at the disk stop. -/
theorem stop_cut_tests {U : Window} {m : ℂ→ℝ} {p : Seed} (hp : p.good)
    (hU : properData U m) (hInt : InteriorTests p.q)
    (hEx : Exhausts U (exhauster U))
    {P : Measure (MaxPair U)} (hMax : Maximal p U m (exhauster U) P)
    (hPres : ∀ j,ExitPrescription p m (exhauster U j) (exitJoint p m (exhauster U j) U))
    (hAd : ∀ᵐ x∂P,∀ j,(x.1 j).admissibleTo (Ray.endTime U x.1 j))
    (hCont : ∀ᵐ x∂P,∀ j,x.1 j∈planeCont)
    (hgen : ∀ᵐ x∂P,∀ j,∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
      x.1 j = e.exitRay (exhauster U j))
    {Kc : Set ℂ} (hKc : IsClosed Kc) (r s : ℝ) (hrep : ∀ j, ExitPassive.CandidateRep p m (exhauster U j) U)
    (n : ℕ) :
    let R := fun x : MaxPair U=>levelStop Kc r s U n x.1
    let E := beforeLevel (exhauster U n)
    ∃ K : Kernel (ℝ×PlaneRay) (MaxPair U),∃ _ : IsMarkovKernel K,
      Given P R id K∧
      ∀ᵐ y∂(P.restrict (R ⁻¹' E)).map R,
        ∀ i : ℕ,cutTested p (exhauster U (n+i)) y ((K y).map (maxLevelRead (n+i))) := by
  intro R E
  letI : IsProbabilityMeasure P:=hMax.1
  obtain ⟨K,hK,hKG⟩:=maxPair_given hCont (aemeasurable_levelStop hCont hKc r s n)
  letI := hK
  have hCut (i:ℕ) : ∀ᵐ x∂P,
      (R x∈E↔levelStop Kc r s U (n+i) x.1∈E)∧
      (R x∈E→R x=levelStop Kc r s U (n+i) x.1) := by
    filter_upwards [hMax.2.1,hAd,hCont,hgen] with x hCons ha hc hg
    have hex : ∀ i, {u | (x.1 i).η u ∉ points (exhauster U i)}.Nonempty ∧
        BddBelow {u | (x.1 i).η u ∉ points (exhauster U i)} := by
      intro i
      obtain ⟨e, he, -, h⟩ := hg i
      rw [h]
      exact exitSet_exitRay he (hEx.1 i).1.1
        ((hEx.1 i).1.2.2.1.isBounded.subset subset_closure)
    have h₀:=levelStop_common hEx hCons ha hc (fun i=>(hex i).1) (fun i=>(hex i).2) hKc r s
      (n:=n) (j:=n) le_rfl
    have h₁:=levelStop_common hEx hCons ha hc (fun i=>(hex i).1) (fun i=>(hex i).2) hKc r s
      (n:=n) (j:=n+i) (Nat.le_add_right _ _)
    exact ⟨h₀.1.trans h₁.1.symm,fun h=>(h₁.2 (h₀.1.1 h)).symm⟩
  have hOne (i:ℕ) : ∃ L : Kernel (ℝ×PlaneRay) (ExitPair U),∃ _ : IsMarkovKernel L,
      Given (P.restrict (R ⁻¹' E)) R (maxLevelRead (n+i)) L∧
      (∀ᵐ y∂(P.restrict (R ⁻¹' E)).map R,cutTested p (exhauster U (n+i)) y (L y)) := by
    let j:=n+i
    let V:=exhauster U j
    let J:=exitJoint p m V U
    have hJ : ExitPrescription p m V J:=hPres j
    letI : IsProbabilityMeasure J:=hJ.1.1
    let τ (e:PlaneRay):=diskStop Kc r s V e
    let S (x:ExitPair U):=(τ x.1,x.1.absolute (τ x.1))
    have hgenJ : ∀ᵐ e∂J.map Prod.fst,
        ∃ e' : PlaneRay, e'.generated ∧ Continuous e'.X ∧ e = e'.exitRay V :=
      N27_1.RayMarginal.ae_marginal_generated hp (hrep j)
    have hbV : Bornology.IsBounded (points V) :=
      (hEx.1 j).1.2.2.1.isBounded.subset subset_closure
    obtain ⟨hchain, h0⟩ := chainStop_disk hKc r s (hEx.1 j).1.1 hbV hgenJ
    have hgood : ∀ᵐ e∂J.map Prod.fst, e ∈ N24_5.Good := by
      refine hgenJ.mono ?_
      rintro e ⟨e', he', hX, rfl⟩
      have hc := CodedAE.cont_absolute
        (RadStop.good_cont (RadCap.good_of_generated he' hX)) (e'.exitTime V)
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    have hτ : exitStop V J τ:=⟨hchain.recordStop hgood,
      ae_of_ae_map measurable_fst.aemeasurable h0⟩
    obtain ⟨L₀,hL₀,hTest₀⟩:=hInt.2 U V m hU (hEx.1 j).1 p hp rfl τ hτ
    obtain ⟨L,hL,hLeq,_⟩:=N1_1.map_pair_eq_compProd hL₀
    letI := hL
    have hL' : Given J S id L:=N20_0.given_kernel_congr hL₀ (Filter.EventuallyEq.symm hLeq)
    have hTest : ∀ᵐ y∂J.map S,cutTested p V y (L y) := by
      filter_upwards [hTest₀,hLeq] with y hy he
      rw [he];exact hy
    let T:=maxLevelRead (U:=U) j
    have hT : P.map T=J:=(hMax.2.2 j).2
    have hTCut : S∘T=fun x:MaxPair U=>levelStop Kc r s U j x.1:=rfl
    have hEq := hCut i
    have hLmap : Given (P.map T) S id L:=hT.symm ▸ hL'
    have hCommon:=given_on_common_cut (measurable_maxLevelRead j).aemeasurable hLmap
      (measurableSet_beforeLevel (exhauster U n)) (hEq.mono fun _ h=>h.1)
      (by
        filter_upwards [ae_restrict_of_ae hEq,ae_restrict_mem₀
          ((aemeasurable_levelStop hCont hKc r s n).nullMeasurableSet_preimage
            (measurableSet_beforeLevel (exhauster U n)))] with x hx hE
        exact hx.2 hE)
    have hRmap : (P.restrict (R ⁻¹' E)).map R≪J.map S:=by
      have he : R=ᵐ[P.restrict (R ⁻¹' E)] S∘T := by
        filter_upwards [ae_restrict_of_ae hEq,ae_restrict_mem₀
          ((aemeasurable_levelStop hCont hKc r s n).nullMeasurableSet_preimage
            (measurableSet_beforeLevel (exhauster U n)))] with x hx hE
        exact hx.2 hE
      rw [Measure.map_congr he]
      have hST : AEMeasurable (S∘T) P:=hLmap.1.comp_aemeasurable
        (measurable_maxLevelRead j).aemeasurable
      have hMap : P.map (S∘T)=J.map S := by
        rw [←AEMeasurable.map_map_of_aemeasurable hLmap.1
          (measurable_maxLevelRead j).aemeasurable,hT]
      rw [←hMap]
      exact Measure.absolutelyContinuous_of_le
        (Measure.map_mono_of_aemeasurable Measure.restrict_le_self hST)
    exact ⟨L,hL,hCommon,hRmap.ae_le hTest⟩
  choose L hL hLgiven hLtested using hOne
  letI : ∀ i,IsMarkovKernel (L i):=hL
  have hSupport : ∀ i,∀ᵐ x∂P.restrict (R ⁻¹' E),maxLevelRead (n+i) x∈
      (Prod.fst ⁻¹' planeCont : Set (ExitPair U)) :=
    fun i=>ae_restrict_of_ae (hCont.mono fun x hc=>hc (n+i))
  have hLevel:=common_cut_level_kernels (measurableSet_beforeLevel (exhauster U n))
    hKG (fun i=>maxLevelRead (n+i)) L hLgiven measurable_planeFieldCode measurable_planeFieldDecode
    (measurable_fst measurableSet_planeCont) (fun x hx=>planeFieldDecode_code hx) hSupport
  refine ⟨K,hK,hKG,?_⟩
  filter_upwards [hLevel,ae_all_iff.2 hLtested] with y hy hTest
  intro i
  rw [(hy i).2]
  exact hTest i

theorem exists_template_read_stop {p : Seed} (hp : p.good) {U : Window} {m : ℂ → ℝ}
    (hU : properData U m) {V : ℕ → Window} (hEx : Exhausts U V) (j : ℕ) {N : Nest} (hN : N.valid)
    (T : CapOpening.Template) {y0 : ℝ × PlaneRay}
    (hu : (CapOpening.opening p.ρ T y0).usable N) {σ0 : PlaneRay → ℝ}
    (hσ0 : RadStop.ChainStop ((exitJoint p m (V (j + 1)) U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m (V (j + 1)) U).map Prod.fst, σ0 a ≤ a.exitTime (V (j + 1))) :
    ∃ A : Set (ℝ × PlaneRay), MeasurableSet A ∧
      (∀ y, RadCap.Reg y → MapsTo (localCoord (y.2.inv y.1) ∘ (CapOpening.opening p.ρ T y).f)
        (closure (points N.outer.inside)) (points (V j)) → y ∈ A) ∧
      ∀ c0 : Curve × Fld N.middle.inside,
        AEMeasurable
          (fun z : (ℝ × PlaneRay) × ExitPair U =>
            readOn A (CapOpening.opening p.ρ T) N p c0 z.1 z.2)
          ((exitJoint p m (V (j + 1)) U).map
            fun y => (stopData σ0 y, id y)) := by
  have hz : 0 < T.z.im := by
    have h1 : 0 < T.R := hu.1.2.1
    have h2 : 8 * T.R < T.z.im := hu.1.2.2.1
    linarith
  have hzN : T.z ∉ closure (points N.outer.inside) := hu.2.2
  have hW : exitWindow (V (j + 1)) U := (hEx.1 (j + 1)).1
  have hV0 : (0 : ℂ) ∈ points (V (j + 1)) := hW.1
  have hbd : ∀ i, Bornology.IsBounded (points (V i)) := fun i =>
    (hEx.1 i).1.2.2.1.isBounded.subset subset_closure
  have hjj : closure (points (V j)) ⊆ points (V (j + 1)) := (hEx.1 j).2.2
  obtain ⟨Gc, hGcm, hGc⟩ := FieldRead.exists_prefixChartRead
  obtain ⟨Dd, hDs, hDc, hDd⟩ := TopologicalSpace.IsSeparable.exists_countable_dense_subset
    (TopologicalSpace.IsSeparable.of_separableSpace (closure (points N.outer.inside)))
  set o := CapOpening.opening p.ρ T with ho
  have hι : Measurable fun _ : ℝ × PlaneRay => (0 : ℕ) := measurable_const
  have hfm : ∀ w, Measurable fun y => (o y).f w := fun w =>
    CapOpening.measurable_f (ρ := p.ρ) (T := fun _ => T) hι w
  have hinvm : Measurable fun q : (ℝ × PlaneRay) × ℂ => (o q.1).inv q.2 :=
    CapOpening.measurable_inv (ρ := p.ρ) (T := fun _ => T) hι
  have hwm : Measurable fun y => (o y).a.w := CapOpening.measurable_w p.ρ (fun _ => T)
    (ι := fun _ => 0)
  have hsm : Measurable fun y => (o y).a.strength p.q :=
    CapOpening.measurable_strength (ρ := p.ρ) (T := fun _ => T) (ι := fun _ => 0) p.q
  have hlen : Measurable (RadCap.capLen o N) :=
    CapOpening.measurable_capLen (ρ := p.ρ) (T := fun _ => T) hι N
  set S : Set Sph := pt '' closure (points (V j)) ∪ {pole} with hS
  have hScl : IsClosed S :=
    (((hbd j).isCompact_closure.image OnePoint.continuous_coe).isClosed).union isClosed_singleton
  set A : Set (ℝ × PlaneRay) := {y | y.2 ∈ N20_0.planeCont ∧
    ∀ d ∈ Dd, Gc (N22_1.prefixRead y, (o y).f d) ∈ S} with hA
  have hAm : MeasurableSet A := by
    have h1 : MeasurableSet {y : ℝ × PlaneRay | y.2 ∈ N20_0.planeCont} :=
      N20_0.measurableSet_planeCont.preimage measurable_snd
    have h2 : MeasurableSet {y : ℝ × PlaneRay |
        ∀ d ∈ Dd, Gc (N22_1.prefixRead y, (o y).f d) ∈ S} := by
      rw [show {y : ℝ × PlaneRay | ∀ d ∈ Dd, Gc (N22_1.prefixRead y, (o y).f d) ∈ S} =
        ⋂ d ∈ Dd, (fun y => Gc (N22_1.prefixRead y, (o y).f d)) ⁻¹' S by
          ext y; simp only [mem_setOf_eq, mem_iInter, mem_preimage]]
      exact MeasurableSet.biInter hDc fun d _ =>
        (hGcm.comp (N22_1.measurable_prefixRead.prodMk (hfm d))) hScl.measurableSet
    exact h1.inter h2
  have hHbar : closure (points N.outer.inside) ⊆ Hbar := N25_6.cap_closure_Hbar hN.2.2.1
  have hfle : ∀ y, ∀ d ∈ closure (points N.outer.inside), (o y).f d ∈ closure D := by
    intro y d hd
    have h1 : ‖(o y).f d‖ ≤ 1 := OpeningLift.norm_f_le_one (o y) hz (hHbar hd)
    rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff]
    exact h1
  have hread : ∀ y, RadCap.Reg y → ∀ w ∈ closure D,
      Gc (N22_1.prefixRead y, w) = y.2.inv y.1 (pt w) := by
    rintro ⟨t, a⟩ ⟨e, hg, hc, h⟩ w hw
    change a = e.absolute t at h
    subst h
    exact FrozenRead.chart_absolute hGc hg hc (le_refl t) w hw
  have hmid : points N.middle.inside ⊆ closure (points N.outer.inside) := fun w hw =>
    subset_closure (points_subset_of_within hN.2.2.2.2 hw)
  have hinn : closure (points N.inner.inside) ⊆ closure (points N.outer.inside) :=
    closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2))
  have hmaps : ∀ y ∈ A, RadCap.Reg y →
      MapsTo (localCoord (y.2.inv y.1) ∘ (o y).f) (closure (points N.outer.inside))
        (points (V (j + 1))) := by
    intro y hy hreg d hd
    have hcont : ContinuousOn (fun w => y.2.inv y.1 (pt ((o y).f w)))
        (closure (points N.outer.inside)) := by
      have hfc : ContinuousOn (o y).f (closure (points N.outer.inside)) := by
        unfold Opening.f
        refine (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
          (continuousOn_id.sub continuousOn_const) fun w hw h => ?_
        have h1 : 0 ≤ w.im := hHbar hw
        have h2 := congrArg Complex.im (sub_eq_zero.1 h)
        have h3 : (star (o y).z).im = -T.z.im := rfl
        rw [h3] at h2
        linarith
      refine (CoverGeom.continuousOn_inv_of_reg hreg).comp
        (OnePoint.continuous_coe.comp_continuousOn hfc) fun w hw => ?_
      exact image_closure_subset_closure_image OnePoint.continuous_coe
        (mem_image_of_mem _ (hfle y w hw))
    have hall : ∀ w ∈ closure (points N.outer.inside), y.2.inv y.1 (pt ((o y).f w)) ∈ S := by
      intro w hw
      have h1 : MapsTo (fun w => y.2.inv y.1 (pt ((o y).f w))) Dd S := by
        intro d hd
        show y.2.inv y.1 (pt ((o y).f d)) ∈ S
        rw [← hread y hreg _ (hfle y d (hDs hd))]
        exact hy.2 d hd
      have h2 := h1.closure_of_continuousOn (hcont.mono (closure_minimal hDs isClosed_closure))
      rw [hScl.closure_eq] at h2
      exact h2 (hDd hw)
    show value (y.2.inv y.1 (pt ((o y).f d))) ∈ points (V (j + 1))
    rcases hall d hd with ⟨u, hu', he⟩ | he
    · rw [← he]
      exact hjj hu'
    · rw [mem_singleton_iff.1 he]
      exact hV0
  refine ⟨A, hAm, fun y hreg hy => ?_, fun c0 => ?_⟩
  · have hyc : y.2 ∈ N20_0.planeCont := by
      obtain ⟨e, hg, hc, h⟩ := hreg
      rw [h]
      exact CodedAE.cont_absolute hc y.1
    refine ⟨hyc, fun d hd => ?_⟩
    rw [hread y hreg _ (hfle y d (hDs hd))]
    have h1 : value (y.2.inv y.1 (pt ((o y).f d))) ∈ points (V j) := hy (hDs hd)
    generalize y.2.inv y.1 (pt ((o y).f d)) = v at h1 ⊢
    induction v using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe u => exact Or.inl ⟨u, subset_closure h1, rfl⟩
  · have hrep : ExitPassive.CandidateRep p m (V (j + 1)) U := candidateRep_exit hp hU hW
    have hrule : RadCap.CapRule o N p.ρ (V (j + 1)) A := by
      intro y hy hreg
      have hyc : y.2 ∈ N20_0.planeCont := hy.1
      exact ⟨hz, fun h => hzN (hinn h), CapOpening.opening_a hyc,
        (hmaps y hy hreg).mono_left hinn⟩
    obtain ⟨l0, l1, hl0, hl1, hW'⟩ := windowTerm_template hN hu p.q p.b
    have hfr : CapHPhi.FieldRule o N p U A := by
      intro y hy hreg
      have haway : ∀ w ∈ points N.middle.inside, 0 < w.im ∧ w ≠ (o y).z := by
        intro w hw
        refine ⟨N27_1.im_pos_of_mem hN.2.1 hw, fun h => hzN ?_⟩
        have : w = T.z := h
        exact this ▸ hmid hw
      refine ⟨haway, fun w hw => ?_, ?_⟩
      · exact hW.2.2.2 (subset_closure (hmaps y hy hreg (hmid hw)))
      · have hfc : ContinuousOn (o y).f (points N.middle.inside) := by
          unfold Opening.f
          refine (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
            (continuousOn_id.sub continuousOn_const) fun w hw h => ?_
          have h1 := (haway w hw).1
          have h2 := congrArg Complex.im (sub_eq_zero.1 h)
          have h3 : (star (o y).z).im = -T.z.im := rfl
          rw [h3] at h2
          linarith
        have hfne : ∀ w ∈ points N.middle.inside, (o y).f w ≠ 0 := by
          intro w hw
          have h1 := (haway w hw).1
          have hz0 : (o y).z ≠ 0 := by
            intro h
            have : T.z = 0 := h
            rw [this, Complex.zero_im] at hz
            exact lt_irrefl _ hz
          unfold Opening.f Opening.poleImage
          refine div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
            (star_ne_zero.2 hz0)) hz0) (sub_ne_zero.2 (haway w hw).2)) fun h => ?_
          have h2 := congrArg Complex.im (sub_eq_zero.1 h)
          have h3 : (star (o y).z).im = -T.z.im := rfl
          rw [h3] at h2
          linarith
        refine ContinuousOn.congr ?_ fun w hw => hW' y w (hmid hw)
        exact ((continuousOn_const.mul (continuousOn_const.add (hl0.mono hmid))).add
          (continuousOn_const.mul (hfc.norm.log fun w hw => norm_ne_zero_iff.2 (hfne w hw)))).sub
          (continuousOn_const.mul (continuousOn_const.add (hl1.mono hmid)))
    have hOw : ∀ w ∈ points N.middle.inside,
        Measurable fun y => (o y).windowTerm N p.q p.b w := by
      intro w hw
      rw [funext fun y => hW' y w (hmid hw)]
      exact ((hsm.mul (hwm.add_const _)).add
        (measurable_const.mul (Real.measurable_log.comp (hfm w).norm))).sub
        (measurable_const.mul (hwm.add_const _))
    exact CapHPhi.hφ_capSeq hp hrep hrule hfr hN.1 hV0 (hbd (j + 1)) hAm hinvm hlen
      (fun w _ => hfm w) hOw hσ0 h0 0 c0

/-- **The opening tests at the disk stop, proper background.** -/
theorem stop_proper {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid) {U : Window} {m : ℂ → ℝ}
    (hU : properData U m) {T' : Set (Curve × Fld N.middle.inside)} (hT' : MeasurableSet T')
    (hown : ∀ (o : Opening) (e : PlaneRay) (ρ s : ℝ)
      (J : Measure (Curve × Fld N.middle.inside)), -2 < ρ → o.a = e.lifted ρ s →
      o.usable N → baseLaunch.matchesOn N k o.model → o.tested N k J → ∀ᵐ y ∂J, y ∈ T')
    {Kc : Set ℂ} (hKc : IsClosed Kc) (r₀ s₀ : ℝ) (j : ℕ) (w : ℂ) (r x : ℝ) :
    ∀ᵐ y ∂maximal (Seed.flow k 0 0) U m,
      diskStop Kc r₀ s₀ (exhauster U j) (y.1 j) < Ray.endTime U y.1 j →
      ∀ o : Opening, o = ⟨(y.1 j).lifted (Seed.flow k 0 0).ρ
        (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j)), w, r, x⟩ →
      o.usable N → o.unforced → baseLaunch.matchesOn N k o.model →
      MapsTo (localCoord ((y.1 j).inv (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))) ∘ o.f)
        (closure (points N.outer.inside)) (points (exhauster U j)) →
      o.fromExit N (Seed.flow k 0 0) (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))
        ((y.1 j, y.2) : ExitPair U) ∈ T' := by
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
    refine absurd ⟨(diskStop Kc r₀ s₀ (exhauster U j) (y.1 j), y.1 j), ?_⟩ hex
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
  have hrep : ∀ i, ExitPassive.CandidateRep p m (exhauster U i) U :=
    fun i => candidateRep_exit hp hU (hEx.1 i).1
  have hchain := chainStop_disk (P := (exitJoint p m (exhauster U (j + 1)) U).map Prod.fst)
    hKc r₀ s₀ (hEx.1 (j + 1)).1.1
    ((hEx.1 (j + 1)).1.2.2.1.isBounded.subset subset_closure)
    (N27_1.RayMarginal.ae_marginal_generated hp (hrep (j + 1)))
  obtain ⟨A, hAm, hAin, hAread⟩ := exists_template_read_stop hp hU hEx j hN T hu0 hchain.1
    hchain.2
  obtain ⟨c0⟩ : Nonempty (Curve × Fld N.middle.inside) := inferInstance
  set σ := diskStop Kc r₀ s₀ (exhauster U (j + 1)) with hσ
  have hτ : Measurable fun e : N24_5.Good => σ e.1 := measurable_diskStop hKc _ _ _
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
  set R : MaxPair U → ℝ × PlaneRay := fun y => levelStop Kc r₀ s₀ U j y.1 with hRdef
  set ml : MaxPair U → ExitPair U := N25_6.maxLevelRead (j + 1) with hmldef
  have hmlm : Measurable ml := N25_6.measurable_maxLevelRead _
  set B := N25_6.beforeLevel (exhauster U j) with hBdef
  have hBm : MeasurableSet B := N25_6.measurableSet_beforeLevel _
  have hCont : ∀ᵐ y ∂Pm, ∀ i, y.1 i ∈ N20_0.planeCont := hfacts.mono fun y h i => (h i).1
  have hAd : ∀ᵐ y ∂Pm, ∀ i, (y.1 i).admissibleTo (Ray.endTime U y.1 i) :=
    hfacts.mono fun y h i => (h i).2.2
  have hcut := stop_cut_tests hp hU (N25_6.interior_complete hk.1) hEx hMax hPres hAd
    hCont hgen hKc r₀ s₀ hrep j
  obtain ⟨K, hKm, hK, htest⟩ := hcut
  haveI := hKm
  have hRm : AEMeasurable R Pm := hK.1
  have hexit : ∀ᵐ y ∂Pm, ∀ i, {u | (y.1 i).η u ∉ points (exhauster U i)}.Nonempty ∧
      BddBelow {u | (y.1 i).η u ∉ points (exhauster U i)} := by
    filter_upwards [hgen] with y hy i
    obtain ⟨e, he, -, h⟩ := hy i
    rw [h]
    exact exitSet_exitRay he (hEx.1 i).1.1
      ((hEx.1 i).1.2.2.1.isBounded.subset subset_closure)
  have hread : ∀ᵐ y ∂Pm, R y ∈ B →
      diskStop Kc r₀ s₀ (exhauster U j) (y.1 j) < Ray.endTime U y.1 j ∧
        stopData σ (ml y) = R y ∧ RadCap.Reg (R y) := by
    filter_upwards [hC, hfacts, hgen, hexit, hAd] with y hCy hfy hgy hxy hAy hyB
    have h₀ := levelStop_common hEx hCy hAy (fun i => (hfy i).1) (fun i => (hxy i).1)
      (fun i => (hxy i).2) hKc r₀ s₀ (n := j) (j := j) le_rfl
    have h₁ := levelStop_common hEx hCy hAy (fun i => (hfy i).1) (fun i => (hxy i).1)
      (fun i => (hxy i).2) hKc r₀ s₀ (n := j) (j := j + 1) (Nat.le_succ j)
    have hsT := h₀.1.1 hyB
    have h3 : levelStop Kc r₀ s₀ U (j + 1) y.1 = R y := h₁.2 hsT
    refine ⟨hsT, h3, ?_⟩
    obtain ⟨e, hg, hX, he⟩ := hgy j
    have hT : Ray.endTime U y.1 j = e.exitTime (exhauster U j) := by
      show (y.1 j).exitTime (exhauster U j) = _
      rw [he]
      exact ExitChainAE.exitTime_exitRay hg (hEx.1 j).1.1
        ((hEx.1 j).1.2.2.1.isBounded.subset subset_closure)
    refine ⟨e, hg, RadStop.good_cont (RadCap.good_of_generated hg hX), ?_⟩
    show (y.1 j).absolute (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))
      = e.absolute (diskStop Kc r₀ s₀ (exhauster U j) (y.1 j))
    have hle := hsT.le.trans_eq hT
    generalize diskStop Kc r₀ s₀ (exhauster U j) (y.1 j) = t at hle ⊢
    rw [he]
    show (e.absolute (e.exitTime (exhauster U j))).absolute t = _
    rw [N22_1.absolute_absolute, min_eq_right hle]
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
    (o q).usable N ∧ (o q).unforced ∧ baseLaunch.matchesOn N k (o q).model ∧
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
  filter_upwards [hfin, ae_of_ae_map hRm hKq, hread, hfull, hC, hfacts, hgen, hexit, hAd]
    with y h1 h2 h3 h4 hCy hfy hgy hxy hAdy hsT q hq husable hunforced hmatch hmaps
  have hyB : R y ∈ B :=
    (levelStop_common hEx hCy hAdy (fun i => (hfy i).1) (fun i => (hxy i).1)
      (fun i => (hxy i).2) hKc r₀ s₀ (n := j) (j := j) le_rfl).1.2 hsT
  obtain ⟨-, hsd, hReg⟩ := h3 hyB
  set t := diskStop Kc r₀ s₀ (exhauster U j) (y.1 j) with ht
  have hR : R y = (t, (y.1 j).absolute t) := rfl
  have hoR : o (R y) = q := by
    rw [hR, hop _ (CodedAE.cont_absolute (hfy j).1 t), hq,
      ExitChainStep.lifted_absolute le_rfl]
  have hinv : (R y).2.inv (R y).1 = (y.1 j).inv t := by
    rw [hR]; exact StopAgree.inv_absolute le_rfl
  have hcR : cond (R y) := by
    show (o (R y)).usable N ∧ (o (R y)).unforced ∧ baseLaunch.matchesOn N k (o (R y)).model ∧
      MapsTo (localCoord ((R y).2.inv (R y).1) ∘ (o (R y)).f) (closure (points N.outer.inside))
        (points (exhauster U j))
    rw [hoR, hinv]
    exact ⟨husable, hunforced, hmatch, hmaps⟩
  have hAy : R y ∈ A := hAin _ hReg hcR.2.2.2
  have hG'T : G' (ml y) ∈ T' := by
    by_contra h
    exact h1 h (h2 hyB hcR)
  have hval : G (ml y) = q.fromExit N p t (ml y) := by
    show readOn A o N p c0 (stopData σ (ml y)) (ml y) = _
    rw [hsd]
    unfold readOn
    rw [if_pos hAy, hoR, hR]
  rw [← (hZP _ h4.1).2, hval] at hG'T
  have hq0 : q.a = (y.1 j).lifted p.ρ t := by rw [hq]
  have hqz : q.z = w := by rw [hq]
  have hlev := fromExit_level hEx hCy (fun i => (hfy i).2.2) (hfy j).2.1 (hgy (j + 1)) hN q p
    (by rw [hqz]; exact hz) (by rw [hqz]; exact hzN) hsT hq0 hmaps y.2
  rw [← hlev]
  exact hG'T

end IGBlueprint.Lib.N27_3
