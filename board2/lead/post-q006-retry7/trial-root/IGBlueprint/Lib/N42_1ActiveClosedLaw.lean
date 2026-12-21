import IGBlueprint.Lib.N42_1LaunchClosedLaw
import IGBlueprint.Lib.N42_1GivenChar
import IGBlueprint.Lib.N42_1ActiveAnnounced
import IGBlueprint.Lib.N42_1RegularDriver
import IGBlueprint.Lib.N42_1RecordField
import IGBlueprint.Lib.N42_1Origin
import IGBlueprint.Lib.N42_1StoppedRecord
import IGBlueprint.Lib.N5_3MarkedWordKernel

/-! The actual active field after a finite closed flow stop is a Gaussian
field with its literal restarted indexed word. The history includes the
same full stopped trace and both event flags as the ambient field law. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ActiveClosedLaw

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW2KM2
open N42_1LaunchClosedLaw N42_1Announced N42_1RegularDriver N42_1RecordField

/-- Read the exact retained labelled force word. -/
def wordRead (w : Word) (e : Event) : Word :=
  N42_1WordReads.rewordC (stage e) w (stage e).life.toNNReal

theorem measurable_wordRead (w : Word) : Measurable (wordRead w) :=
  N42_1WordReads.measurable_rewordC.comp ((measurable_stage.prodMk
    (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp measurable_stage))).prodMk measurable_const)

/-- The Gaussian characteristic of the actual indexed word agrees with
the one from a boundary word carrying its exact harmonic extension. -/
theorem word_character (k : ℝ) (w : Word) (c : BoundaryWord)
    (hmean : EqOn (w.mean k) c.mean H) (φ : HTest) :
    (∫ g,Complex.exp (Complex.I*(g φ:ℂ))∂w.field k) = gaussCF c φ := by
  have hm := N4_1.mean_spec' k w
  have hi : LocallyIntegrableOn (w.mean k) (points hWin) :=
    ContinuousOn.locallyIntegrableOn hm.1.continuousOn QuantumZipper.isOpen_H.measurableSet
  have hg := N25_2.gff_gffLaw (zbAdmissible_of_subset_H (U := hWin) subset_rfl) hi
  haveI : IsProbabilityMeasure (gffLaw hWin (w.mean k)) := hg.1
  unfold Word.field
  rw [integral_cexp_of_isZBGFFProcess hg.2.2 φ,gaussCF,
    BoundaryWord.integral_mul_eq_of_eqOn hmean φ]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- On the finite branch the actual active field, with the launch angle
already included in the original field, has the restarted word law. -/
theorem exists_closed_active_given (hq : 0<q) (hw : w.ready)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (hX : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    {test : Stage → ℝ≥0∞} (htest : Measurable test)
    (hRule : ∀ a b (t : ℝ≥0), Stage.readAt a t=Stage.readAt b t →
      (test a≤(t:ℝ≥0∞) ↔ test b≤(t:ℝ≥0∞))) :
    let σ := fun ω => min (test (X ω)) (X ω).life
    ∃ R : Ω → Event, Measurable R ∧ (∀ ω, N42_1StageCode.encode (stage (R ω))=(R ω).1) ∧
      (∀ᵐ ω ∂P, stage (R ω)=(if σ ω=⊤ then X ω else RootData.stopped (X ω) (σ ω).toNNReal) ∧
        (R ω).2.1=decide ((X ω).life≤test (X ω)) ∧ (R ω).2.2=decide (test (X ω)≤(X ω).life)) ∧
      Given (P.restrict {ω | σ ω≠⊤}) R
        (fun ω => (X ω).active q (h ω) (σ ω).toNNReal)
        (fun e => (wordRead w e).field q) := by
  let r := N2_2.recordedDrive_of_coupling hC
  let T := test ∘ X
  let σ := fun ω => min (T ω) (X ω).life
  have hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω) ∧ 0<(X ω).life := by
    filter_upwards [hfg,hC.2.1.1.2.2.2.2] with ω hg hp
    exact ⟨⟨hg.1,hg.2,hp.isForcePath.w_zero,hp.isForcePath.vL_zero,hp.isForcePath.vR_zero⟩,
      pos_iff_ne_zero.2 fun he => hw.2 (hp.isForcePath.threshold_of_eq_zero he)⟩
  have hT : IsStoppingTime (driveInfo P w X r) T :=
    N42_1ClosedRead.stoppingTime_of_own_test r hX hreg htest hRule
  obtain ⟨E,hEm,hEr,hEl,hEq,r',hFil,hC'⟩ := exists_regular_driver hC hX (hreg.mono fun _ hg=>hg.1) r
  have hT' : IsStoppingTime (drivingFiltration P r') T := by rw [hFil]; exact hT
  let xL (i : ℕ) := if hi : i<w.left.length then w.xL ⟨i,hi⟩ else 0
  let xR (i : ℕ) := if hi : i<w.right.length then w.xR ⟨i,hi⟩ else 0
  let ρL (i : ℕ) := if hi : i<w.left.length then w.ρL ⟨i,hi⟩ else 0
  let ρR (i : ℕ) := if hi : i<w.right.length then w.ρR ⟨i,hi⟩ else 0
  have hxL (i : Fin w.left.length) : xL i=w.xL i := by simp [xL,i.isLt]
  have hxR (i : Fin w.right.length) : xR i=w.xR i := by simp [xR,i.isLt]
  have hρL (i : Fin w.left.length) : ρL i=w.ρL i := by simp [ρL,i.isLt]
  have hρR (i : Fin w.right.length) : ρR i=w.ρR i := by simp [ρR,i.isLt]
  have htr (ω : Ω) : IsTranslateAddConst 0 (0*QuantumZipper.chiC q) (h ω) (h ω) := by
    intro φ φ' hφ
    have he : φ'=φ := by
      ext z
      rw [hφ z,Complex.ofReal_zero,add_zero]
    subst φ'
    simp
  obtain ⟨s,hs,R',hR'm,hsup,hR'read,hchar⟩ := N42_1ActiveAnnounced.exists_closed_active_character
    hq 0 P h E hEm hEr htr hC' hw.2 r' (htest.comp hX) hT' hρL hρR hxL hxR
  let τ (n : ℕ) (ω : Ω) : ℝ≥0∞ := stopSeqR T s n ω
  have ht (n : ℕ) : IsStoppingTime (driveInfo P w X r) (τ n) := by
    rw [←hFil]
    exact isStoppingTime_stopSeqR hT' hs.1 n
  have hτm : Monotone τ := by
    intro n m hnm ω
    rw [show τ n ω=min (T ω) (s n ω:ℝ≥0∞) from coe_stopSeqR _ _ _ _,
      show τ m ω=min (T ω) (s m ω:ℝ≥0∞) from coe_stopSeqR _ _ _ _]
    exact min_le_min_left _ (ENNReal.coe_le_coe.2 (hs.2.1 ω hnm))
  have hτζ (n : ℕ) : ∀ᵐ ω ∂P, τ n ω<(X ω).life := by
    filter_upwards [hs.2.2.1 n] with ω hω
    rw [show τ n ω=min (T ω) (s n ω:ℝ≥0∞) from coe_stopSeqR _ _ _ _,←hEl]
    exact (min_le_right _ _).trans_lt hω
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n=>τ n ω) atTop (𝓝 (σ ω)) := by
    filter_upwards [hsup] with ω hω
    have he : (⨆ n,τ n ω)=σ ω := by simpa only [τ,σ,T,Function.comp_apply,hEl] using hω
    rw [←he]
    exact tendsto_atTop_iSup (fun n m hnm=>hτm hnm ω)
  have hflag : ∀ᵐ ω ∂P, (∀ n, τ n ω<test (X ω)) ↔ (X ω).life≤test (X ω) := by
    filter_upwards [hs.2.2.2,ae_all_iff.2 hτζ] with ω hco hlt
    constructor
    · intro hall
      by_contra hn
      have hlt' : T ω<(E ω).2 := by rw [hEl]; exact lt_of_not_ge hn
      have hfin : T ω≠⊤ := ne_top_of_lt hlt'
      obtain ⟨n,hn⟩ := hco (T ω).toNNReal (by rwa [ENNReal.coe_toNNReal hfin])
      have he : τ n ω=T ω := by
        rw [show τ n ω=min (T ω) (s n ω:ℝ≥0∞) from coe_stopSeqR _ _ _ _,min_eq_left]
        rw [←ENNReal.coe_toNNReal hfin]
        exact ENNReal.coe_le_coe.2 hn
      exact (hall n).ne he
    · intro h n
      exact (hlt n).trans_le h
  let G := annSigmaR hT' hs.1
  letI := mΩ
  have hG : G=⨆ n,(ht n).measurableSpace := by
    change (⨆ n,(isStoppingTime_stopSeqR hT' hs.1 n).measurableSpace)=_
    congr 1
    funext n
    exact Exist.measurableSpace_congr hFil (isStoppingTime_stopSeqR hT' hs.1 n) (ht n)
  obtain ⟨R,hR,hcan,hread⟩ := exists_event_read r hX hreg htest hT ht hτm hlim hflag
  have hRG : Measurable[G] R := hG.symm ▸ hR
  have hGm := annSigmaR_le hT' hs.1
  have hRm := hRG.mono hGm le_rfl
  let S := {ω | (stage (R ω)).life≠⊤}
  have hS : MeasurableSet[observed R] S :=
    ((PathMeasurable.measurable_life.comp measurable_stage).comp (comap_measurable R))
      (measurableSet_singleton ⊤).compl
  have hSae : S=ᵐ[P] {ω | σ ω≠⊤} := by
    filter_upwards [hread] with ω hr
    change ((stage (R ω)).life≠⊤) = (σ ω≠⊤)
    have he : stage (R ω)=(if σ ω=⊤ then X ω else RootData.stopped (X ω) (σ ω).toNNReal) := hr.1
    rw [he]
    by_cases hfin : σ ω=⊤
    · have htop : (X ω).life=⊤ := top_unique (hfin.symm ▸ min_le_right _ _)
      rw [if_pos hfin,htop,hfin]
    · rw [if_neg hfin]
      change ((↑(σ ω).toNNReal : ℝ≥0∞)≠⊤) = (σ ω≠⊤)
      simp [hfin]
  have hgood := ae_isGoodStopPath_all hq hEr hC'.1 hw.2
  obtain ⟨L,hL,hLe⟩ := N5_3.exists_word_field_kernel q hq
  have hPr : MeasurableSet {e : Event | IsProbabilityMeasure (L (wordRead w e))} := by
    have he : {e : Event | IsProbabilityMeasure (L (wordRead w e))} = {e | L (wordRead w e) univ=1} := by
      ext e
      exact ⟨fun h=>h.measure_univ,fun h=>⟨h⟩⟩
    rw [he]
    exact measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp (hL.comp (measurable_wordRead w))) measurable_const
  let K : Kernel Event HField := ⟨fun e => if IsProbabilityMeasure (L (wordRead w e))
    then L (wordRead w e) else Measure.dirac 0,
    Measurable.ite hPr
      (hL.comp (measurable_wordRead w)) measurable_const⟩
  haveI : IsMarkovKernel K := ⟨fun e=>by
    change IsProbabilityMeasure (if IsProbabilityMeasure (L (wordRead w e)) then L (wordRead w e) else Measure.dirac 0)
    split_ifs with h
    · exact h
    · infer_instance⟩
  let Y (ω : Ω) := recField q (recOf (T ω) (E ω)) (h ω)
  have hY : Measurable Y := (measurable_recField q).comp
    ((GW2Schedule.measurable_recOf_joint hEm hEr (htest.comp hX)).prodMk hC.2.1.2.1)
  have hgeom : ∀ᵐ ω ∂P, ω∈S →
      wordRead w (R ω)=(X ω).reword w (σ ω).toNNReal ∧
      (wordRead w (R ω)).ordered ∧
      Y ω=(X ω).active q (h ω) (σ ω).toNNReal ∧
      EqOn ((wordRead w (R ω)).mean q)
        (forceWord q w.left.length w.right.length
          (fun i=>markPosL (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xL i))
          (fun j=>markPos (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xR j)) ρL ρR 0).mean H := by
    filter_upwards [hreg,hEq,hgood,hread,hSae,hlim,ae_all_iff.2 hτζ,hC.2.1.1.2.2.2.2]
      with ω hg he hp hr hS hl hlt hpath hω
    have hfin : σ ω≠⊤ := hS ▸ hω
    have he' : E ω=((X ω).W,(X ω).life) := Prod.ext he (hEl ω)
    have hgood := hp (T ω) (by rw [hEl]; exact hfin)
    rw [he'] at hgood
    have hcap : ((σ ω).toNNReal:ℝ≥0∞)≤(X ω).life := ENNReal.coe_toNNReal_le_self.trans (min_le_right _ _)
    have hword : wordRead w (R ω)=(X ω).reword w (σ ω).toNNReal := by
      unfold wordRead
      rw [hr.1,if_neg hfin]
      change N42_1WordReads.rewordC (RootData.stopped (X ω) (σ ω).toNNReal) w
        (σ ω).toNNReal=_
      exact N42_1StoppedRecord.reword_stopped_eq hg.1.1.1 hg.1.1.2.1 w _
    have hord : (wordRead w (R ω)).ordered := by
      rw [hword]
      by_cases h0 : (σ ω).toNNReal=0
      · rw [h0,N42_1Origin.reword_zero hg.1]
        exact hw.1
      · exact (N4_1.terminal_force_order hg.1.1 hpath (pos_iff_ne_zero.2 h0) hcap).1
    have hsl : Tendsto (fun n=>stopSeqR T s n ω) atTop (𝓝 (σ ω).toNNReal) := by
      simpa only [τ,ENNReal.toNNReal_coe,Function.comp_apply] using (ENNReal.tendsto_toNNReal hfin).comp hl
    refine ⟨hword,hord,?_,?_⟩
    · unfold Y σ
      rw [he']
      exact (active_eq_recField hgood hg.1.1.1 hg.1.2.2.1 (h ω)).symm
    · rw [hword,he']
      exact record_mean_eq hgood hg.1.1.1 (fun i=>hg.1.1.2.1 _ _) (fun j=>hg.1.1.2.1 _ _)
        hlt hsl hxL hxR hρL hρR
  have hKactual : ∀ᵐ ω ∂P, ω∈S → K (R ω)=(wordRead w (R ω)).field q := by
    filter_upwards [hgeom] with ω hω hS
    have ho := (hω hS).2.1
    have hP : IsProbabilityMeasure ((wordRead w (R ω)).field q) := by
      rw [← N4_1.coupled_snd' hq ho]
      haveI := N2_3KK.isProbabilityMeasure_coupled hq ho
      exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    change (if IsProbabilityMeasure (L (wordRead w (R ω))) then L (wordRead w (R ω)) else Measure.dirac 0)=_
    rw [hLe _ ho,if_pos hP]
  have hχ (φ : HTest) : ∀ᵐ ω ∂P, ω∈S →
      P[fun ω' => Complex.exp (Complex.I*(Y ω' φ:ℂ))|G] ω =
        ∫ g,Complex.exp (Complex.I*(g φ:ℂ))∂K (R ω) := by
    filter_upwards [hchar φ,hgeom,hKactual,hSae] with ω hc hg hk hs hS
    have hfin : min (T ω) (E ω).2≠⊤ := by rw [hEl]; exact hs ▸ hS
    have h := hc hfin
    rw [zero_mul] at h
    rw [hk hS,word_character q _ _ (hg hS).2.2.2 φ]
    exact h
  have hGiven := N42_1GivenChar.given_restrict_of_announced_chars hY hGm hRG hS K hχ
  have hS' : S=ᵐ[P] {ω | σ ω≠⊤} := hSae
  have hEqP : P.restrict S=P.restrict {ω | σ ω≠⊤} := Measure.restrict_congr_set hS'
  have hYactual : Y=ᵐ[P.restrict S] fun ω => (X ω).active q (h ω) (σ ω).toNNReal :=
    (ae_restrict_iff' (hRm.comap_le _ hS)).2 (hgeom.mono fun ω hg hs=>(hg hs).2.2.1)
  have hOrd : MeasurableSet {e : Event | (wordRead w e).ordered} := by
    let D := N2_3KK.encN w.left.length w.right.length ∘ wordRead w
    have hD := (N2_3KK.measurable_encN w.left.length w.right.length).comp (measurable_wordRead w)
    have he : {e : Event | (wordRead w e).ordered} =
        D ⁻¹' {v : InteractingSLE.Exist.Staged.WordData w.left.length w.right.length |
          IsOrderedForceWord v.1.1 v.1.2} := by
      ext e
      let v := wordRead w e
      have hL : v.left.length=w.left.length := List.length_ofFn
      have hR : v.right.length=w.right.length := List.length_ofFn
      change v.ordered ↔ IsOrderedForceWord (N2_3KK.encN w.left.length w.right.length v).1.1
        (N2_3KK.encN w.left.length w.right.length v).1.2
      rw [←hL,←hR,N2_3KK.encN_self]
      rfl
    rw [he]
    exact hD (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _)
  have hOr : ∀ᵐ z ∂(P.restrict S).map R, (wordRead w z).ordered := by
    apply (ae_map_iff hRm.aemeasurable hOrd).2
    exact (ae_restrict_iff' (hRm.comap_le _ hS)).2 (hgeom.mono fun ω hg hs=>(hg hs).2.1)
  have hKr : ∀ᵐ z ∂(P.restrict S).map R, K z=(wordRead w z).field q := by
    filter_upwards [hOr] with z ho
    have hP : IsProbabilityMeasure ((wordRead w z).field q) := by
      rw [← N4_1.coupled_snd' hq ho]
      haveI := N2_3KK.isProbabilityMeasure_coupled hq ho
      exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    change (if IsProbabilityMeasure (L (wordRead w z)) then L (wordRead w z) else Measure.dirac 0)=_
    rw [hLe _ ho,if_pos hP]
  refine ⟨R,hRm,hcan,hread,?_⟩
  rw [←hEqP]
  exact N20_0.given_kernel_congr (RMk.given_congr hGiven EventuallyEq.rfl hYactual) hKr

end IGBlueprint.Lib.N42_1ActiveClosedLaw

#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.exists_closed_active_given
