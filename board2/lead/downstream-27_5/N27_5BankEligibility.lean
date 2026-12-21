import IGBlueprint.Lib.N27_5BankCharts
import IGBlueprint.Lib.N27_5IndividualWindow
import IGBlueprint.Lib.RationalBallCover

/-! Eligibility of a fixed-angle, fixed-radius chart is an earlier
record event, tested by a countable dense set and a deterministic
compact ball. Every actual finite old bank has one such chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical N25Bank

namespace IGBlueprint.Lib.N27_5BankEligibility
open N27_5BankCharts N22_1 N20_0

def radius (n : ℕ) : ℝ := 1/((n:ℝ)+2)

theorem radius_pos (n : ℕ) : 0<radius n := by unfold radius;positivity
theorem radius_le_one (n : ℕ) : radius n≤1 := by
  unfold radius
  apply (div_le_iff₀ (by positivity)).2
  linarith [Nat.cast_nonneg (α:=ℝ) n]

def buffer (j : ℚ×ℚ×ℚ) : Set ℂ := closedBall (N14_1.ctr j) j.2.2

/-- Any genuine exterior bank at an actual compact prefix admits a
small fixed member of the countable buffer and radius family. -/
theorem exists_small_bank {e : PlaneRay} {q α : ℝ} {U : Window} (z : ℂ)
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (hK : IsCompact (e.trace q))
    (hTrace : (fun w=>w+z) '' e.trace q⊆points U) :
    ∃ n j,buffer j⊆points U ∧ MapsTo (actual e q z α) (halfDisk (radius n)) (buffer j) := by
  obtain ⟨y,hy,hLim⟩ := real_limit z hf hK 0
  obtain ⟨j,hr,hj,hMem⟩ := N14_1.exists_rat_ball U.isOpen (hTrace hy)
  have he := hLim.eventually (isOpen_ball.mem_nhds hMem)
  obtain ⟨ε,hε,hεMap⟩ := Metric.mem_nhdsWithin_iff.1 he
  obtain ⟨n,hn⟩ := exists_nat_gt ε⁻¹
  have hlt : radius n<ε := by
    unfold radius
    apply (div_lt_iff₀ (by positivity)).2
    have hn' : (1:ℝ)*ε⁻¹<(n:ℝ) := by simpa using hn
    have h := (mul_inv_lt_iff₀ hε).1 hn'
    nlinarith [mul_pos hε (show (0:ℝ)<2 by norm_num)]
  refine ⟨n,j,hj,fun w hw=>ball_subset_closedBall (hεMap ⟨?_,hw.1⟩)⟩
  simpa using ball_subset_ball hlt.le hw.2

/-- The exact Borel fixed bank chart and its earlier-record eligibility
event. On this event the chart property is true for the actual
surviving window and the Borel version agrees pointwise throughout
the half-disk with the actual exterior coordinate. -/
theorem exists_eligible_reader {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} (z : ℂ) (q α : ℝ) (n : ℕ) (j : ℚ×ℚ×ℚ)
    (hJ : buffer j⊆points U) {R : Ω→ℝ×PlaneRay} (hR : AEMeasurable R P)
    (hGood : ∀ᵐ x∂P,(R x).1=q→
      (R x).2∈PrefixRegular ∧ (R x).2.geometricTo q ∧
      (R x).2.absolute q=(R x).2 ∧ IsCompact ((R x).2.trace q)) :
    let G := readSigma P R
    let A := N27_5IndividualWindow.read U z∘R
    ∃ E : Set Ω,∃ f : Ω→ℂ→ℂ,MeasurableSet[G] E ∧ Recorded P G f ∧
      (∀ᵐ x∂P,x∈E ↔ (R x).1=q ∧
        MapsTo (actual (R x).2 q z α) (halfDisk (radius n)) (buffer j)) ∧
      ∀ᵐ x∂P,x∈E→BankChartHyp[points (A x),radius n,f x] ∧
        EqOn (f x) (actual (R x).2 q z α) (halfDisk (radius n)) := by
  intro G A
  obtain ⟨F,hF,hEq⟩ := exists_read q z α
  let R' := hR.mk R
  have hRead : Measurable[G] R' := by
    intro S hS
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨hR.measurable_mk hS,R ⁻¹' S,⟨S,hS,rfl⟩,?_⟩
    filter_upwards [hR.ae_eq_mk] with x hx
    simp only [mem_preimage,hx]
  let f (x : Ω) := F (R' x).2
  have hFm : Measurable[G] f := hF.comp (measurable_snd.comp hRead)
  let S := halfDisk (radius n)
  obtain ⟨C,hC,hCS,hSC⟩ := TopologicalSpace.exists_countable_dense_subset S
  letI : Countable C := hC.to_subtype
  let E : Set Ω := {x | (R' x).1=q ∧ ∀ w : C,f x w∈buffer j}
  have hEm : MeasurableSet[G] E := by
    letI := G
    refine (measurable_fst.comp hRead (measurableSet_singleton q)).inter ?_
    exact measurableSet_setOfPred.2 (Measurable.forall fun w : C=>measurableSet_setOfPred.1
      (((measurable_pi_apply (w:ℂ)).comp hFm) isClosed_closedBall.measurableSet))
  have hRecorded : Recorded P G f := ⟨(hFm.mono (N21_3.readSigma_le P R) le_rfl).aemeasurable,
    fun B hB=>⟨f ⁻¹' B,hFm hB,ae_of_all _ fun _=>Iff.rfl⟩⟩
  have hE : ∀ᵐ x∂P,x∈E ↔ (R x).1=q ∧ MapsTo (actual (R x).2 q z α) S (buffer j) := by
    filter_upwards [hR.ae_eq_mk,hGood] with x hR' hx
    change R x=R' x at hR'
    constructor
    · rintro ⟨ht,hValues⟩
      have ht' : (R x).1=q := by rw [hR'];exact ht
      obtain ⟨hReg,hGeo,_,_⟩ := hx ht'
      have hEq' : EqOn (f x) (actual (R x).2 q z α) S := by
        intro w hw
        change F (R' x).2 w=_
        rw [←hR']
        exact hEq _ hReg hGeo ⟨hw.1,ball_subset_ball (radius_le_one n) hw.2⟩
      have hDiff := (actual_geometry z (hGeo.2.2.2 _ le_rfl).2.1.1 (radius_le_one n)).1
      have hClosed : IsClosed ((fun w : S=>actual (R x).2 q z α w) ⁻¹' buffer j) :=
        isClosed_closedBall.preimage (continuousOn_iff_continuous_restrict.1 hDiff.continuousOn)
      have hMap : MapsTo (actual (R x).2 q z α) S (buffer j) := by
        intro w hw
        have hCL : w∈closure C := hSC hw
        have hScl : (⟨w,hw⟩ : S)∈closure (Subtype.val ⁻¹' C) := by
          rw [closure_subtype,show Subtype.val '' (Subtype.val ⁻¹' C : Set S)=C from by
            rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.2 hCS]]
          exact hCL
        exact (closure_minimal (show Subtype.val ⁻¹' C ⊆ _ from fun v hv=>
          hEq' v (hCS hv) ▸ hValues ⟨v,hv⟩) hClosed) hScl
      exact ⟨ht',hMap⟩
    · rintro ⟨ht,hMap⟩
      refine ⟨by rw [←hR'];exact ht,?_⟩
      intro w
      obtain ⟨hReg,hGeo,_,_⟩ := hx ht
      have hw := hCS w.2
      change F (R' x).2 w∈buffer j
      rw [←hR',hEq _ hReg hGeo ⟨hw.1,ball_subset_ball (radius_le_one n) hw.2⟩]
      exact hMap hw
  refine ⟨E,f,hEm,hRecorded,hE,?_⟩
  filter_upwards [hE,hGood,hR.ae_eq_mk] with x hx hG hR'
  intro hEligible
  obtain ⟨ht,hMap⟩ := hx.1 hEligible
  obtain ⟨hReg,hGeo,hStop,hK⟩ := hG ht
  have hf := (hGeo.2.2.2 _ le_rfl).2.1.1
  have hBank := actual_bank z hf hK (radius_pos n) (radius_le_one n) (hMap.mono_right hJ)
  have hA : points (A x)=points U\(fun w=>w+z) '' (R x).2.trace q := by
    change points (N27_5IndividualWindow.read U z (R x))=_
    calc
      points (N27_5IndividualWindow.read U z (R x))=
          points (N27_5IndividualWindow.read U z (q,(R x).2.absolute q)) :=
        congrArg (fun r=>points (N27_5IndividualWindow.read U z r)) (Prod.ext ht hStop.symm)
      _= _ := N27_5IndividualWindow.points_read_absolute U z q hReg.1.1.2 hK.isClosed
  have he : EqOn (f x) (actual (R x).2 q z α) S := by
    intro w hw
    change F (R' x).2 w=_
    rw [←hR']
    exact hEq _ hReg hGeo ⟨hw.1,ball_subset_ball (radius_le_one n) hw.2⟩
  rw [←hA] at hBank
  refine ⟨⟨hBank.1,hBank.2.1.congr he,hBank.2.2.1.congr he.symm,
    hBank.2.2.2.1.congr he.symm,?_⟩,he⟩
  intro a ha L hL hLc
  filter_upwards [hBank.2.2.2.2 a ha L hL hLc,self_mem_nhdsWithin (s:=S)] with w hw hwS
  simpa [he hwS] using hw

end IGBlueprint.Lib.N27_5BankEligibility

#print axioms IGBlueprint.Lib.N27_5BankEligibility.exists_small_bank
#print axioms IGBlueprint.Lib.N27_5BankEligibility.exists_eligible_reader
