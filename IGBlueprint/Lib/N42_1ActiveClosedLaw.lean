import IGBlueprint.Lib.N42_1ActiveAEGeometry
import IGBlueprint.Lib.N42_1ActiveConclude

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ActiveClosedLaw

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW2KM2
open N42_1LaunchClosedLaw N42_1Announced N42_1RegularDriver N42_1RecordField

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-! The last step is a separate statement, so that none of the constructions
of the driver, announcing sequence or history is unfolded inside it. -/
section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} {w : Word}
    {X : Ω→Stage} {B : ℝ≥0→Ω→ℝ} {E : Ω→(ℝ≥0→ℝ)×ℝ≥0∞}
    {T : Ω→ℝ≥0∞} {R : Ω→Event} {s : ℕ→Ω→ℝ≥0}

private theorem close_from_reads [IsProbabilityMeasure P] (hq : 0 < q)
    (hw : w.ready)
    (hreg : ∀ᵐ ω∂P,N2_3.Regular w (X ω))
    (hEq : ∀ᵐ ω∂P,(E ω).1=(X ω).W) (hEl : ∀ ω,(E ω).2=(X ω).life)
    (hpath : ∀ᵐ ω∂P,IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
      (fun i=>(X ω).toDrive.left w i) (fun i=>(X ω).toDrive.right w i) (fun t=>B t ω) (X ω).life)
    (hgood : ∀ᵐ ω∂P,∀ t : ℝ≥0∞,min t (E ω).2≠⊤→
      IsGoodStopPath q w.xL w.xR w.ρL w.ρR t (E ω)
      (fun i=>(X ω).toDrive.left w i) (fun i=>(X ω).toDrive.right w i) (fun t=>B t ω))
    (hread : ∀ᵐ ω∂P,stage (R ω)=(if min (T ω) (X ω).life=⊤ then X ω else RootData.stopped (X ω) (min (T ω) (X ω).life).toNNReal))
    (hτζ : ∀ n,∀ᵐ ω∂P,(stopSeqR T s n ω:ℝ≥0∞)<(X ω).life)
    (hlim : ∀ᵐ ω∂P,Tendsto (fun n=>(stopSeqR T s n ω:ℝ≥0∞)) atTop (𝓝 (min (T ω) (X ω).life)))
    {xL xR ρL ρR : ℕ→ℝ} (hxL : ∀ i : Fin w.left.length,xL i=w.xL i)
    (hxR : ∀ i : Fin w.right.length,xR i=w.xR i)
    (hρL : ∀ i : Fin w.left.length,ρL i=w.ρL i)
    (hρR : ∀ i : Fin w.right.length,ρR i=w.ρR i)
    (h : Ω → HField)
    (hY : Measurable fun ω => recField q (recOf (T ω) (E ω)) (h ω))
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) (hR : Measurable[G] R)
    (hχ : letI := mΩ
          ∀ φ : HTest, ∀ᵐ ω ∂P, min (T ω) (E ω).2 ≠ ⊤ →
            P[fun x => Complex.exp (Complex.I * (recField q (recOf (T x) (E x)) (h x) φ : ℂ)) | G] ω =
            gaussCF (forceWord q w.left.length w.right.length
                (fun i=>markPosL (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xL i))
                (fun j=>markPos (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xR j)) ρL ρR (0 * QuantumZipper.chiC q)) φ) :
    letI := mΩ
    let σ := fun ω => min (T ω) (X ω).life
    Given (P.restrict {ω | σ ω ≠ ⊤}) R
      (fun ω => (X ω).active q (h ω) (σ ω).toNNReal)
      (fun e => (wordRead w e).field q) := by
  letI := mΩ
  let σ := fun ω => min (T ω) (X ω).life
  let Y := fun ω => recField q (recOf (T ω) (E ω)) (h ω)
  let C := fun ω => forceWord q w.left.length w.right.length
        (fun i=>markPosL (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xL i))
        (fun j=>markPos (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xR j)) ρL ρR 0
  have hσ : ∀ᵐ ω ∂P, (stage (R ω)).life = σ ω := by
    filter_upwards [hread] with ω he
    change stage (R ω) = (if σ ω = ⊤ then X ω else RootData.stopped (X ω) (σ ω).toNNReal) at he
    rw [he]
    by_cases hf : σ ω = ⊤
    · have hl : (X ω).life = ⊤ := top_unique (hf ▸ (show σ ω ≤ (X ω).life from min_le_right _ _))
      rw [if_pos hf, hl, hf]
    · rw [if_neg hf]
      exact ENNReal.coe_toNNReal hf
  have hg := ae_closed_geometry (P:=P) (q:=q) (w:=w) (X:=X) (B:=B) (E:=E)
    (T:=T) (R:=R) (s:=s) hw hreg hEq hEl hpath hgood hread hτζ hlim hxL hxR hρL hρR h
  refine given_on_finite_record (P:=P) (G:=G) (R:=R) (σ:=σ) (Y:=Y)
    (A:=fun ω => (X ω).active q (h ω) (σ ω).toNNReal) hq w hG hR hσ hY C hg ?_
  intro φ
  filter_upwards [hχ φ] with ω he hf
  have hfin : min (T ω) (E ω).2 ≠ ⊤ := by rw [hEl ω]; exact hf
  have hh := he hfin
  rw [zero_mul] at hh
  exact hh
end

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
  let r : RecordedDrive w X := N2_2.recordedDrive_of_coupling hC
  let T : Ω→ℝ≥0∞ := test ∘ X
  let σ := fun ω => min (T ω) (X ω).life
  have hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω) ∧ 0<(X ω).life := by
    filter_upwards [hfg,hC.2.1.1.2.2.2.2] with ω hg hp
    exact ⟨⟨hg.1,hg.2,hp.isForcePath.w_zero,hp.isForcePath.vL_zero,hp.isForcePath.vR_zero⟩,
      pos_iff_ne_zero.2 fun he => hw.2 (hp.isForcePath.threshold_of_eq_zero he)⟩
  have hT : IsStoppingTime (driveInfo P w X r) T :=
    N42_1ClosedRead.stoppingTime_of_own_test r hX hreg htest hRule
  have hreg' : ∀ᵐ ω ∂P,N2_3.Regular w (X ω) := hreg.mono fun _ hg=>hg.1
  refine (exists_regular_driver (w:=w) (X:=X) (P:=P) (F:=F) (q:=q) (B:=B) (h:=h) hC hX hreg' r).elim ?_
  intro E hE
  have hEm := hE.1
  have hEr := hE.2.1
  have hEl := hE.2.2.1
  have hEq := hE.2.2.2.1
  refine hE.2.2.2.2.elim ?_
  intro r' hr'
  have hFil := hr'.1
  have hC' := hr'.2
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
  have hActive := N42_1ActiveAnnounced.exists_closed_active_character
    (nL:=w.left.length) (nR:=w.right.length) (xL:=w.xL) (xR:=w.xR) (ρL:=w.ρL) (ρR:=w.ρR)
    (ρLp:=ρL) (ρRp:=ρR) (xLp:=xL) (xRp:=xR) (T:=T)
    (Ω:=Ω) (κ:=q) (h':=h) (𝓕:=usualAugmentation F P)
    (VL:=fun i t ω => (X ω).toDrive.left w i t) (VR:=fun i t ω => (X ω).toDrive.right w i t) (B:=B)
    hq 0 P h E hEm hEr htr hC' hw.2 r' (htest.comp hX) hT' hρL hρR hxL hxR
  refine hActive.elim ?_
  intro s hseq
  refine hseq.elim ?_
  intro hs hex
  refine hex.elim ?_
  intro R' hR'
  have hsup := hR'.2.1
  have hchar := hR'.2.2.2
  have hEv := exists_announced_event (P:=P) (w:=w) (X:=X) (E:=E) (s:=s) (G':=drivingFiltration P r')
    (test:=test) r hX hreg htest hT hEl hFil hT' hs hsup
  refine hEv.elim ?_
  intro R herr
  have hRG := herr.1
  have hcan := herr.2.1
  have hread := herr.2.2.1
  have hτζ := herr.2.2.2.1
  have hlim := herr.2.2.2.2
  have hgood := ae_isGoodStopPath_all (Q:=P) (E:=E) (κ:=q) (xL:=w.xL) (xR:=w.xR)
    (ρL:=w.ρL) (ρR:=w.ρR) hq hEr hC'.1 hw.2
  have hY : Measurable fun ω => recField q (recOf (T ω) (E ω)) (h ω) :=
    Measurable.comp (g := Function.uncurry (recField q))
      (f := fun ω => (recOf (T ω) (E ω), h ω)) (measurable_recField q)
      ((GW2Schedule.measurable_recOf_joint hEm hEr (htest.comp hX)).prodMk hC.2.1.2.1)
  refine ⟨R,hRG.mono (annSigmaR_le hT' hs.1) le_rfl,hcan,hread,?_⟩
  exact close_from_reads (P:=P) (X:=X) (B:=B) (w:=w) (q:=q)
    (T:=T) (E:=E) (R:=R) (s:=s) (G:=annSigmaR hT' hs.1)
    (xL:=xL) (xR:=xR) (ρL:=ρL) (ρR:=ρR) hq hw hreg' hEq hEl
    hC.2.1.1.2.2.2.2 hgood (hread.mono fun _ hr => hr.1) hτζ hlim
    hxL hxR hρL hρR h hY (annSigmaR_le hT' hs.1) hRG hchar

end IGBlueprint.Lib.N42_1ActiveClosedLaw

