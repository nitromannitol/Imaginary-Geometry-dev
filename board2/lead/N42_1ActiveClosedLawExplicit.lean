import IGBlueprint.Lib.N42_1ActiveAEGeometry
import IGBlueprint.Lib.N42_1ActiveKernelClose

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
  obtain ⟨E,hEm,hEr,hEl,hEq,r',hFil,hC'⟩ := exists_regular_driver (w:=w) (X:=X) (P:=P) (F:=F) (q:=q) (B:=B) (h:=h) hC hX hreg' r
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
    (nL:=w.left.length) (nR:=w.right.length) (xL:=w.xL) (xR:=w.xR) (ρL:=w.ρL) (ρR:=w.ρR)
    (ρLp:=ρL) (ρRp:=ρR) (xLp:=xL) (xRp:=xR) (T:=T)
    hq 0 P h E hEm hEr htr hC' hw.2 r' (htest.comp hX) hT' hρL hρR hxL hxR
  obtain ⟨R,hRG,hcan,hread,hτζ,hlim⟩ := exists_announced_event (P:=P) (w:=w) (X:=X) (E:=E) (s:=s) r hX hreg htest hT hEl hFil hT' hs hsup
  let G := annSigmaR hT' hs.1
  letI := mΩ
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
  let Y (ω : Ω) := recField q (recOf (T ω) (E ω)) (h ω)
  have hY : Measurable Y := (measurable_recField q).comp
    ((GW2Schedule.measurable_recOf_joint hEm hEr (htest.comp hX)).prodMk hC.2.1.2.1)
  let C (ω : Ω) := forceWord q w.left.length w.right.length
    (fun i=>markPosL (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xL i))
    (fun j=>markPos (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xR j)) ρL ρR 0
  have hgeo := ae_closed_geometry (q:=q) (P:=P) (w:=w) (X:=X) (B:=B) (E:=E) (T:=T) (R:=R) (s:=s) hw hreg' hEq hEl
    hC.2.1.1.2.2.2.2 hgood (hread.mono fun _ hr=>hr.1) hτζ hlim hxL hxR hρL hρR h
  have hgeom : ∀ᵐ ω∂P,ω∈S→(wordRead w (R ω)).ordered ∧
      Y ω=(X ω).active q (h ω) (σ ω).toNNReal ∧ EqOn ((wordRead w (R ω)).mean q) (C ω).mean H := by
    filter_upwards [hgeo,hSae] with ω hg he hs
    exact hg (he ▸ hs)
  have hχ (φ : HTest) : ∀ᵐ ω ∂P,ω∈S→
      P[fun ω' => Complex.exp (Complex.I*(Y ω' φ:ℂ))|G] ω=gaussCF (C ω) φ := by
    filter_upwards [hchar φ,hSae] with ω hc he hS
    have hfin : min (T ω) (E ω).2≠⊤ := by rw [hEl]; exact he ▸ hS
    have hh := hc hfin
    rw [zero_mul] at hh
    exact hh
  have hGiven := given_closed_active_character (P:=P) (G:=G) (R:=R) (S:=S) (Y:=Y) hq w hGm hRG hS hY C hgeom hχ
  have hEqP : P.restrict S=P.restrict {ω | σ ω≠⊤} := Measure.restrict_congr_set hSae
  exact ⟨R,hRm,hcan,hread,hEqP ▸ hGiven⟩

end IGBlueprint.Lib.N42_1ActiveClosedLaw

#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.exists_closed_active_given
