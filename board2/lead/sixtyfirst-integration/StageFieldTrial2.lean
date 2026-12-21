import IGBlueprint.Lib.N4_1SurvivingRewordHeights
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6PullCongr
import InteractingSLE.Spec.Supplement.GW2KM2StopLaw
import InteractingSLE.Spec.Supplement.LPTrace
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_2Axis


/-! At a finite closed stop, the upstream regular driver record and each
actual labelled stage-force image agree. The actual active field and
word therefore use the very same chart and Gaussian mean. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RecordField

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart QuantumZipper LQGMetric

/-- The Gaussian mean of the word recorded at the closed stop is exactly
that of the original labelled force points at the stop. -/
theorem record_mean_eq {κ : ℝ} {a : Stage} {w : Word} {T : ℝ≥0∞} {b : ℝ≥0 → ℝ}
    (hg : IsGoodStopPath κ w.xL w.xR w.ρL w.ρR T (a.W,a.life)
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b)
    (hW : Continuous a.W) (hL : ∀ i, Continuous (a.toDrive.left w i))
    (hR : ∀ i, Continuous (a.toDrive.right w i))
    {s : ℕ → ℝ≥0} (hs : ∀ n, (s n:ℝ≥0∞) < a.life)
    (hlim : Tendsto s atTop (𝓝 (min T a.life).toNNReal))
    {xLp xRp ρLp ρRp : ℕ → ℝ} (hxL : ∀ i : Fin w.left.length, xLp i = w.xL i)
    (hxR : ∀ i : Fin w.right.length, xRp i = w.xR i)
    (hρL : ∀ i : Fin w.left.length, ρLp i = w.ρL i)
    (hρR : ∀ i : Fin w.right.length, ρRp i = w.ρR i) :
    let R := recOf T (a.W,a.life)
    EqOn ((a.reword w (min T a.life).toNNReal).mean κ)
      (forceWord κ w.left.length w.right.length (fun i => markPosL (rdrv R) (rtime R) (xLp i))
        (fun j => markPos (rdrv R) (rtime R) (xRp j)) ρLp ρRp 0).mean H := by
  let R := recOf T (a.W,a.life)
  let t := (min T a.life).toNNReal
  let pL := fun i => markPosL (rdrv R) (rtime R) (xLp i)
  let pR := fun j => markPos (rdrv R) (rtime R) (xRp j)
  have hl (i : Fin w.left.length) : Tendsto (fun n => a.toDrive.left w i (s n)-a.W (s n)) atTop (𝓝 (pL i)) := by
    simpa only [pL,hxL] using hg.tendsto_left i hs hlim
  have hr (i : Fin w.right.length) : Tendsto (fun n => a.toDrive.right w i (s n)-a.W (s n)) atTop (𝓝 (pR i)) := by
    simpa only [pR,hxR] using hg.tendsto_right i hs hlim
  have hcl (i : Fin w.left.length) : pL i = a.toDrive.left w i t-a.W t :=
    tendsto_nhds_unique (hl i) (((hL i).sub hW).continuousAt.tendsto.comp hlim)
  have hcr (i : Fin w.right.length) : pR i = a.toDrive.right w i t-a.W t :=
    tendsto_nhds_unique (hr i) (((hR i).sub hW).continuousAt.tendsto.comp hlim)
  have horder : IsMarkOrder w.left.length w.right.length pL pR := by
    have hm (n : ℕ) := isMarkOrder_padPos hg.1 (hs n) pL pR
    refine ⟨fun i j hij hj => ?_,fun i hi => ?_,fun i j hij hj => ?_,fun i hi => ?_⟩
    · have hi : i < w.left.length := lt_of_le_of_lt hij hj
      apply le_of_tendsto_of_tendsto' (hl ⟨j,hj⟩) (hl ⟨i,hi⟩)
      intro n
      simpa [padPos,hi,hj] using (hm n).1 i j hij hj
    · apply le_of_tendsto_of_tendsto' (hl ⟨i,hi⟩) tendsto_const_nhds
      intro n
      simpa [padPos,hi] using (hm n).2.1 i hi
    · have hi : i < w.right.length := lt_of_le_of_lt hij hj
      apply le_of_tendsto_of_tendsto' (hr ⟨i,hi⟩) (hr ⟨j,hj⟩)
      intro n
      simpa [padPos,hi,hj] using (hm n).2.2.1 i j hij hj
    · apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hr ⟨i,hi⟩)
      intro n
      simpa [padPos,hi] using (hm n).2.2.2 i hi
  have hu := N4_1.mean_spec' κ (a.reword w t)
  rw [N4_1.reword_boundary_data,N4_1.reword_boundary_marks,← funext hcl,← funext hcr,← funext hρL,← funext hρR] at hu
  have he := eqOn_mean_forceWord κ ρLp ρRp 0 horder hu
  intro z hz
  simpa only [add_zero] using he (show z ∈ QuantumZipper.H from hz)

/-- The actual active field coincides with the field transported in the
regular closed driver record chart. -/
theorem active_eq_recField {κ : ℝ} {a : Stage} {w : Word} {T : ℝ≥0∞} {b : ℝ≥0 → ℝ}
    (hg : IsGoodStopPath κ w.xL w.xR w.ρL w.ρR T (a.W,a.life)
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b)
    (hW : Continuous a.W) (h0 : a.W 0 = 0) (h : HField) :
    a.active κ h (min T a.life).toNNReal = recField κ (recOf T (a.W,a.life)) h := by
  let R := recOf T (a.W,a.life)
  let t := (min T a.life).toNNReal
  have ht : rtime R = (t:ℝ) := rfl
  have he : EqOn a.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) := hg.eqOn_rpath le_rfl
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  have hInv : EqOn (a.unzip t) (fwdMapInv (rdrv R) (rtime R)) H := by
    intro z hz
    rw [ht]
    exact LP.fwdMapInv_eq_of_eqOn_Icc hc (continuous_rdrv R) hW0 (rdrv_zero R) t.coe_nonneg he hz
  have hLog (z : ℂ) : logDerivFwd a.toDrive.realDriver t z = logDerivFwd (rdrv R) (rtime R) z := by
    rw [ht]
    unfold logDerivFwd
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [Ito.fwdMap_congr_of_eqOn_of_le he hs.2]
  have hfields : a.active κ h t = pullAdd hWin (fwdMapInv (rdrv R) (rtime R))
      (fun z => chi κ * (logDerivFwd (rdrv R) (rtime R) (fwdMapInv (rdrv R) (rtime R) z)).im) h := by
    unfold Stage.active
    apply N4_6FieldRead.pullAdd_congr_on h hInv
    intro z hz
    dsimp only
    rw [hInv hz,hLog]
  rw [hfields]
  change pullAdd hWin (fwdMapInv (rdrv R) (rtime R)) (fun z => chi κ * N37_3.logTerm (rdrv R) (rtime R) z) h = recField κ R h
  rw [N37_3.pullAdd_eq_chartTransport (continuous_rdrv R) (rdrv_zero R) (rtime_nonneg R)]
  unfold recField
  rw [recChart_eq]
  rfl

end IGBlueprint.Lib.N42_1RecordField

#print axioms IGBlueprint.Lib.N42_1RecordField.record_mean_eq
#print axioms IGBlueprint.Lib.N42_1RecordField.active_eq_recField

/-! The closed stopped stage has a countable Borel code including the
actual trace. This also covers zero-length stopped stages whose record
keeps the original force labels. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1StageCode

open N2_3 InteractingSLE.Sec2.Assembly

/-- Driver, both families of forces, closed lifetime, and real and
imaginary trace coordinates. -/
abbrev Code := StageCode × InteractingSLE.Sec2.Assembly.PCode × InteractingSLE.Sec2.Assembly.PCode

theorem standardBorelSpace_code : StandardBorelSpace Code := by
  letI := standardBorelSpace_stageCode
  letI : StandardBorelSpace InteractingSLE.Sec2.Assembly.PCode := StandardBorelSpace.pi_countable
  infer_instance

def encode (a : Stage) : Code := (code a,enc (Complex.re ∘ a.η),enc (Complex.im ∘ a.η))

theorem measurable_encode : Measurable encode :=
  measurable_code.prodMk ((measurable_enc_comp fun t => Complex.continuous_re.measurable.comp
    (PathMeasurable.measurable_eta_at t)).prodMk (measurable_enc_comp fun t =>
      Complex.continuous_im.measurable.comp (PathMeasurable.measurable_eta_at t)))

/-- A total decoder, continuous on every code in all the time coordinates. -/
def decode (c : Code) : Stage := ⟨decodeDrive c.1,fun t => (regC c.2.1 t:ℂ)+(regC c.2.2 t:ℂ)*Complex.I⟩

theorem continuous_decode (c : Code) : Continuous (decode c).W ∧
    (∀ s i, Continuous ((decode c).V s i)) ∧ Continuous (decode c).η := by
  refine ⟨continuous_regC _,fun s i => continuous_regC _,?_⟩
  exact (Complex.continuous_ofReal.comp (continuous_regC _)).add
    ((Complex.continuous_ofReal.comp (continuous_regC _)).mul continuous_const)

theorem measurable_decode : Measurable decode := by
  have hm : Measurable fun c : Code => (decode c).η := by
    refine measurable_pi_iff.2 fun t => ?_
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_pi_apply t).comp (measurable_regC.comp measurable_snd.fst))).add
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply t).comp (measurable_regC.comp measurable_snd.snd))).mul_const _)
  have he : (fun c : Code => decide (Continuous (decode c).η)) = fun _ => true := by
    funext c
    exact decide_eq_true (continuous_decode c).2.2
  have hfl : Measurable fun c : Code => decide (Continuous (decode c).η) := by rw [he]; exact measurable_const
  apply StageLaw.measurable_of_comap
  exact (measurable_decodeDrive.comp measurable_fst).prodMk (hm.prodMk hfl)

/-- The code retains the actual complete stage on every continuous
sample, with no need for a positive lifetime or generated-path predicate. -/
theorem decode_encode {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (hη : Continuous a.η) : decode (encode a) = a := by
  have hD := decodeDrive_code ⟨hW,hV⟩
  have het : (decode (encode a)).η = a.η := by
    funext t
    change (regC (enc (Complex.re ∘ a.η)) t:ℂ)+(regC (enc (Complex.im ∘ a.η)) t:ℂ)*Complex.I = a.η t
    rw [regC_enc (Complex.continuous_re.comp hη),regC_enc (Complex.continuous_im.comp hη)]
    exact Complex.re_add_im _
  exact N2_3.stage_ext hD het

end IGBlueprint.Lib.N42_1StageCode

#print axioms IGBlueprint.Lib.N42_1StageCode.measurable_encode
#print axioms IGBlueprint.Lib.N42_1StageCode.measurable_decode
#print axioms IGBlueprint.Lib.N42_1StageCode.decode_encode

/-! Borel versions of the actual finite directed stage prefixes and full
paths. These use the frozen Curve.ofFun and are valid at capacity zero. -/

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory
open scoped NNReal Classical

namespace IGBlueprint.Lib.N42_1StageCurve

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Read the regularized actual trace at a variable observed time. -/
set_option maxHeartbeats 800000 in
theorem measurable_etaTime : Measurable fun p : Stage × ℝ≥0 => StageLaw.creg p.1.η p.2 := by
  have h (t : ℝ≥0) : Measurable fun a : Stage => StageLaw.creg a.η t :=
    (measurable_pi_apply t).comp (StageLaw.measurable_creg PathMeasurable.measurable_eta_at)
  exact (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_creg a.η) h).comp
    measurable_swap

/-- The actual stopped path at any finite recorded duration, with a
continuous representative on all samples of the Borel code. -/
def rawSegment (p : Stage × ℝ≥0) : RawCurve :=
  ⟨fun u => pt (StageLaw.creg p.1.η ((p.2:ℝ)*(u:ℝ)).toNNReal),
    OnePoint.continuous_coe.comp ((StageLaw.continuous_creg _).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.const_mul _)))⟩

theorem measurable_rawSegment : Measurable rawSegment := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact PathMeasurable.measurable_pt.comp (measurable_etaTime.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp
      ((NNReal.continuous_coe.measurable.comp measurable_snd).mul_const (u:ℝ)))))

def segment (a : Stage) (t : ℝ≥0) : Curve := Curve.ofRaw (rawSegment (a,t))

theorem measurable_segment : Measurable fun p : Stage × ℝ≥0 => segment p.1 p.2 :=
  CurveBorel.continuous_ofRaw.measurable.comp measurable_rawSegment

theorem segment_eq (a : Stage) (t : ℝ≥0) (hη : Continuous a.η) : segment a t = a.segment t := by
  unfold segment Stage.segment
  congr 1
  ext u
  rw [N1_2.ofFun_spec (f := fun x : ℝ => pt (a.η ((t:ℝ)*x).toNNReal))
    (OnePoint.continuous_coe.comp (hη.comp
      (continuous_real_toNNReal.comp (continuous_id.const_mul (t:ℝ))))).continuousOn u]
  simp [rawSegment,StageLaw.creg_eq hη]

/-- Read the same full directed path including an infinite hold. -/
theorem path_eq (a : Stage) (ha : a.generated) : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
  (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha)).symm

end IGBlueprint.Lib.N42_1StageCurve

#print axioms IGBlueprint.Lib.N42_1StageCurve.measurable_segment
#print axioms IGBlueprint.Lib.N42_1StageCurve.segment_eq
