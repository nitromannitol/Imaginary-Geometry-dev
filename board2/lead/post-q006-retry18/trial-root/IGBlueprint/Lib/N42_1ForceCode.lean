import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N4_1Meas

/-! The integrated path certificate has a Borel read from the actual
closed driver and force coordinates. The Brownian term before life is
determined by the driver defect with zero Brownian coordinate; freeze
its continuous left limit at finite life. Use the already verified
parametrized canonical solution relation for the measurability test. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ForceCode
open InteractingSLE InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Staged InteractingSLE.Exist.Param12
open InteractingSLE.Sec2.Assembly2 (dec_enc_of_continuous)
open N2_3KK N42_1WordReads

variable {n m : ℕ}

/-- Killed state code with a zero Brownian coordinate. -/
def zeroCode (p : WordData n m × Stage) : XCode n m :=
  codeOf p.1.1.1 p.1.1.2 (fun (_ : ℝ≥0) (_ : Unit)=>0)
    (fun t _=>p.2.W t) (fun i t _=>p.2.V .left i t)
    (fun j t _=>p.2.V .right j t) (fun _=>p.2.life) ()

theorem measurable_zeroCode : Measurable (zeroCode : WordData n m × Stage→XCode n m) := by
  let P := WordData n m × Stage
  have hζ : Measurable fun p : P=>p.2.life := PathMeasurable.measurable_life.comp measurable_snd
  have hW (t : ℝ≥0) : Measurable (fun p : P=>p.2.W t) :=
    (N4_1Stage.measurable_W_at t).comp measurable_snd
  have hV (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable (fun p : P=>p.2.V s i t) :=
    (N2_3.measurable_drive_V_at s i t).comp (N2_3.measurable_toDrive.comp measurable_snd)
  have hxL (i : Fin n) : Measurable fun p : P=>p.1.1.1 i :=
    (measurable_pi_apply i).comp measurable_fst.fst.fst
  have hxR (i : Fin m) : Measurable fun p : P=>p.1.1.2 i :=
    (measurable_pi_apply i).comp measurable_fst.fst.snd
  have hKilled {X : ℝ≥0→P→ℝ} (hX : ∀ t,Measurable (X t)) {x₀ : P→ℝ} (hx : Measurable x₀) :
      Measurable fun p=>killedCode X (x₀ p) (fun p=>p.2.life) p := by
    refine measurable_pi_iff.2 fun i=>measurable_pi_iff.2 fun j=>?_
    unfold killedCode
    split_ifs
    · exact hx
    · exact Measurable.ite (measurableSet_lt measurable_const hζ) (hX _) measurable_const
  exact measurable_const.prodMk (hζ.prodMk
    ((hKilled hW measurable_const).prodMk ((measurable_pi_iff.2 fun i : Fin n=>hKilled (hV .left i.val) (hxL i)).prodMk
      (measurable_pi_iff.2 fun j : Fin m=>hKilled (hV .right j.val) (hxR j)))))

/-- Solve the original integrated driver equation for its Brownian
coordinate, before the actual lifetime. -/
def noise (k : ℝ) (p : WordData n m × Stage) (t : ℝ≥0) : ℝ :=
  (defect k p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 (zeroCode p) t).1/Real.sqrt k

theorem measurable_noise (k : ℝ) (t : ℝ≥0) :
    Measurable fun p : WordData n m × Stage=>noise k p t :=
  (((N2_3K.measurable_defectJ (nL:=n) (nR:=m) t).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_zeroCode)).fst).div_const _

def integratedCode (k : ℝ) (p : WordData n m × Stage) : XCode n m :=
  (enc (StageLaw.frzPath 0 p.2.life (noise k p)),(zeroCode p).2)

theorem measurable_integratedCode (k : ℝ) :
    Measurable (integratedCode k : WordData n m × Stage→XCode n m) := by
  have hB := measurable_frzPathJ (α:=WordData n m × Stage) (x₀:=0) measurable_const
    (PathMeasurable.measurable_life.comp measurable_snd)
    (measurable_pi_iff.2 fun t=>measurable_noise k t)
  exact (measurable_pi_iff.2 fun i=>measurable_pi_iff.2 fun j=>
    (measurable_pi_apply (dyad i j)).comp hB).prodMk measurable_zeroCode.snd

def validCode (k : ℝ) (p : WordData n m × Stage) : Prop :=
  integratedCode k p∈CRel k p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2

theorem measurableSet_validCode (k : ℝ) : MeasurableSet {p : WordData n m × Stage | validCode k p} :=
  ((measurable_const.prodMk measurable_fst).prodMk (measurable_integratedCode k))
    (N2_3K.measurableSet_paramCRelJ (nL:=n) (nR:=m))

/-- Decoded state coordinates read the original continuous, correctly
initialized stage before its own lifetime. -/
theorem zeroCode_reads {w : Word} {a : Stage} (ha : N2_3.Regular w a) :
    let p := (wdOf w,a)
    (∀ t : ℝ≥0,(t:ℝ≥0∞)<a.life→cw (zeroCode p) t=a.W t) ∧
    (∀ t : ℝ≥0,(t:ℝ≥0∞)<a.life→∀ i,cvL (zeroCode p) i t=a.toDrive.left w i t) ∧
    (∀ t : ℝ≥0,(t:ℝ≥0∞)<a.life→∀ j,cvR (zeroCode p) j t=a.toDrive.right w j t) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    exact dec_killedCode (Ω:=Unit) (X:=fun t _=>a.W t) (ζ:=fun _=>a.life) (ω:=())
      ha.2.2.1 ha.1.1.continuousOn ht
  · intro t ht i
    exact dec_killedCode (Ω:=Unit) (X:=fun t _=>a.toDrive.left w i t) (ζ:=fun _=>a.life) (ω:=())
      (ha.2.2.2.1 i) (ha.1.2.1 .left i).continuousOn ht
  · intro t ht j
    exact dec_killedCode (Ω:=Unit) (X:=fun t _=>a.toDrive.right w j t) (ζ:=fun _=>a.life) (ω:=())
      (ha.2.2.2.2 j) (ha.1.2.1 .right j).continuousOn ht

/-- The Borel certificate yields an actual integrated force path
on the stage (the postlife Brownian value is immaterial). -/
theorem path_of_validCode {k : ℝ} {w : Word} {a : Stage} (ha : N2_3.Regular w a)
    (hcode : validCode k (wdOf w,a)) :
    ∃ β : ℝ≥0→ℝ,IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i=>a.toDrive.left w i) (fun j=>a.toDrive.right w j) β a.life := by
  let p := (wdOf w,a)
  let C := integratedCode k p
  obtain ⟨hw,hL,hR⟩ := zeroCode_reads ha
  have hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (cw C) (cvL C) (cvR C) (cb C) a.life :=
    hcode.1.2.2
  refine ⟨cb C,isIntegratedSLEPath_congr hp ?_ (fun i=>?_) (fun j=>?_)
    (fun t ht=>(hw t ht).symm) (fun t ht i=>(hL t ht i).symm)
      (fun t ht j=>(hR t ht j).symm) (fun _ _=>rfl)⟩
  · exact ha.2.2.1.trans hp.isForcePath.w_zero.symm
  · exact (ha.2.2.2.1 i).trans (hp.isForcePath.vL_zero i).symm
  · exact (ha.2.2.2.2 j).trans (hp.isForcePath.vR_zero j).symm

/-- The actual integrated path passes the countable certificate. Its
given continuous Brownian trajectory is used only to verify the left
limit of the reconstructed driver term. -/
theorem validCode_of_path {k : ℝ} (hk : 0<k) {w : Word} {a : Stage}
    (ha : N2_3.Regular w a) {β : ℝ≥0→ℝ} (hβc : Continuous β)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i=>a.toDrive.left w i) (fun j=>a.toDrive.right w j) β a.life) :
    validCode k (wdOf w,a) := by
  let p := (wdOf w,a)
  let D := zeroCode p
  let C := integratedCode k p
  have h0w : cw D 0=a.W 0 := by
    change dec (killedCode (fun t (_ : Unit)=>a.W t) 0 (fun _=>a.life) ()) 0=_
    rw [dec_zero_of_const (killedCode_zero _ _ _ _),ha.2.2.1]
  have h0L (i : Fin w.left.length) : cvL D i 0=a.toDrive.left w i 0 := by
    change dec (killedCode (fun t (_ : Unit)=>a.toDrive.left w i t) (w.xL i) (fun _=>a.life) ()) 0=_
    rw [dec_zero_of_const (killedCode_zero _ _ _ _),ha.2.2.2.1 i]
  have h0R (j : Fin w.right.length) : cvR D j 0=a.toDrive.right w j 0 := by
    change dec (killedCode (fun t (_ : Unit)=>a.toDrive.right w j t) (w.xR j) (fun _=>a.life) ()) 0=_
    rw [dec_zero_of_const (killedCode_zero _ _ _ _),ha.2.2.2.2 j]
  obtain ⟨hw,hL,hR⟩ := zeroCode_reads ha
  have hb0 : ∀ t,cb D t=0 := by
    intro t
    change dec (enc (fun _ : ℝ≥0=>(0:ℝ))) t=0
    rw [dec_enc_of_continuous continuous_const]
  have hpred : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (cw D) (cvL D) (cvR D) β a.life :=
    isIntegratedSLEPath_congr hp h0w h0L h0R hw hL hR (fun _ _=>rfl)
  have hNoise : ∀ t : ℝ≥0,(t:ℝ≥0∞)<a.life→noise k p t=β t := by
    intro t ht
    have he := hpred.driverEq t ht
    simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul] at he
    unfold noise
    rw [defect_eq]
    change (cw D t-(Real.sqrt k*cb D t+
      (∑ i,w.ρL i*∫ s in (0:ℝ)..t,(cw D s.toNNReal-cvL D i s.toNNReal)⁻¹)+
      (∑ j,w.ρR j*∫ s in (0:ℝ)..t,(cw D s.toNNReal-cvR D j s.toNNReal)⁻¹)))/Real.sqrt k=β t
    rw [hb0,he]
    field_simp [Real.sqrt_pos.2 hk |>.ne']
    ring
  have hNoise0 : noise k p 0=0 := by
    unfold noise
    rw [defect_eq]
    simp [D,zeroCode,codeOf,cw,cb,dec_zero_of_const (killedCode_zero _ _ _ _),dec_enc_of_continuous continuous_const]
  have hNc : ContinuousOn (noise k p) {t : ℝ≥0 | (t:ℝ≥0∞)<a.life} :=
    hβc.continuousOn.congr (fun t ht=>hNoise t ht)
  have hLim (t : ℝ≥0) (ht : 0<t) (he : (t:ℝ≥0∞)=a.life) :
      ∃ l,Tendsto (noise k p) (𝓝[<] t) (𝓝 l) := by
    refine ⟨β t,?_⟩
    refine hβc.continuousAt.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hNoise s (he ▸ ENNReal.coe_lt_coe.2 hs)).symm
  obtain ⟨hFrozen,_,hFrozenRead,_⟩ := StageLaw.frzVal_spec hNc (fun _=>hNoise0) hLim
  have hB (t : ℝ≥0) (ht : (t:ℝ≥0∞)<a.life) : cb C t=β t := by
    change dec (enc (StageLaw.frzPath 0 a.life (noise k p))) t=_
    rw [dec_enc_of_continuous (StageLaw.continuous_frzPath _ _ _),StageLaw.frzPath_eq hFrozen,
      hFrozenRead _ ht,hNoise _ ht]
  have hGood : Good C := by
    refine ⟨fun T=>uc_enc (StageLaw.continuous_frzPath _ _ _).continuousOn,fun n l hlt=>⟨?_,fun i=>?_,fun j=>?_⟩⟩
    · exact uc_killedCode (Ω:=Unit) (X:=fun t _=>a.W t) (ζ:=fun _=>a.life) (ω:=())
      ha.2.2.1 ha.1.1.continuousOn hlt
    · exact uc_killedCode (Ω:=Unit) (X:=fun t _=>a.toDrive.left w i t) (ζ:=fun _=>a.life) (ω:=())
      (ha.2.2.2.1 i) (ha.1.2.1 .left i).continuousOn hlt
    · exact uc_killedCode (Ω:=Unit) (X:=fun t _=>a.toDrive.right w j t) (ζ:=fun _=>a.life) (ω:=())
      (ha.2.2.2.2 j) (ha.1.2.1 .right j).continuousOn hlt
  have hPred : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (cw C) (cvL C) (cvR C) (cb C) (cζ C) :=
    isIntegratedSLEPath_congr hp h0w h0L h0R hw hL hR hB
  have hLimThr : LimThr w.ρL w.ρR C := by
    intro h0 hfin
    let T := a.life.toNNReal
    have hTζ : (T:ℝ≥0∞)=a.life := ENNReal.coe_toNNReal hfin.ne
    have hT : 0<T := ENNReal.toNNReal_pos h0.ne' hfin.ne
    let F (t : ℝ≥0) := (a.W t,fun i=>a.toDrive.left w i t,fun j=>a.toDrive.right w j t)
    have hFc : Continuous F := ha.1.1.prodMk
      ((continuous_pi fun i : Fin w.left.length=>ha.1.2.1 .left i.val).prodMk (continuous_pi fun j : Fin w.right.length=>ha.1.2.1 .right j.val))
    have hlim : Tendsto F (𝓝[<] T) (𝓝 (F T)) := hFc.continuousAt.continuousWithinAt
    have hThreshold := hp.isForcePath.threshold_of_tendsto hT hTζ hlim
    have htend : Tendsto (fun t=>(cw C t,fun i=>cvL C i t,fun j=>cvR C j t)) (𝓝[<] T) (𝓝 (F T)) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htl : (t:ℝ≥0∞)<a.life := hTζ ▸ ENNReal.coe_lt_coe.2 ht
      change F t=(cw D t,fun i=>cvL D i t,fun j=>cvR D j t)
      rw [hw t htl,funext (hL t htl),funext (hR t htl)]
      rfl
    have hEq := lim_eq_of_tendsto (x:=C) hT (show (T:ℝ≥0∞)=cζ C from hTζ) htend
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨h1,h2,h3⟩ := hEq
    rw [h1,h2,h3]
    exact hThreshold
  have hCanon : Canon w.xL w.xR C := by
    intro n l
    constructor
    · intro h0
      simp [C,integratedCode,zeroCode,codeOf,killedCode,h0,p,wdOf]
    · intro h0 hlt
      change ¬(dyad n l:ℝ≥0∞)<a.life at hlt
      simp [C,integratedCode,zeroCode,codeOf,killedCode,h0,hlt,p,wdOf]
  exact ⟨⟨hGood,hLimThr,hPred⟩,hCanon⟩

end IGBlueprint.Lib.N42_1ForceCode

#print axioms IGBlueprint.Lib.N42_1ForceCode.measurableSet_validCode
#print axioms IGBlueprint.Lib.N42_1ForceCode.path_of_validCode

#print axioms IGBlueprint.Lib.N42_1ForceCode.validCode_of_path
