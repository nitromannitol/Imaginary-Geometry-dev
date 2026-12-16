import IGBlueprint.Lib.N1_1LiftSet
import IGBlueprint.Lib.StageLaw
import InteractingSLE.Spec.Supplement.GB6CoordBMeasLocal
import InteractingSLE.Spec.Supplement.GB6LifeBase
import InteractingSLE.Spec.Sec2.MartingaleFinalGeom
import InteractingSLE.Spec.Sec2.T24BrImage
import InteractingSLE.Spec.Sec7.R7Aux131Good

/-!
# Node 1.1, step 2: the stage of a curve (IG.tex 233-262)

On a measurable set `E` of curves whose path `cf c` is a driven curve, the stage of a curve is
read off measurably:
* the driver `WE E c` is Leo's canonical driver `segDriver (cf c)` in the capacity clock
  (`drivenDriver`, measurable on `E` by `measurable_indicator_drivenDriver`), regularized to be
  continuous for every curve;
* the mark `VE E x c` is the geometric image `rightImg` of `x` under the real Loewner flow of the
  driver ("the infimum of `g_t(y)` over untouched rationals `y > x`", IG.tex 255-259), measurable
  by `measurable_rightImg_realPath`;
* the trace is `ctrace` of the drive, Leo's Borel reconstruction (`StageLaw.ctrace`);
* the lifetime is `⊤` (infinite capacity is proved later, IG.tex 320, 351-353).

`measurable_stageE`: the stage map is measurable. For a curve of `E` with infinite capacity
lifetime: the driver is `segDriver (cf c)` (`WE_eq`), the stage is generated (`generated_stageE`),
frozen for the word `one .right x ρ` (`frozen_stageE`) and transports its mark (`transports_stageE`).
`exists_measurable_ae` gives the measurable set `E` from an almost sure statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
  InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.StageLaw (reg continuous_reg reg_eq measurable_reg ctrace measurable_creg
  continuous_creg generated_ctrace measurable_of_comap)

/-! ### A measurable set from an almost sure statement -/

theorem exists_measurable_ae {μ : Measure Curve} {P : Curve → Prop} (h : ∀ᵐ c ∂μ, P c) :
    ∃ E : Set Curve, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ c ∈ E, P c := by
  refine ⟨(toMeasurable μ {c | ¬P c})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_,
    fun c hc => by_contra fun hn => hc (subset_toMeasurable _ _ hn)⟩
  rw [compl_compl, measure_toMeasurable]
  exact ae_iff.1 h

/-! ### The driver -/

theorem measurable_cf (u : ℝ) : Measurable fun c : Curve => cf c u :=
  measurable_value.comp (measurable_run _)

/-- The driver read off a curve: Leo's canonical driver of `cf c` on `E`, and `0` off `E`. -/
def drvE (E : Set Curve) (t : ℝ≥0) (c : Curve) : ℝ :=
  E.indicator (Supp8.GB6.CoordB.drivenDriver (fun c : Curve => cf c) t) c

theorem measurable_drvE {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (t : ℝ≥0) : Measurable (drvE E t) :=
  Supp8.GB6.CoordB.measurable_indicator_drivenDriver hE hd
    (fun u _ => (measurable_cf u).indicator hE) t

/-- The continuous driver of the stage. -/
def WE (E : Set Curve) (c : Curve) : ℝ≥0 → ℝ := reg fun t => drvE E t c

theorem continuous_WE (E : Set Curve) (c : Curve) : Continuous (WE E c) := continuous_reg _

theorem measurable_WE {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) : Measurable (WE E) :=
  measurable_reg (X := fun t c => drvE E t c) (measurable_drvE hE hd)

theorem measurable_WE_at {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (t : ℝ≥0) : Measurable fun c => WE E c t :=
  (measurable_pi_apply t).comp (measurable_WE hE hd)

theorem drvE_eq {E : Set Curve} {c : Curve} (hcE : c ∈ E) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < capLife (cf c)) : drvE E t c = segDriver (cf c) t := by
  rw [drvE, indicator_of_mem hcE]
  exact Supp8.GB6.CoordB.drivenDriver_eq ht

/-- With infinite capacity lifetime the driver of the stage is the canonical driver. -/
theorem WE_eq {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hd : IsDrivenCurve (cf c))
    (hL : capLife (cf c) = ⊤) : WE E c = segDriver (cf c) := by
  have e : (fun t => drvE E t c) = segDriver (cf c) :=
    funext fun t => drvE_eq hcE (by rw [hL]; exact ENNReal.coe_lt_top)
  rw [WE, e, reg_eq (hd.continuous_segDriver_of_capLife_eq_top hL)]

theorem WE_zero {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hd : IsDrivenCurve (cf c))
    (hL : capLife (cf c) = ⊤) : WE E c 0 = 0 := by
  rw [WE_eq hcE hd hL]
  exact hd.segDriver_spec.1

/-! ### The mark -/

/-- The image of the mark `x` under the real Loewner flow of the driver. -/
def VE (E : Set Curve) (x : ℝ) (c : Curve) (t : ℝ≥0) : ℝ :=
  rightImg (fun s : ℝ => WE E c s.toNNReal) x t

theorem continuous_WE_real (E : Set Curve) (c : Curve) :
    Continuous fun s : ℝ => WE E c s.toNNReal :=
  (continuous_WE E c).comp continuous_real_toNNReal

theorem isForcePath_VE (E : Set Curve) (x : ℝ) (c : Curve) :
    MartChar.IsForcePath (WE E c) (VE E x c) := by
  have h := MartChar.isForcePath_rightImg (continuous_WE_real E c) x
  simp only [Real.toNNReal_coe] at h
  exact h

theorem continuous_VE (E : Set Curve) (x : ℝ) (c : Curve) : Continuous (VE E x c) :=
  (isForcePath_VE E x c).1

theorem measurable_VE_at {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) (t : ℝ≥0) : Measurable fun c => VE E x c t :=
  MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 _ le_rfl)
    (W := fun t c => WE E c t) (fun t => measurable_WE_at hE hd t)
    (fun c => continuous_WE E c) x t

/-! ### The stage -/

open Classical in
/-- The drive of a curve: driver, one right mark, infinite lifetime. -/
def driveE (E : Set Curve) (x : ℝ) (c : Curve) : Drive where
  W := WE E c
  V := fun s i => if s = .right ∧ i = 0 then VE E x c else fun _ => 0
  life := ⊤

/-- The stage of a curve. -/
def stageE (E : Set Curve) (x : ℝ) (c : Curve) : Stage :=
  { toDrive := driveE E x c, η := ctrace (driveE E x c) }

theorem driveE_right (E : Set Curve) (x : ℝ) (c : Curve) :
    (driveE E x c).V .right 0 = VE E x c := by
  simp [driveE]

theorem continuous_driveE_V (E : Set Curve) (x : ℝ) (c : Curve) (s : Side) (i : ℕ) :
    Continuous ((driveE E x c).V s i) := by
  classical
  show Continuous (if s = .right ∧ i = 0 then VE E x c else fun _ => 0)
  split_ifs
  · exact continuous_VE E x c
  · exact continuous_const

theorem measurable_driveE {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) : Measurable (driveE E x) := by
  classical
  have hV : Measurable fun c => (driveE E x c).V := by
    refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_
    by_cases h : s = .right ∧ i = 0
    · have e : (fun c => (driveE E x c).V s i) = VE E x := funext fun c => by
        show (if s = .right ∧ i = 0 then VE E x c else fun _ => 0) = _
        rw [if_pos h]
      rw [e]
      exact measurable_pi_iff.2 (measurable_VE_at hE hd x)
    · have e : (fun c => (driveE E x c).V s i) = fun _ => fun _ => 0 := funext fun c => by
        show (if s = .right ∧ i = 0 then VE E x c else fun _ => 0) = _
        rw [if_neg h]
      rw [e]
      exact measurable_const
  have hdec : Measurable fun c => decide (Continuous (driveE E x c).W ∧
      ∀ s i, Continuous ((driveE E x c).V s i)) := by
    have e : (fun c => decide (Continuous (driveE E x c).W ∧
        ∀ s i, Continuous ((driveE E x c).V s i))) = fun _ => true :=
      funext fun c => decide_eq_true ⟨continuous_WE E c, continuous_driveE_V E x c⟩
    rw [e]
    exact measurable_const
  refine measurable_of_comap ?_
  exact (measurable_WE hE hd).prodMk (hV.prodMk
    ((show Measurable fun c => (driveE E x c).life from measurable_const).prodMk hdec))

theorem measurable_stageE {E : Set Curve} (hE : MeasurableSet E)
    (hd : ∀ c ∈ E, IsDrivenCurve (cf c)) (x : ℝ) : Measurable (stageE E x) := by
  classical
  have hdt : Measurable fun c => (InteractingSLE.LP.drivingTrace ((⊤ : ℝ≥0∞), WE E c)).2 :=
    measurable_snd.comp (InteractingSLE.LP.measurable_drivingTrace.comp
      (measurable_const.prodMk (measurable_WE hE hd)))
  have hη : Measurable fun c => (stageE E x c).η :=
    measurable_creg fun s => (measurable_pi_apply s).comp hdt
  have hdec : Measurable fun c => decide (Continuous (stageE E x c).η) := by
    have e : (fun c => decide (Continuous (stageE E x c).η)) = fun _ => true :=
      funext fun c => decide_eq_true (continuous_creg _)
    rw [e]
    exact measurable_const
  refine measurable_of_comap ?_
  exact (measurable_driveE hE hd x).prodMk (hη.prodMk hdec)

/-! ### The stage of a curve with infinite capacity lifetime -/

theorem generated_stageE {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hd : IsDrivenCurve (cf c))
    (hL : capLife (cf c) = ⊤) (htr : Tendsto (fun u => ‖cf c u‖) atTop atTop) (x : ℝ) :
    (stageE E x c).generated := by
  have hη : IsGeneratingTrace (driveE E x c).W (driveE E x c).life (capTrace (cf c)) := by
    show IsGeneratingTrace (WE E c) ⊤ (capTrace (cf c))
    rw [WE_eq hcE hd hL]
    exact Sec7.R7Aux131.isGeneratingTrace_top_of_capLife_eq_top hd hL
  exact generated_ctrace hη (continuous_WE E c) (WE_zero hcE hd hL)
    fun _ => htr.comp (Sec7.R7Aux131.tendsto_capInv_of_capLife_eq_top hd hL)

theorem frozen_stageE (E : Set Curve) (x ρ : ℝ) (c : Curve) :
    (driveE E x c).frozen (.one .right x ρ) := by
  classical
  refine ⟨continuous_WE E c, continuous_driveE_V E x c, fun s i hi => ?_,
    fun t ht => absurd ht (not_le.2 ENNReal.coe_lt_top)⟩
  funext t
  show (if s = .right ∧ i = 0 then VE E x c else fun _ => 0) t = 0
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact absurd hi (Nat.not_succ_le_zero 0)
  · rfl

/-- The geometric image of a mark is a right force image (Leo's `right_force_image_eq_geomRW`). -/
theorem isRightForceImage_rightImg {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {x : ℝ}
    (hx : 0 ≤ x) : IsRightForceImage w x (fun t => rightImg (fun s : ℝ => w s.toNNReal) x t) := by
  refine ⟨hw, hw0, hx, fun t => ?_⟩
  exact (Sec2.T24Bridge.right_force_image_eq_geomRW (Ω := Unit) (W := fun t _ => w t)
    (xR := fun _ _ => x) (ω := ()) hw hw0 (0 : Fin 1) hx t).symm

theorem xR_one_right' (x ρ : ℝ) (i : Fin (Word.one .right x ρ).right.length) :
    (Word.one .right x ρ).xR i = x := by
  rcases i with ⟨k, hk⟩
  have h1 : (Word.one .right x ρ).right.length = 1 := rfl
  obtain rfl : k = 0 := by omega
  rfl

theorem transports_stageE {E : Set Curve} {c : Curve} (hcE : c ∈ E) (hd : IsDrivenCurve (cf c))
    (hL : capLife (cf c) = ⊤) {x : ℝ} (hx : 0 ≤ x) (ρ : ℝ) :
    (driveE E x c).transports (.one .right x ρ) := by
  intro t _
  refine ⟨fun i => i.elim0, fun i => ?_⟩
  have hi : (i : ℕ) = 0 := by
    rcases i with ⟨k, hk⟩
    have h1 : (Word.one .right x ρ).right.length = 1 := rfl
    show k = 0
    omega
  have hsc : Continuous ((driveE E x c).stopW t) :=
    (continuous_WE E c).comp (continuous_const.min continuous_id)
  have hs0 : (driveE E x c).stopW t 0 = 0 := by
    show WE E c (min t 0) = 0
    rw [min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le)]
    exact WE_zero hcE hd hL
  refine ⟨_, xR_one_right' x ρ i ▸ isRightForceImage_rightImg hsc hs0 hx, fun u hu => ?_⟩
  show (driveE E x c).V .right (i : ℕ) u = _
  rw [hi, driveE_right, xR_one_right']
  refine Supp8.GB6.rightImg_congr ((hsc.comp continuous_real_toNNReal)) u.coe_nonneg
    fun r hr => ?_
  show WE E c r.toNNReal = WE E c (min t r.toNNReal)
  rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hu.2)]

end IGBlueprint.Lib.N1_1
