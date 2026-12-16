import IGBlueprint.Lib.N37_3Zmeas
import InteractingSLE.Spec.Supplement.GW2BjImg
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Spec.Supplement.GB6LifeBase

/-!
# Node 37.3, item 6: the stopped stage is recovered from the stop and the history

For a stage `a` with a trace (`RootData.trace`) and a time `s` before its lifetime, the stopped
stage `RootData.stopped a s` is a Borel function `recStage w` of `(s, RootData.history a s)`:
* the driver is the Borel left inverse `N37_3Stage.driverOf` of the trace, frozen at `s`;
* the marks are the force images of that driver, read by Leo's measurable readout
  `GW2Bh.rightImgRead` at the dyadic times below `min s t`, and passed to the limit;
* the trace is the history itself, regularized.

**`recovers_stopped`**: the `Recovers` conjunct of `RootData.kernel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Rec

open IGBlueprint InteractingSLE.MartChar.RealFlow

/-! ### The Borel readout -/

/-- The driver read off a stop and a trace. -/
def recW (p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞)) : ℝ≥0 → ℝ :=
  StageLaw.frzPath 0 (p.1 : ℝ≥0∞) (N37_3Stage.driverOf ((p.1 : ℝ≥0∞), p.2.1))

theorem measurable_recW : Measurable recW :=
  N37_3Stage.measurable_frzPath' 0 (measurable_coe_nnreal_ennreal.comp measurable_fst)
    (N37_3Stage.measurable_driverOf.comp
      ((measurable_coe_nnreal_ennreal.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))

/-- The force image of the `i`-th mark on side `e` at time `T`, read from the driver. -/
def img (w : Word) : Side → ℕ → ℝ≥0 → (ℝ≥0 → ℝ) → ℝ
  | .left, i, T, W => if h : i < w.left.length then
      -InteractingSLE.Theorem14.GW2Bh.rightImgRead T (-w.xL ⟨i, h⟩) (fun u => -W u) else 0
  | .right, i, T, W => if h : i < w.right.length then
      InteractingSLE.Theorem14.GW2Bh.rightImgRead T (w.xR ⟨i, h⟩) W else 0

theorem measurable_img (w : Word) (e : Side) (i : ℕ) (T : ℝ≥0) :
    Measurable fun W => img w e i T W := by
  have hneg : Measurable fun W : ℝ≥0 → ℝ => fun u => -W u :=
    measurable_pi_iff.2 fun u => (measurable_pi_apply u).neg
  cases e
  · by_cases h : i < w.left.length
    · have e : (fun W => img w .left i T W) = fun W =>
          -InteractingSLE.Theorem14.GW2Bh.rightImgRead T (-w.xL ⟨i, h⟩) (fun u => -W u) := by
        funext W
        simp [img, h]
      rw [e]
      exact ((InteractingSLE.Theorem14.GW2Bh.measurable_rightImgRead T _).comp hneg).neg
    · have e : (fun W => img w .left i T W) = fun _ => 0 := by
        funext W
        simp [img, h]
      rw [e]
      exact measurable_const
  · by_cases h : i < w.right.length
    · have e : (fun W => img w .right i T W) = fun W =>
          InteractingSLE.Theorem14.GW2Bh.rightImgRead T (w.xR ⟨i, h⟩) W := by
        funext W
        simp [img, h]
      rw [e]
      exact InteractingSLE.Theorem14.GW2Bh.measurable_rightImgRead T _
    · have e : (fun W => img w .right i T W) = fun _ => 0 := by
        funext W
        simp [img, h]
      rw [e]
      exact measurable_const

/-- The marks read off a stop and a trace: force images at dyadic times below `min s t`, passed to
the limit, and regularized. -/
def recV (w : Word) (p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞)) (e : Side) (i : ℕ) : ℝ≥0 → ℝ :=
  StageLaw.reg fun t => limUnder atTop fun n => img w e i (StageLaw.dB n (min p.1 t)) (recW p)

theorem measurable_recV_term (w : Word) (e : Side) (i : ℕ) (t : ℝ≥0) (n : ℕ) :
    Measurable fun p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞) =>
      img w e i (StageLaw.dB n (min p.1 t)) (recW p) := by
  have hH : Measurable fun q : (ℝ≥0 → ℝ) × ℕ => img w e i ((q.2 : ℝ≥0) / 2 ^ n) q.1 :=
    measurable_from_prod_countable_left fun k => by
      show Measurable fun W => img w e i ((k : ℝ≥0) / 2 ^ n) W
      exact measurable_img w e i _
  have hk : Measurable fun p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞) => StageLaw.dIdx n (min p.1 t) :=
    (StageLaw.measurable_dIdx n).comp (measurable_fst.min measurable_const)
  have hc : Measurable fun p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞) => (recW p, StageLaw.dIdx n (min p.1 t)) :=
    measurable_recW.prodMk hk
  have h := hH.comp hc
  have e : ((fun q : (ℝ≥0 → ℝ) × ℕ => img w e i ((q.2 : ℝ≥0) / 2 ^ n) q.1) ∘
      fun p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞) => (recW p, StageLaw.dIdx n (min p.1 t))) =
      fun p => img w e i (StageLaw.dB n (min p.1 t)) (recW p) := by
    funext p
    rfl
  rw [e] at h
  exact h

theorem measurable_recV_lim (w : Word) (e : Side) (i : ℕ) (t : ℝ≥0) :
    Measurable fun p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞) =>
      limUnder atTop fun n => img w e i (StageLaw.dB n (min p.1 t)) (recW p) :=
  (StronglyMeasurable.limUnder fun n =>
    (measurable_recV_term w e i t n).stronglyMeasurable).measurable

theorem measurable_recV (w : Word) : Measurable (recV w) := by
  refine measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun i => ?_
  show Measurable fun p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞) => StageLaw.reg fun t =>
    limUnder atTop fun n => img w e i (StageLaw.dB n (min p.1 t)) (recW p)
  exact StageLaw.measurable_reg (measurable_recV_lim w e i)

/-- **The stopped stage read off the stop and the history.** -/
def recStage (w : Word) (p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞)) : Stage :=
  ⟨⟨recW p, recV w p, (p.1 : ℝ≥0∞)⟩, StageLaw.creg p.2.1⟩

open scoped Classical in
theorem measurable_recStage (w : Word) : Measurable (recStage w) := by
  have hl : Measurable fun p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞) => (p.1 : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp measurable_fst
  have hD : Measurable fun p => (recStage w p).toDrive := by
    have hdec : Measurable fun p => decide (Continuous (recStage w p).W ∧
        ∀ s i, Continuous ((recStage w p).V s i)) := by
      have e : (fun p => decide (Continuous (recStage w p).W ∧
          ∀ s i, Continuous ((recStage w p).V s i))) = fun _ => true :=
        funext fun p => decide_eq_true ⟨StageLaw.continuous_reg _,
          fun _ _ => StageLaw.continuous_reg _⟩
      rw [e]
      exact measurable_const
    exact @StageLaw.measurable_of_comap _ Drive _ _ _ _ _ (measurable_recW.prodMk
      ((measurable_recV w).prodMk (hl.prodMk hdec)))
  have hX : ∀ u : ℝ≥0, Measurable fun p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞) => p.2.1 u := fun u =>
    (measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)
  have hη : Measurable fun p : ℝ≥0 × ((ℝ≥0 → ℂ) × ℝ≥0∞) => StageLaw.creg p.2.1 :=
    StageLaw.measurable_creg hX
  have hfl : Measurable fun p => decide (Continuous (recStage w p).η) := by
    have e : (fun p => decide (Continuous (recStage w p).η)) = fun _ => true :=
      funext fun p => decide_eq_true (StageLaw.continuous_creg _)
    rw [e]
    exact measurable_const
  exact @StageLaw.measurable_of_comap _ Stage _ _ _ _ _ (hD.prodMk (hη.prodMk hfl))

/-! ### The readout is the stopped stage -/

section Point

variable {w : Word} {a : Stage} {s : ℝ≥0}

/-- The force image readout before the stop is the mark. -/
theorem img_eq (hs : (s : ℝ≥0∞) < a.life) (htr : a.toDrive.transports w)
    (hfr : (RootData.stopped a s).toDrive.frozen w) {e : Side} {i : ℕ}
    (hi : i < (w.atSide e).length) {T : ℝ≥0} (hT : T ≤ s) :
    img w e i T (a.toDrive.stopW s) = a.V e i T := by
  set ws := a.toDrive.stopW s with hws
  have hwc : Continuous ws := hfr.1
  have hTI : ∀ r ∈ Icc (0 : ℝ) T, (min r (T : ℝ)).toNNReal = r.toNNReal := fun r hr => by
    rw [min_eq_left hr.2]
  have hIcc : T ∈ Icc (0 : ℝ≥0) s := ⟨zero_le, hT⟩
  cases e
  · have hi' : i < w.left.length := by simpa [Word.atSide, Side.select] using hi
    simp only [img, dif_pos hi']
    obtain ⟨v, hv, hEq⟩ := (htr s hs).1 ⟨i, hi'⟩
    have hv' := (InteractingSLE.Certify2426.isLeftForceImage_iff.1 hv).2.2.2 T
    have hwn : Continuous fun u : ℝ≥0 => -ws u := hwc.neg
    rw [InteractingSLE.Theorem14.GW2Bh.rightImgRead_eq _ hwn.continuousOn]
    have hc : rightImg (InteractingSLE.frozenDrive (fun u => -ws u) T) (-w.xL ⟨i, hi'⟩) T =
        rightImg (fun u : ℝ => -ws u.toNNReal) (-w.xL ⟨i, hi'⟩) T :=
      InteractingSLE.Supp8.GB6.rightImg_congr
        (InteractingSLE.Certify2426.continuous_path hwc).neg T.coe_nonneg fun r hr => by
          show -ws (min r (T : ℝ)).toNNReal = -ws r.toNNReal
          rw [hTI r hr]
    rw [hc, ← hv', ← hEq hIcc]
    rfl
  · have hi' : i < w.right.length := by simpa [Word.atSide, Side.select] using hi
    simp only [img, dif_pos hi']
    obtain ⟨v, hv, hEq⟩ := (htr s hs).2 ⟨i, hi'⟩
    have hv' := (InteractingSLE.Certify2426.isRightForceImage_iff.1 hv).2.2.2 T
    rw [InteractingSLE.Theorem14.GW2Bh.rightImgRead_eq _ hwc.continuousOn]
    have hc : rightImg (InteractingSLE.frozenDrive ws T) (w.xR ⟨i, hi'⟩) T =
        rightImg (fun u : ℝ => ws u.toNNReal) (w.xR ⟨i, hi'⟩) T :=
      InteractingSLE.Supp8.GB6.rightImg_congr
        (InteractingSLE.Certify2426.continuous_path hwc) T.coe_nonneg fun r hr => by
          show ws (min r (T : ℝ)).toNNReal = ws r.toNNReal
          rw [hTI r hr]
    rw [hc, ← hv', ← hEq hIcc]
    rfl

theorem dB_zero (n : ℕ) : StageLaw.dB n 0 = 0 := by
  simp [StageLaw.dB, StageLaw.dIdx]

/-- **Pointwise recovery.** -/
theorem recStage_eq (hs : (s : ℝ≥0∞) < a.life) (h0 : a.W 0 = 0) (htr : a.toDrive.transports w)
    (hgen : (RootData.stopped a s).generated) (hfr : (RootData.stopped a s).toDrive.frozen w) :
    recStage w (s, RootData.history a s) = RootData.stopped a s := by
  set ws := a.toDrive.stopW s with hws
  have hwc : Continuous ws := hfr.1
  have hgt : InteractingSLE.IsGeneratingTrace ws (s : ℝ≥0∞) (a.η ∘ min s) := hgen.1
  have hηc : Continuous (a.η ∘ min s) := by
    have e : a.η ∘ min s = (a.η ∘ min s) ∘ min s := by
      funext u
      simp only [Function.comp, min_self, ← min_assoc]
    rw [e]
    exact hgt.2.1.comp_continuous (continuous_const.min continuous_id) fun r =>
      show ((min s r : ℝ≥0) : ℝ≥0∞) ≤ s from ENNReal.coe_le_coe.2 (min_le_left s r)
  have hhist : RootData.history a s = (a.η ∘ min s, ⊤) := by
    unfold RootData.history
    rw [if_neg (not_le.2 hs)]
  have hW : recW (s, RootData.history a s) = ws := by
    rw [hhist]
    unfold recW
    refine N37_3Stage.frzPath_of_frozen hwc (fun t ht => ?_) (fun _ => ?_) fun t ht => ?_
    · have hst : s ≤ t := by exact_mod_cast ht
      show a.W (min s t) = a.W (min s (s : ℝ≥0∞).toNNReal)
      rw [ENNReal.toNNReal_coe, min_eq_left hst, min_self]
    · show a.W (min s 0) = 0
      rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ s)]
      exact h0
    · have hws0 : ws 0 = 0 := by
        show a.W (min s 0) = 0
        rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ s)]
        exact h0
      exact N37_3Stage.driverOf_eq hwc.continuousOn hws0 hgt ht
  have hV : recV w (s, RootData.history a s) = fun e j => a.V e j ∘ min s := by
    funext e j
    unfold recV
    rw [hW]
    by_cases hj : j < (w.atSide e).length
    · have hlim : ∀ t, (limUnder atTop fun n => img w e j (StageLaw.dB n (min s t)) ws) =
          a.V e j (min s t) := fun t => by
        have hc : Continuous (a.V e j ∘ min s) := hfr.2.1 e j
        have hval : ∀ n, img w e j (StageLaw.dB n (min s t)) ws = (a.V e j ∘ min s)
            (StageLaw.dB n (min s t)) := fun n => by
          have hle : StageLaw.dB n (min s t) ≤ s := by
            rcases eq_or_ne (min s t) 0 with h | h
            · rw [h, dB_zero]; exact zero_le
            · exact ((StageLaw.dB_lt (pos_iff_ne_zero.2 h) n).le).trans (min_le_left s t)
          rw [img_eq hs htr hfr hj hle]
          simp only [Function.comp, min_eq_right hle]
        simp only [hval]
        have ht : Tendsto (fun n => (a.V e j ∘ min s) (StageLaw.dB n (min s t))) atTop
            (𝓝 ((a.V e j ∘ min s) (min s t))) := by
          rcases eq_or_ne (min s t) 0 with h | h
          · simp only [h, dB_zero]
            exact tendsto_const_nhds
          · exact (hc.tendsto _).comp ((StageLaw.tendsto_dB (pos_iff_ne_zero.2 h)).mono_right
              nhdsWithin_le_nhds)
        rw [ht.limUnder_eq]
        simp only [Function.comp, ← min_assoc, min_self]
      simp only [hlim]
      exact StageLaw.reg_eq (f := fun t => a.V e j (min s t)) (hfr.2.1 e j)
    · have hz : (fun t => a.V e j (min s t)) = fun _ => 0 := hfr.2.2.1 e j (not_lt.1 hj)
      have himg : ∀ T W, img w e j T W = 0 := fun T W => by
        cases e
        · have : ¬ j < w.left.length := by simpa [Word.atSide, Side.select] using hj
          simp only [img, dif_neg this]
        · have : ¬ j < w.right.length := by simpa [Word.atSide, Side.select] using hj
          simp only [img, dif_neg this]
      have hl : (limUnder atTop fun _ : ℕ => (0 : ℝ)) = 0 := tendsto_const_nhds.limUnder_eq
      simp only [himg, hl]
      show StageLaw.reg (fun _ => (0 : ℝ)) = fun t => a.V e j (min s t)
      rw [hz]
      exact StageLaw.reg_eq continuous_const
  have hη : StageLaw.creg (RootData.history a s).1 = a.η ∘ min s := by
    rw [hhist]
    exact StageLaw.creg_eq hηc
  unfold recStage RootData.stopped
  rw [hW, hV, hη]

/-- The history at a time before the lifetime, read off the driver. -/
def histOf (p : ℝ≥0 × (ℝ≥0 → ℝ)) : (ℝ≥0 → ℂ) × ℝ≥0∞ :=
  (StageLaw.creg fun r => InteractingSLE.LP.endpointTrace ((min p.1 r : ℝ≥0) : ℝ≥0∞) p.2, ⊤)

theorem measurable_histOf : Measurable histOf := by
  have hX : ∀ r : ℝ≥0, Measurable fun p : ℝ≥0 × (ℝ≥0 → ℝ) =>
      InteractingSLE.LP.endpointTrace ((min p.1 r : ℝ≥0) : ℝ≥0∞) p.2 := fun r =>
    InteractingSLE.LP.measurable_endpointTrace.comp
      ((measurable_coe_nnreal_ennreal.comp (measurable_fst.min measurable_const)).prodMk
        measurable_snd)
  have h1 : Measurable fun p : ℝ≥0 × (ℝ≥0 → ℝ) => StageLaw.creg fun r =>
      InteractingSLE.LP.endpointTrace ((min p.1 r : ℝ≥0) : ℝ≥0∞) p.2 :=
    StageLaw.measurable_creg hX
  exact h1.prodMk (measurable_const (a := (⊤ : ℝ≥0∞)))

theorem histOf_eq (hs : (s : ℝ≥0∞) < a.life) (h0 : a.W 0 = 0)
    (hgen : (RootData.stopped a s).generated) (hfr : (RootData.stopped a s).toDrive.frozen w) :
    histOf (s, a.W) = RootData.history a s := by
  set ws := a.toDrive.stopW s with hws
  have hwc : Continuous ws := hfr.1
  have hgt : InteractingSLE.IsGeneratingTrace ws (s : ℝ≥0∞) (a.η ∘ min s) := hgen.1
  have hws0 : ws 0 = 0 := by
    show a.W (min s 0) = 0
    rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ s)]
    exact h0
  have hhist : RootData.history a s = (a.η ∘ min s, ⊤) := by
    unfold RootData.history
    rw [if_neg (not_le.2 hs)]
  have e : (fun r => InteractingSLE.LP.endpointTrace ((min s r : ℝ≥0) : ℝ≥0∞) a.W) =
      a.η ∘ min s := by
    funext r
    set T : ℝ≥0∞ := ((min s r : ℝ≥0) : ℝ≥0∞)
    have hT : T ≤ (s : ℝ≥0∞) := ENNReal.coe_le_coe.2 (min_le_left s r)
    have hd := InteractingSLE.LP.drivingTrace_eq (w' := a.W)
      (N37_3.isGeneratingTrace_mono hgt hT) hwc.continuousOn hws0 fun u hu => by
        have hus : u ≤ s := by
          have : (u : ℝ≥0∞) ≤ (s : ℝ≥0∞) := hu.le.trans hT
          exact_mod_cast this
        show a.W u = a.W (min s u)
        rw [min_eq_right hus]
    have := congrFun (Prod.ext_iff.1 hd).2 (min s r)
    simp only [InteractingSLE.LP.drivingTrace] at this
    rw [if_neg (lt_irrefl _)] at this
    rw [this, min_self, ENNReal.toNNReal_coe]
    simp only [Function.comp, ← min_assoc, min_self]
  have hc : Continuous (a.η ∘ min s) := by
    have e2 : a.η ∘ min s = (a.η ∘ min s) ∘ min s := by
      funext u
      simp only [Function.comp, ← min_assoc, min_self]
    rw [e2]
    exact hgt.2.1.comp_continuous (continuous_const.min continuous_id) fun r =>
      show ((min s r : ℝ≥0) : ℝ≥0∞) ≤ s from ENNReal.coe_le_coe.2 (min_le_left s r)
  unfold histOf
  rw [e, StageLaw.creg_eq hc, hhist]

end Point

/-! ### Recovery -/

/-- **Item 6: the `Recovers` conjunct of `RootData.kernel`.** For a measurable stage graph whose
stages carry a trace almost surely and any stop `S` that is a.e. measurable for the law of the
stage, the stopped stage is recovered from the stop and the history on `{S < ζ}`. -/
theorem recovers_stopped {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Stage}
    (hG : Measurable G) {d : RootData} (htr : ∀ᵐ ω ∂P, d.trace (G ω)) {S : Stage → ℝ≥0}
    (hS : AEMeasurable S (P.map G)) :
    Recovers (P.restrict {ω | (S (G ω) : ℝ≥0∞) < (G ω).life})
      (fun ω => (S (G ω), RootData.history (G ω) (S (G ω))))
      (fun ω => RootData.stopped (G ω) (S (G ω))) := by
  set s' : Ω → ℝ≥0 := fun ω => hS.mk S (G ω) with hs'
  have hs'm : Measurable s' := hS.measurable_mk.comp hG
  have hSe : ∀ᵐ ω ∂P, S (G ω) = s' ω := ae_of_ae_map hG.aemeasurable hS.ae_eq_mk
  have hGW : Measurable fun ω => (G ω).W :=
    measurable_pi_iff.2 fun t => (N37_3Stage.measurable_W_at t).comp hG
  have hlife : Measurable fun ω => (G ω).life := PathMeasurable.measurable_life.comp hG
  have hA : NullMeasurableSet {ω | (S (G ω) : ℝ≥0∞) < (G ω).life} P := by
    refine (measurableSet_lt (measurable_coe_nnreal_ennreal.comp hs'm) hlife).nullMeasurableSet.congr ?_
    filter_upwards [hSe] with ω hω
    show ((s' ω : ℝ≥0∞) < (G ω).life) = ((S (G ω) : ℝ≥0∞) < (G ω).life)
    rw [hω]
  have hgood : ∀ᵐ ω ∂P.restrict {ω | (S (G ω) : ℝ≥0∞) < (G ω).life},
      d.trace (G ω) ∧ S (G ω) = s' ω ∧ (S (G ω) : ℝ≥0∞) < (G ω).life := by
    filter_upwards [ae_restrict_of_ae htr, ae_restrict_of_ae hSe, ae_restrict_mem₀ hA]
      with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine ⟨⟨fun ω => (s' ω, histOf (s' ω, (G ω).W)),
    hs'm.prodMk (measurable_histOf.comp (hs'm.prodMk hGW)), ?_⟩,
    recStage d.word, measurable_recStage d.word, ?_⟩
  · filter_upwards [hgood] with ω hω
    obtain ⟨ht, he, hlt⟩ := hω
    obtain ⟨hg, hf, -⟩ := ht.2.2.2.2.1 _ hlt
    show (S (G ω), RootData.history (G ω) (S (G ω))) = (s' ω, histOf (s' ω, (G ω).W))
    rw [← he, histOf_eq hlt ht.2.2.1 hg hf]
  · filter_upwards [hgood] with ω hω
    obtain ⟨ht, -, hlt⟩ := hω
    obtain ⟨hg, hf, -⟩ := ht.2.2.2.2.1 _ hlt
    exact recStage_eq hlt ht.2.2.1 ht.2.2.2.1 hg hf

end IGBlueprint.Lib.N37_3Rec
