import IGBlueprint.Lib.N37_3Lt
import IGBlueprint.Lib.N37_3Stage

/-!
# Node 37.3, item 5, second half: the stopped stage is known at the stop on `{τ < ζ}`

For a stopping time `τ` of the driving filtration of a stage `X`, the stage stopped at `τ` is, on
`{τ < ζ}` and almost surely, a `𝓕_τ`-measurable stage `readStage` built from the history through
`τ`:
* the driver: Leo's `histPath` of the history through `τ`, regularized;
* the marks: `histVL`, `histVR` of the history through `τ ∧ r`, regularized;
* the trace: Leo's Borel endpoint reading `LP.endpointTrace` at `τ ∧ r` of that driver, regularized.

Main results:
* `measurable_readStage`: `readStage` is `𝓕_τ`-measurable;
* `readStage_eq`: on `{τ < ζ}`, for a frozen generated stage with driver from `0`, it is the stopped
  stage;
* **`exists_known_stopped`**: every event of the stopped stage agrees on `{τ < ζ}`, almost surely,
  with an event of `𝓕_τ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

theorem isGeneratingTrace_mono {w : ℝ≥0 → ℝ} {T T' : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (h : InteractingSLE.IsGeneratingTrace w T η) (hle : T' ≤ T) :
    InteractingSLE.IsGeneratingTrace w T' η :=
  ⟨h.1, h.2.1.mono fun t ht => le_trans ht hle, fun t ht => h.2.2 t (lt_of_lt_of_le ht hle)⟩

section Hist

variable {Ω : Type*} {nL nR : ℕ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {τ : Ω → WithTop ℝ≥0}

theorem histThrough_eq {ω : Ω} {x : ℝ≥0} (hx : τ ω = x) :
    histThrough W VL VR ζ τ ω = InteractingSLE.Sec4.stopHistory (fun _ => x)
      (InteractingSLE.LawUnique.killedHistory W VL VR ζ ω) := by
  unfold histThrough InteractingSLE.Sec4.stopHistory
  refine Prod.ext ?_ (funext fun p => ?_)
  · show (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) = (x : ℝ≥0∞)
    rw [hx]
    rfl
  · simp only [hx, WithTop.coe_le_coe]

theorem histPath_histThrough {ω : Ω} {x : ℝ≥0} (hx : τ ω = x) (hlt : (x : ℝ≥0∞) < ζ ω)
    (hWc : ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω}) (t : ℝ≥0) :
    InteractingSLE.Sec4.histPath (histThrough W VL VR ζ τ ω) t = W (min t x) ω := by
  rw [histThrough_eq hx]
  exact InteractingSLE.Sec4.histPath_stopHistory (s := fun _ => x) hlt hWc t

theorem histVL_histThrough {ω : Ω} {x : ℝ≥0} (hx : τ ω = x) (hlt : (x : ℝ≥0∞) < ζ ω)
    (hVc : ∀ i, ContinuousOn (fun t => VL i t ω) {t | (t : ℝ≥0∞) < ζ ω}) (i : Fin nL) :
    InteractingSLE.Sec4.histVL (histThrough W VL VR ζ τ ω) i = VL i x ω := by
  rw [histThrough_eq hx]
  exact InteractingSLE.Sec4.histVL_stopHistory (s := fun _ => x) hlt hVc i

theorem histVR_histThrough {ω : Ω} {x : ℝ≥0} (hx : τ ω = x) (hlt : (x : ℝ≥0∞) < ζ ω)
    (hVc : ∀ i, ContinuousOn (fun t => VR i t ω) {t | (t : ℝ≥0∞) < ζ ω}) (i : Fin nR) :
    InteractingSLE.Sec4.histVR (histThrough W VL VR ζ τ ω) i = VR i x ω := by
  rw [histThrough_eq hx]
  exact InteractingSLE.Sec4.histVR_stopHistory (s := fun _ => x) hlt hVc i

end Hist

section Read

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (w : Word) (X : Ω → Stage)

/-- The driver of the stage. -/
abbrev dW : ℝ≥0 → Ω → ℝ := fun t ω => (X ω).W t
/-- The left marks of the stage. -/
abbrev dVL : Fin w.left.length → ℝ≥0 → Ω → ℝ := fun i t ω => (X ω).toDrive.left w i t
/-- The right marks of the stage. -/
abbrev dVR : Fin w.right.length → ℝ≥0 → Ω → ℝ := fun i t ω => (X ω).toDrive.right w i t
/-- The lifetime of the stage. -/
abbrev dζ : Ω → ℝ≥0∞ := fun ω => (X ω).life

/-- The driver read from the history through `τ`. -/
def readW (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ :=
  StageLaw.reg (InteractingSLE.Sec4.histPath (histThrough (dW X) (dVL w X) (dVR w X) (dζ X) τ ω))

/-- The marks read from the histories through `τ ∧ r`. -/
def readV (τ : Ω → WithTop ℝ≥0) (ω : Ω) : Side → ℕ → ℝ≥0 → ℝ
  | .left, i => if h : i < w.left.length then StageLaw.reg fun r => InteractingSLE.Sec4.histVL
      (histThrough (dW X) (dVL w X) (dVR w X) (dζ X) (fun ω => min (τ ω) r) ω) ⟨i, h⟩
      else fun _ => 0
  | .right, i => if h : i < w.right.length then StageLaw.reg fun r => InteractingSLE.Sec4.histVR
      (histThrough (dW X) (dVL w X) (dVR w X) (dζ X) (fun ω => min (τ ω) r) ω) ⟨i, h⟩
      else fun _ => 0

/-- The trace read from the driver through `τ`. -/
def readη (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 → ℂ :=
  StageLaw.creg fun r => InteractingSLE.LP.endpointTrace
    ((min ((τ ω).untopD 0) r : ℝ≥0) : ℝ≥0∞) (readW w X τ ω)

/-- The stopped stage read from the history through `τ`. -/
def readStage (τ : Ω → WithTop ℝ≥0) (ω : Ω) : Stage :=
  ⟨⟨readW w X τ ω, readV w X τ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞)⟩, readη w X τ ω⟩

variable {w X} {P : Measure Ω}
  {hX : InteractingSLE.IsMeasurableKilledDriving (dW X) (dVL w X) (dVR w X) (dζ X)}
  {τ : Ω → WithTop ℝ≥0}

theorem continuous_readV (ω : Ω) (e : Side) (i : ℕ) : Continuous (readV w X τ ω e i) := by
  cases e
  · simp only [readV]
    split_ifs
    · exact StageLaw.continuous_reg _
    · exact continuous_const
  · simp only [readV]
    split_ifs
    · exact StageLaw.continuous_reg _
    · exact continuous_const

open scoped Classical in
/-- **The read stage is `𝓕_τ`-measurable.** -/
theorem measurable_readStage (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ) :
    Measurable[hτ.measurableSpace] (readStage w X τ) := by
  have hs : Measurable[hτ.measurableSpace] fun ω => (τ ω).untopD 0 := measurable_untopD_stop hτ
  have hW : Measurable[hτ.measurableSpace] fun ω => readW w X τ ω :=
    @StageLaw.measurable_reg Ω hτ.measurableSpace _ fun t =>
      (InteractingSLE.Sec4.measurable_histPath_apply t).comp (measurable_histThrough hτ)
  have hmono : ∀ r : ℝ≥0, (hτ.min_const r).measurableSpace ≤ hτ.measurableSpace := fun r =>
    IsStoppingTime.measurableSpace_mono _ hτ fun ω => min_le_left _ _
  have hV : Measurable[hτ.measurableSpace] fun ω => readV w X τ ω := by
    refine @measurable_pi_iff Ω Side _ hτ.measurableSpace _ _ |>.2 fun e => ?_
    refine @measurable_pi_iff Ω ℕ _ hτ.measurableSpace _ _ |>.2 fun i => ?_
    cases e
    · by_cases hi : i < w.left.length
      · have e1 : (fun ω => readV w X τ ω .left i) = fun ω => StageLaw.reg fun r =>
            InteractingSLE.Sec4.histVL (histThrough (dW X) (dVL w X) (dVR w X) (dζ X)
              (fun ω => min (τ ω) r) ω) ⟨i, hi⟩ := by
          funext ω
          simp only [readV, dif_pos hi]
        rw [e1]
        exact @StageLaw.measurable_reg Ω hτ.measurableSpace _ fun r =>
          ((InteractingSLE.Sec4.measurable_histVL _).comp
            (measurable_histThrough (hτ.min_const r))).mono (hmono r) le_rfl
      · have e1 : (fun ω => readV w X τ ω .left i) = fun _ => fun _ => 0 := by
          funext ω
          simp only [readV, dif_neg hi]
        rw [e1]
        exact @measurable_const _ _ _ hτ.measurableSpace _
    · by_cases hi : i < w.right.length
      · have e1 : (fun ω => readV w X τ ω .right i) = fun ω => StageLaw.reg fun r =>
            InteractingSLE.Sec4.histVR (histThrough (dW X) (dVL w X) (dVR w X) (dζ X)
              (fun ω => min (τ ω) r) ω) ⟨i, hi⟩ := by
          funext ω
          simp only [readV, dif_pos hi]
        rw [e1]
        exact @StageLaw.measurable_reg Ω hτ.measurableSpace _ fun r =>
          ((InteractingSLE.Sec4.measurable_histVR _).comp
            (measurable_histThrough (hτ.min_const r))).mono (hmono r) le_rfl
      · have e1 : (fun ω => readV w X τ ω .right i) = fun _ => fun _ => 0 := by
          funext ω
          simp only [readV, dif_neg hi]
        rw [e1]
        exact @measurable_const _ _ _ hτ.measurableSpace _
  have hη : Measurable[hτ.measurableSpace] fun ω => readη w X τ ω :=
    @StageLaw.measurable_creg Ω hτ.measurableSpace _ fun r =>
      InteractingSLE.LP.measurable_endpointTrace.comp
        ((measurable_coe_nnreal_ennreal.comp (hs.min measurable_const)).prodMk hW)
  have hζ : Measurable[hτ.measurableSpace] fun ω => (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp hs
  have hD : Measurable[hτ.measurableSpace] fun ω => (readStage w X τ ω).toDrive := by
    have hdec : Measurable[hτ.measurableSpace] fun ω => decide (Continuous (readStage w X τ ω).W ∧
        ∀ s i, Continuous ((readStage w X τ ω).V s i)) := by
      have e : (fun ω => decide (Continuous (readStage w X τ ω).W ∧
          ∀ s i, Continuous ((readStage w X τ ω).V s i))) = fun _ => true :=
        funext fun ω => decide_eq_true ⟨StageLaw.continuous_reg _, continuous_readV ω⟩
      rw [e]
      exact @measurable_const _ _ _ hτ.measurableSpace _
    exact @StageLaw.measurable_of_comap Ω Drive _ hτ.measurableSpace _ _ _
      (hW.prodMk (hV.prodMk (hζ.prodMk hdec)))
  have hfl : Measurable[hτ.measurableSpace] fun ω => decide (Continuous (readStage w X τ ω).η) := by
    have e : (fun ω => decide (Continuous (readStage w X τ ω).η)) = fun _ => true :=
      funext fun ω => decide_eq_true (StageLaw.continuous_creg _)
    rw [e]
    exact @measurable_const _ _ _ hτ.measurableSpace _
  exact @StageLaw.measurable_of_comap Ω Stage _ hτ.measurableSpace _ _ _ (hD.prodMk (hη.prodMk hfl))

/-- **On `{τ < ζ}` the read stage is the stopped stage.** -/
theorem readStage_eq {ω : Ω} (hlt : (τ ω : ℝ≥0∞) < (X ω).life) (hfr : (X ω).toDrive.frozen w)
    (hg : (X ω).generated) (h0 : (X ω).W 0 = 0) :
    readStage w X τ ω = RootData.stopped (X ω) ((τ ω).untopD 0) := by
  have hne : τ ω ≠ ⊤ := fun h => by rw [h] at hlt; exact not_top_lt hlt
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hne
  have hsx : (τ ω).untopD 0 = x := by rw [← hx]; rfl
  have hxl : (x : ℝ≥0∞) < (X ω).life := by
    have : (τ ω : ℝ≥0∞) = (x : ℝ≥0∞) := by rw [← hx]; rfl
    rwa [this] at hlt
  have hWc : Continuous (X ω).W := hfr.1
  have hW : readW w X τ ω = fun u => (X ω).W (min x u) := by
    have e : InteractingSLE.Sec4.histPath (histThrough (dW X) (dVL w X) (dVR w X) (dζ X) τ ω) =
        fun u => (X ω).W (min x u) := by
      funext u
      rw [histPath_histThrough hx.symm hxl hWc.continuousOn u, min_comm]
    unfold readW
    rw [e, StageLaw.reg_eq (f := fun u => (X ω).W (min x u))
      (hWc.comp (continuous_const.min continuous_id))]
  have hV : readV w X τ ω = fun e j => (X ω).V e j ∘ min x := by
    funext e j
    have hmin : ∀ r : ℝ≥0, min (τ ω) r = ((min x r : ℝ≥0) : WithTop ℝ≥0) := fun r => by
      rw [← hx]
      rfl
    have hlt' : ∀ r : ℝ≥0, ((min x r : ℝ≥0) : ℝ≥0∞) < (X ω).life := fun r =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left x r)) hxl
    cases e
    · by_cases hj : j < w.left.length
      · simp only [readV, dif_pos hj]
        have e : (fun r : ℝ≥0 => InteractingSLE.Sec4.histVL (histThrough (dW X) (dVL w X) (dVR w X)
            (dζ X) (fun ω => min (τ ω) (r : WithTop ℝ≥0)) ω) ⟨j, hj⟩) =
            (X ω).V .left j ∘ min x := by
          funext r
          rw [histVL_histThrough (τ := fun ω => min (τ ω) (r : WithTop ℝ≥0)) (W := dW X)
            (VL := dVL w X) (VR := dVR w X) (ζ := dζ X) (hmin r) (hlt' r)
            (fun i => (hfr.2.1 .left i.val).continuousOn) ⟨j, hj⟩]
          rfl
        rw [e, StageLaw.reg_eq (f := (X ω).V .left j ∘ min x)
          ((hfr.2.1 .left j).comp (continuous_const.min continuous_id))]
      · simp only [readV, dif_neg hj]
        have hz := hfr.2.2.1 .left j (by
          show (Side.left.select w.left w.right).length ≤ j
          simp only [Side.select, if_true]
          exact not_lt.1 hj)
        rw [hz]
        rfl
    · by_cases hj : j < w.right.length
      · simp only [readV, dif_pos hj]
        have e : (fun r : ℝ≥0 => InteractingSLE.Sec4.histVR (histThrough (dW X) (dVL w X) (dVR w X)
            (dζ X) (fun ω => min (τ ω) (r : WithTop ℝ≥0)) ω) ⟨j, hj⟩) =
            (X ω).V .right j ∘ min x := by
          funext r
          rw [histVR_histThrough (τ := fun ω => min (τ ω) (r : WithTop ℝ≥0)) (W := dW X)
            (VL := dVL w X) (VR := dVR w X) (ζ := dζ X) (hmin r) (hlt' r)
            (fun i => (hfr.2.1 .right i.val).continuousOn) ⟨j, hj⟩]
          rfl
        rw [e, StageLaw.reg_eq (f := (X ω).V .right j ∘ min x)
          ((hfr.2.1 .right j).comp (continuous_const.min continuous_id))]
      · simp only [readV, dif_neg hj]
        have hz := hfr.2.2.1 .right j (by
          show (Side.right.select w.left w.right).length ≤ j
          simp only [Side.select]
          exact not_lt.1 hj)
        rw [hz]
        rfl
  have hη : readη w X τ ω = (X ω).η ∘ min x := by
    have hcont : Continuous ((X ω).η ∘ min x) := by
      refine hg.1.2.1.comp_continuous (continuous_const.min continuous_id) fun r => ?_
      show (((min x r : ℝ≥0)) : ℝ≥0∞) ≤ (X ω).life
      exact (ENNReal.coe_le_coe.2 (min_le_left x r)).trans hxl.le
    have e : (fun r => InteractingSLE.LP.endpointTrace ((min ((τ ω).untopD 0) r : ℝ≥0) : ℝ≥0∞)
        (readW w X τ ω)) = (X ω).η ∘ min x := by
      funext r
      rw [hsx]
      set T : ℝ≥0∞ := ((min x r : ℝ≥0) : ℝ≥0∞)
      have hT : T ≤ (X ω).life := (ENNReal.coe_le_coe.2 (min_le_left x r)).trans hxl.le
      have hd := InteractingSLE.LP.drivingTrace_eq (w' := readW w X τ ω)
        (isGeneratingTrace_mono hg.1 hT) hWc.continuousOn h0 (fun u hu => by
          rw [hW]
          have hux : u ≤ x := by
            have : (u : ℝ≥0∞) ≤ (x : ℝ≥0∞) :=
              hu.le.trans (ENNReal.coe_le_coe.2 (min_le_left x r))
            exact_mod_cast this
          show (X ω).W (min x u) = (X ω).W u
          rw [min_eq_right hux])
      have := congrFun (Prod.ext_iff.1 hd).2 (min x r)
      simp only [InteractingSLE.LP.drivingTrace] at this
      rw [if_neg (lt_irrefl _)] at this
      rw [this, min_self, ENNReal.toNNReal_coe]
      rfl
    unfold readη
    rw [e, StageLaw.creg_eq hcont]
  unfold readStage RootData.stopped
  rw [hW, hV, hη, hsx]
  rfl

/-- **Item 5, second half: the stopped stage is known at the stop on `{τ < ζ}`.** -/
theorem exists_known_stopped (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    (hgood : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated ∧ (X ω).W 0 = 0)
    {A : Set Stage} (hA : MeasurableSet A) :
    ∃ E : Set Ω, MeasurableSet[hτ.measurableSpace] E ∧
      ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < (X ω).life →
        (RootData.stopped (X ω) ((τ ω).untopD 0) ∈ A ↔ ω ∈ E) := by
  refine ⟨readStage w X τ ⁻¹' A, measurable_readStage hτ hA, ?_⟩
  filter_upwards [hgood] with ω hω hlt
  rw [mem_preimage, readStage_eq hlt hω.1 hω.2.1 hω.2.2]

end Read

section Combine

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {w : Word} {X : Ω → Stage} {κ : ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **Item 3 against the events of the stopped stage, on `{τ < ζ}`.** On the space of IG I's
coupling of a stage `X` with a field `h`, let `A` be a version of `X` whose driver is continuous
for every sample (for instance the stage graph of the field), `τ` a stopping time of the driving
filtration and `Rₙ` an announcing sequence of the lifetime. For every event `S` of stages,
`∫_{Aτ ∈ S, τ<ζ} exp(i active(φ)) dP = ∫_{Aτ ∈ S, τ<ζ} exp(i ∫ u_τ φ − ½‖φ‖²_H) dP`, with `Aτ` the
stage stopped at `τ` and `u_τ` the bounded harmonic mean of the centred marks at `τ`. -/
theorem setIntegral_stopped_cexp
    (hC : InteractingSLE.IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 (dW X) (dVL w X)
      (dVR w X) B (dζ X) h)
    (hX : InteractingSLE.IsMeasurableKilledDriving (dW X) (dVL w X) (dVR w X) (dζ X))
    {R : ℕ → Ω → WithTop ℝ≥0}
    (hR : ∀ n, IsStoppingTime (InteractingSLE.drivingFiltration P hX) (R n))
    (hRζ : ∀ᵐ ω ∂P, (∀ n, (R n ω : ℝ≥0∞) < (X ω).life) ∧
      Tendsto (fun n => (R n ω : ℝ≥0∞)) atTop (𝓝 (X ω).life))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    (hgood : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated ∧ (X ω).W 0 = 0)
    {A : Ω → Stage} (hA : ∀ ω, Continuous (A ω).toDrive.realDriver) (hA0 : ∀ ω, (A ω).W 0 = 0)
    (hAm : ∀ t, Measurable fun ω => (A ω).W t) (hAX : ∀ᵐ ω ∂P, A ω = X ω)
    (φ : HTest) {S : Set Stage} (hS : MeasurableSet S) :
    ∫ ω in {ω | RootData.stopped (A ω) ((τ ω).untopD 0) ∈ S} ∩
        {ω | (τ ω : ℝ≥0∞) < (X ω).life},
        Complex.exp (Complex.I * ((A ω).active κ (h ω) ((τ ω).untopD 0) φ : ℂ)) ∂P =
      ∫ ω in {ω | RootData.stopped (A ω) ((τ ω).untopD 0) ∈ S} ∩
        {ω | (τ ω : ℝ≥0∞) < (X ω).life},
        Complex.exp (Complex.I * ((∫ z, markMean κ w.ρL w.ρR (dVL w X) (dVR w X) (dW X)
          ((τ ω).untopD 0) ω z * φ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * QuantumZipper.zeroGFFTestCov QuantumZipper.H φ φ : ℝ) : ℂ)) ∂P := by
  obtain ⟨E, hE, hEZ⟩ := exists_known_stopped hτ hgood hS
  have hset : ({ω | RootData.stopped (A ω) ((τ ω).untopD 0) ∈ S} ∩
      {ω | (τ ω : ℝ≥0∞) < (X ω).life} : Set Ω) =ᵐ[P]
      (E ∩ {ω | (τ ω : ℝ≥0∞) < (X ω).life} : Set Ω) := by
    filter_upwards [hEZ, hAX] with ω h1 h2
    refine propext ⟨fun hω => ⟨(h1 hω.2).1 (h2 ▸ hω.1), hω.2⟩, fun hω => ⟨?_, hω.2⟩⟩
    have := (h1 hω.2).2 hω.1
    show RootData.stopped (A ω) _ ∈ S
    rw [h2]
    exact this
  have hAW : ∀ᵐ ω ∂P, ∀ t, (A ω).W t = dW X t ω := by
    filter_upwards [hAX] with ω hω t
    rw [hω]
  rw [setIntegral_congr_set hset, setIntegral_congr_set hset]
  exact setIntegral_cexp_active_lt hC hX hR hRζ hτ hA hA0 hAm hAW
    (fun t ω => markMean_spec κ w.ρL w.ρR (dVL w X) (dVR w X) (dW X) t ω) φ hE

end Combine

end IGBlueprint.Lib.N37_3
