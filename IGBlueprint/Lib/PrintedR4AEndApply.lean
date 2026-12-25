import IGBlueprint.Lib.PrintedR4AEndSol

/-!
# The restarted driving function is the solver's

At every clock time the word with the added point is known, the solver runs from it with the added
driver, and pathwise uniqueness says that the driving function of the solver is the driving
function of the path after the clock time, up to the times where the added drift acts.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open InteractingSLE InteractingSLE.Girsanov InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly
  InteractingSLE.Sec2.Assembly2 InteractingSLE.Sec7.RandRestart
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.EndFamily

open IGBlueprint.PrintedIV IGBlueprint.PrintedIV.DriveLaw IGBlueprint.PrintedIV.EndMart
  IGBlueprint.PrintedIV.EndSigma IGBlueprint.PrintedIV.EndShift IGBlueprint.PrintedIV.EndPoint
  IGBlueprint.PrintedIV.EndInsert

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 𝓖 : Filtration ℝ≥0 mΩ} [𝓖.IsRightContinuous] {B W : ℝ≥0 → Ω → ℝ}
  {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G H : Set Ω}
  {T : ℕ → Ω → ℝ≥0∞}
variable (c : Ctx a α β z xL xR ρL ρR P 𝓕 𝓖 B W VL VR ζ G H T)

/-- A local solution with the same driver as the solver lives no longer and has its driver. -/
theorem absorb {mL mR : ℕ} {σL : Fin mL → ℝ} {σR : Fin mR → ℝ} {p : MWord mL mR}
    (hg : GoodWord σL σR p) {b : ℝ≥0 → ℝ} (hb : Continuous b) {m : XCode mL mR} {L : ℝ≥0∞}
    (hL : L = lifeMax a σL σR p (enc b))
    (h1 : IsIntegratedSLEPath a p.1 p.2 σL σR (cw m) (cvL m) (cvR m) b L)
    {w' : ℝ≥0 → ℝ} {vL' : Fin mL → ℝ≥0 → ℝ} {vR' : Fin mR → ℝ≥0 → ℝ} {S : ℝ≥0∞}
    (h : IsSLEPathUpTo a p.1 p.2 σL σR w' vL' vR' b S)
    (hw : DriverEq a σL σR w' vL' vR' b S) : S ≤ L ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < S → w' t = cw m t := by
  have hsep := hg.1
  have hSL : S ≤ L := hL ▸ le_lifeMax (mem_lSet_of_isSLEPathUpTo hsep hb h le_rfl)
  have h2 := h1.isSLEPathUpTo le_rfl
  have hw2 : DriverEq a σL σR (cw m) (cvL m) (cvR m) b L := fun t ht => h2.w_eq ht
  refine ⟨hSL, fun t ht => ?_⟩
  exact (Sec2.UpTo.agree_of_lt_min hsep h hw h2 hw2 (lt_min ht (ht.trans_le hSL))).1

/-- The flow of `z` at the clock time. -/
def xi0 (n : ℕ) (q : ℝ≥0) (ω : Ω) : ℂ := xiS H T z W n ((clock c).tau n q ω) ω

/-- The old word at the clock time, from the processes of level `n`. -/
def old (n : ℕ) (q : ℝ≥0) (ω : Ω) : MWord nL nR :=
  (fun i => vS H T VL VR n (Sum.inl i) ((clock c).tau n q ω) ω
      - wS H T W n ((clock c).tau n q ω) ω,
    fun j => vS H T VL VR n (Sum.inr j) ((clock c).tau n q ω) ω
      - wS H T W n ((clock c).tau n q ω) ω)

/-- The side as a function of the flow. -/
def sdF (ξ : ℂ) : ℝ := if ξ.arg ≤ π / 2 then 1 else -1

/-- The added point as a function of the flow. -/
def yF (ξ : ℂ) : ℝ := sdF ξ * uu (sdF ξ) ξ

theorem measurable_yF : Measurable yF := by
  have e : yF = fun ξ : ℂ => if ξ.arg ≤ π / 2 then 1 * uu 1 ξ else -1 * uu (-1) ξ := by
    funext ξ
    unfold yF sdF
    split_ifs <;> rfl
  rw [e]
  have h : ∀ e : ℝ, Measurable fun w : ℂ => uu e w := fun e => by
    unfold uu bb
    split_ifs <;> fun_prop
  exact Measurable.ite (measurableSet_le Complex.measurable_arg measurable_const)
    ((h 1).const_mul 1) ((h (-1)).const_mul (-1))

theorem sd_eq (n : ℕ) (q : ℝ≥0) (ω : Ω) : sd c n q ω = sdF (xi0 c n q ω) := rfl

theorem yy_eq (n : ℕ) (q : ℝ≥0) (ω : Ω) : vA c n q ω 0 = yF (xi0 c n q ω) := by
  have h0 : (clock c).tau n q ω + 0 ≤ sg c n q 0 ω := by
    rw [add_zero]; exact clock_tau_le c n q 0 ω
  have h1 := gap_eq c n q h0
  have h2 : sh ((clock c).tau n q ω) (W ((clock c).tau n q ω) ω) (W · ω) 0 = 0 := by
    unfold sh
    rw [add_zero, sub_self]
  rw [h2, sub_zero, add_zero] at h1
  rw [h1, (fam c n q 0).U_le_tau (sd c n q ω) (s := (clock c).tau n q ω) (ω := ω) le_rfl]
  rfl

theorem old_eq (n : ℕ) (q : ℝ≥0) {ω : Ω} (hω : ω ∈ H) : old c n q ω = wd c n q ω := by
  have h : (clock c).tau n q ω ≤ tau H T n ω :=
    (tau_lt_sig_level c n q hω 0 (clock_tau_le c n q 0 ω)).1
  unfold old wd word vS wS stp
  simp only [if_pos hω, min_eq_left h]
  rfl

theorem meas_at {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (n : ℕ) (q : ℝ≥0)
    {X : ℝ≥0 → Ω → E}
    (had : ∀ t, Measurable[𝓖 t] (X t)) (hc : ∀ ω, Continuous fun t => X t ω) :
    Measurable[((clock c).isStoppingTime_tau n q).measurableSpace]
      fun ω => X ((clock c).tau n q ω) ω := by
  have hprog : IsStronglyProgressive 𝓖 X :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (had t).stronglyMeasurable) hc
  exact measurable_stoppedValue hprog ((clock c).isStoppingTime_tau n q)

theorem meas_xi0 (n : ℕ) (q : ℝ≥0) :
    Measurable[((clock c).isStoppingTime_tau n q).measurableSpace] (xi0 c n q) :=
  meas_at c n q (meas_xiS c.S c.h c.hle n) (cont_xiS c.S c.h n)

theorem meas_old (n : ℕ) (q : ℝ≥0) :
    Measurable[((clock c).isStoppingTime_tau n q).measurableSpace] (old c n q) := by
  have hw := meas_at c n q (meas_wS c.S c.h c.hle n) (cont_wS c.S c.h n)
  have hv := fun i => meas_at c n q (meas_vS c.S c.h c.hle n i) (cont_vS c.S c.h n i)
  letI : MeasurableSpace Ω := ((clock c).isStoppingTime_tau n q).measurableSpace
  exact (measurable_pi_iff.2 fun i => (hv (Sum.inl i)).sub hw).prodMk
    (measurable_pi_iff.2 fun j => (hv (Sum.inr j)).sub hw)

/-- What the solver gives from a word, on one path of the noise. -/
def Solves {mL mR : ℕ} (a : ℝ) (σL : Fin mL → ℝ) (σR : Fin mR → ℝ) (p : MWord mL mR)
    (b : ℝ≥0 → ℝ) : Prop :=
  IsIntegratedSLEPath a p.1 p.2 σL σR (cw (maxCode a σL σR p (enc b)))
      (cvL (maxCode a σL σR p (enc b))) (cvR (maxCode a σL σR p (enc b))) b
      (lifeMax a σL σR p (enc b)) ∧
    0 < lifeMax a σL σR p (enc b) ∧
    TraceEvent (cw (maxCode a σL σR p (enc b))) (lifeMax a σL σR p (enc b)) ∧
    ∀ T : ℝ≥0, (T : ℝ≥0∞) = lifeMax a σL σR p (enc b) →
      ∃ w₀ : ℝ, Tendsto (cw (maxCode a σL σR p (enc b))) (𝓝[<] T) (𝓝 w₀)

/-- The solver from a word made at the clock time, wherever that word is good. -/
theorem ae_word (n : ℕ) (q : ℝ≥0) {mL mR : ℕ} (σL : Fin mL → ℝ) (σR : Fin mR → ℝ) {s : Set Ω}
    {f : Ω → MWord mL mR}
    (hs : MeasurableSet[((clock c).isStoppingTime_tau n q).measurableSpace] s)
    (hf : Measurable[((clock c).isStoppingTime_tau n q).measurableSpace] f) :
    ∀ᵐ ω ∂P, ω ∈ s → GoodWord σL σR (f ω) → Solves a σL σR (f ω) (X c n q ω) := by
  have h := ae_sol c n q (σL := σL) (σR := σR) (p := pick σL σR s f)
    (by
      letI : MeasurableSpace Ω := ((clock c).isStoppingTime_tau n q).measurableSpace
      exact measurable_pick σL σR hs hf)
    (ae_of_all _ (good_pick σL σR s f))
  filter_upwards [h] with ω hω hs hg
  rw [pick_eq hs hg] at hω
  exact hω

/-- The word with the added point on the right. -/
def wordR (n : ℕ) (q : ℝ≥0) (j : Fin (nR + 1)) (ω : Ω) : MWord nL (nR + 1) :=
  ((old c n q ω).1,
    Fin.insertNth (α := fun _ => ℝ) j (yF (xi0 c n q ω)) (old c n q ω).2)

/-- The word with the added point on the left. -/
def wordL (n : ℕ) (q : ℝ≥0) (j : Fin (nL + 1)) (ω : Ω) : MWord (nL + 1) nR :=
  (Fin.insertNth (α := fun _ => ℝ) j (yF (xi0 c n q ω)) (old c n q ω).1, (old c n q ω).2)

theorem ae_right (n : ℕ) (q : ℝ≥0) (j : Fin (nR + 1)) :
    ∀ᵐ ω ∂P, (sd c n q ω = 1 ∧ cntR (old c n q ω).2 (yF (xi0 c n q ω)) = (j : ℕ)) →
      GoodWord ρL (Fin.insertNth (α := fun _ => ℝ) j (2 * α * Real.sqrt a) ρR) (wordR c n q j ω) →
      Solves a ρL (Fin.insertNth (α := fun _ => ℝ) j (2 * α * Real.sqrt a) ρR) (wordR c n q j ω)
        (X c n q ω) := by
  have ho := meas_old c n q
  have hx := meas_xi0 c n q
  refine ae_word c n q _ _ (s := {ω | sd c n q ω = 1
    ∧ cntR (old c n q ω).2 (yF (xi0 c n q ω)) = (j : ℕ)}) (f := wordR c n q j) ?_ ?_
  all_goals letI : MeasurableSpace Ω := ((clock c).isStoppingTime_tau n q).measurableSpace
  · have hsd : Measurable fun ω => sd c n q ω := by
      simp only [sd_eq]
      exact Measurable.ite (measurableSet_le (Complex.measurable_arg.comp hx) measurable_const)
        measurable_const measurable_const
    exact (measurableSet_eq_fun hsd measurable_const).inter (measurableSet_eq_fun
      (measurable_cntR (measurable_snd.comp ho) (measurable_yF.comp hx)) measurable_const)
  · exact (measurable_fst.comp ho).prodMk
      (measurable_insertNth j (measurable_yF.comp hx) (measurable_snd.comp ho))

theorem ae_left (n : ℕ) (q : ℝ≥0) (j : Fin (nL + 1)) :
    ∀ᵐ ω ∂P, (sd c n q ω = -1 ∧ cntL (old c n q ω).1 (yF (xi0 c n q ω)) = (j : ℕ)) →
      GoodWord (Fin.insertNth (α := fun _ => ℝ) j (2 * α * Real.sqrt a) ρL) ρR (wordL c n q j ω) →
      Solves a (Fin.insertNth (α := fun _ => ℝ) j (2 * α * Real.sqrt a) ρL) ρR (wordL c n q j ω)
        (X c n q ω) := by
  have ho := meas_old c n q
  have hx := meas_xi0 c n q
  refine ae_word c n q _ _ (s := {ω | sd c n q ω = -1
    ∧ cntL (old c n q ω).1 (yF (xi0 c n q ω)) = (j : ℕ)}) (f := wordL c n q j) ?_ ?_
  all_goals letI : MeasurableSpace Ω := ((clock c).isStoppingTime_tau n q).measurableSpace
  · have hsd : Measurable fun ω => sd c n q ω := by
      simp only [sd_eq]
      exact Measurable.ite (measurableSet_le (Complex.measurable_arg.comp hx) measurable_const)
        measurable_const measurable_const
    exact (measurableSet_eq_fun hsd measurable_const).inter (measurableSet_eq_fun
      (measurable_cntL (measurable_fst.comp ho) (measurable_yF.comp hx)) measurable_const)
  · exact (measurable_insertNth j (measurable_yF.comp hx) (measurable_fst.comp ho)).prodMk
      (measurable_snd.comp ho)

end IGBlueprint.PrintedIV.EndFamily
