import IGBlueprint.Lib.PrintedP4BdryTip
import IGBlueprint.Lib.PrintedP4BdryTipRead
import IGBlueprint.Lib.PrintedP4UnionLaw
import IGBlueprint.Lib.N11_1FinCan
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N5_2Q
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N20_2Land
import IGBlueprint.Lib.N2_8Transfer
import InteractingSLE.Spec.Sec7.DeterminationMixture

/-!
# A copy of a line from the boundary on a standard probability space

The line and its field have the law of a chordal coupling in the chart at the starting point. So the
joint law of the stopped path and the field can be computed on the canonical coupling, whose
probability space is standard.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.BdryTip

open InteractingSLE IGBlueprint.Lib
open IGBlueprint.Lib.N2_3KK (stageOfC)

/-! ### Moving a field by a real translation and a constant -/

/-- The field read back from its translate. -/
def back (x a : ℝ) (g : HField) : HField :=
  pullAdd hWin (fun z => z + ((-x : ℝ) : ℂ)) (fun _ => -a) g

theorem translate_symm {x a : ℝ} {H₀ H₁ : HField} (h : IsTranslateAddConst x a H₀ H₁) :
    IsTranslateAddConst (-x) (-a) H₁ H₀ := by
  intro φ φ' hφ
  have h1 : H₁ φ = H₀ φ' + a * ∫ z, φ z := h φ' φ fun z => by
    rw [hφ (z + x)]; push_cast; ring_nf
  have h2 : ∫ z, φ' z = ∫ z, φ z := by
    rw [show (φ' : ℂ → ℝ) = fun z => φ (z + ((-x : ℝ) : ℂ)) from funext hφ]
    exact integral_add_right_eq_self _ _
  rw [h2, h1]; ring

theorem translate_back (x a : ℝ) (g : HField) : IsTranslateAddConst x a (back x a g) g := by
  have h := translate_symm (N5_2.translate_pullAdd (-x) (-a) g)
  simpa only [neg_neg, back] using h

theorem eq_back {x a : ℝ} {H H' : HField} (h : IsTranslateAddConst x a H H') : H = back x a H' :=
  N5_2.translate_eq_pullAdd (translate_symm h)

theorem measurable_back (x a : ℝ) : Measurable (back x a) := by
  refine N27_1.measurable_pullAdd_fixed (V := hWin) (W := hWin)
    (differentiable_id.add_const _).differentiableOn (fun _ _ _ _ h => add_right_cancel h)
    (fun z hz => ?_) continuousOn_const
  show 0 < (z + ((-x : ℝ) : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  exact hz

/-! ### A coupling of force data and of its word -/

theorem coupling_word {κ : ℝ} {w : Word} {nL nR : ℕ} (hL : w.left.length = nL)
    (hR : w.right.length = nR) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ}
    (hxL : ∀ i, w.xL i = xL (Fin.cast hL i)) (hxR : ∀ i, w.xR i = xR (Fin.cast hR i))
    (hρL : ∀ i, w.ρL i = ρL (Fin.cast hL i)) (hρR : ∀ i, w.ρR i = ρR (Fin.cast hR i))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : IsOptionalHullCoupling κ xL xR ρL ρR P F W VL VR B ζ h) :
    IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P F W (fun i => VL (Fin.cast hL i))
      (fun j => VR (Fin.cast hR j)) B ζ h := by
  subst hL
  subst hR
  have e1 : w.xL = xL := funext fun i => by rw [hxL]; rfl
  have e2 : w.xR = xR := funext fun i => by rw [hxR]; rfl
  have e3 : w.ρL = ρL := funext fun i => by rw [hρL]; rfl
  have e4 : w.ρR = ρR := funext fun i => by rw [hρR]; rfl
  rw [e1, e2, e3, e4]
  exact hC

theorem coupling_data {κ : ℝ} {w : Word} {nL nR : ℕ} (hL : w.left.length = nL)
    (hR : w.right.length = nR) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ}
    (hxL : ∀ i, w.xL i = xL (Fin.cast hL i)) (hxR : ∀ i, w.xR i = xR (Fin.cast hR i))
    (hρL : ∀ i, w.ρL i = ρL (Fin.cast hL i)) (hρR : ∀ i, w.ρR i = ρR (Fin.cast hR i))
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P F W VL VR B ζ h) :
    IsOptionalHullCoupling κ xL xR ρL ρR P F W (fun i => VL (Fin.cast hL.symm i))
      (fun j => VR (Fin.cast hR.symm j)) B ζ h := by
  subst hL
  subst hR
  have e1 : w.xL = xL := funext fun i => by rw [hxL]; rfl
  have e2 : w.xR = xR := funext fun i => by rw [hxR]; rfl
  have e3 : w.ρL = ρL := funext fun i => by rw [hρL]; rfl
  have e4 : w.ρR = ρR := funext fun i => by rw [hρR]; rfl
  subst e1 e2 e3 e4
  exact hC

/-! ### Traces of drivers which agree before the lifetime -/

theorem generating_congr {w w' : ℝ≥0 → ℝ} {T : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (h : ∀ u : ℝ≥0, (u : ℝ≥0∞) < T → w u = w' u) (hg : IsGeneratingTrace w T η) :
    IsGeneratingTrace w' T η := by
  refine ⟨hg.1, hg.2.1, fun t ht => ?_⟩
  obtain ⟨r, htr, hrT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have e : QuantumZipper.fwdHull (fun s : ℝ => w' s.toNNReal) t =
      QuantumZipper.fwdHull (fun s : ℝ => w s.toNNReal) t :=
    fwdHull_eq_of_eqOn_lt (r := (r : ℝ)) (by exact_mod_cast htr) t.2 fun s hs =>
      (h _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hrT)).symm
  rw [e]
  exact hg.2.2 t ht

theorem trace_unique {w : ℝ≥0 → ℝ} (hw : Continuous w) (h0 : w 0 = 0) {T : ℝ≥0∞}
    {η η' : ℝ≥0 → ℂ} (h : IsGeneratingTrace w T η) (h' : IsGeneratingTrace w T η') {u : ℝ≥0}
    (hu : (u : ℝ≥0∞) ≤ T) : η u = η' u :=
  eta_eq_of_generated (t := u) (h.mono_horizon hu) (h'.mono_horizon hu) hw hw h0 h0
    (fun _ _ => rfl) u le_rfl

/-! ### The stage of a coupling -/

/-- The stage of a coupling is generated by a continuous driver which agrees with the driver of
the coupling before the lifetime. -/
theorem coupled_stage {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {g : Ω → HField} (hk : 0 < k) (hw : w.ordered)
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P F W VL VR B ζ g) :
    ∀ᵐ ω ∂P, ∃ gW : ℝ≥0 → ℝ, Continuous gW ∧ gW 0 = 0 ∧
      (∀ u : ℝ≥0, (u : ℝ≥0∞) < ζ ω → gW u = W u ω) ∧
      Continuous (stageOfC w W VL VR ζ ω).η ∧
      IsGeneratingTrace gW (ζ ω) (stageOfC w W VL VR ζ ω).η ∧
      (stageOfC w W VL VR ζ ω).generated := by
  filter_upwards [N4_6LandingStop.ae_stageOfC_gen hk hw hC, hC.1.2.2.2.2,
    InteractingSLE.Theorem14.GW2JDetR7.ae_terminal_bad_prefix hk hC.1] with ω hgen hp hl
  obtain ⟨h1, h2⟩ := heldDriver_spec (w := fun t => W t ω) (ζ := ζ ω) hp.1 hp.2.2.2.1
    fun T hT0 hTζ => by
      obtain ⟨w₀, vL₀, vR₀, hconv, -⟩ := hl T hT0 hTζ
      exact ⟨w₀, (continuous_fst.tendsto _).comp hconv⟩
  have hXg := N4_6Gen.generated_of_mem hgen
  have hheld : ∀ u : ℝ≥0, (u : ℝ≥0∞) < ζ ω → heldDriver (fun t => W t ω) (ζ ω) u = W u ω :=
    fun u hu => if_pos hu
  have hXW : ∀ u : ℝ≥0, (u : ℝ≥0∞) < ζ ω →
      (stageOfC w W VL VR ζ ω).W u = heldDriver (fun t => W t ω) (ζ ω) u := fun u hu => by
    show StageLaw.frzPath 0 (ζ ω) (fun t => W t ω) u = _
    exact N20_2.frzPath_eq_of_lt h1 h2 (fun t ht => (hheld t ht).symm) hu
  exact ⟨_, h1, h2, hheld, StageLaw.continuous_creg _, generating_congr hXW hXg.1, hXg⟩

/-! ### The record of the stage -/

/-- The whole record of the line and the field, read from the stage in the chart at `x`. -/
def rec0 (x a : ℝ) (p : Stage × HField) : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × HField :=
  ((p.1.life, fun q => StageLaw.creg (fun v => p.1.η v)
    (min ((q : ℝ≥0) : ℝ≥0∞) p.1.life).toNNReal + x), back x a p.2)

theorem measurable_rec0 (x a : ℝ) : Measurable (rec0 x a) := by
  have hη : Measurable fun p : Stage × HField => StageLaw.creg (fun v => p.1.η v) :=
    StageLaw.measurable_creg (X := fun v (p : Stage × HField) => p.1.η v)
      fun v => (N2_8Transfer.measurable_eta_at v).comp measurable_fst
  have hl : Measurable fun p : Stage × HField => p.1.life :=
    N2_8Transfer.measurable_life.comp measurable_fst
  refine (hl.prodMk (measurable_pi_iff.2 fun q => ?_)).prodMk
    ((measurable_back x a).comp measurable_snd)
  have ht : Measurable fun p : Stage × HField =>
      (min ((q : ℝ≥0) : ℝ≥0∞) p.1.life).toNNReal :=
    ENNReal.measurable_toNNReal.comp (measurable_const.min hl)
  have hj : StronglyMeasurable (Function.uncurry fun (t : ℝ≥0) (p : Stage × HField) =>
      StageLaw.creg (fun v => p.1.η v) t) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun p => StageLaw.continuous_creg _)
      fun t => ((measurable_pi_apply t).comp hη).stronglyMeasurable
  exact (hj.measurable.comp (ht.prodMk measurable_id)).add_const _

/-! ### The copy -/

/-- **A line from the boundary and its field have a copy on a standard probability space**, with a
coupling of the force word of the line, and the same joint law of the record and the field. -/
theorem exists_copy {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : 0 < k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hlaw : HasLawOn P h b.law) (x θ : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (F : Filtration ℝ≥0 ‹MeasurableSpace Ω'›)
      (W : ℝ≥0 → Ω' → ℝ) (VL : Fin (b.word k x θ).left.length → ℝ≥0 → Ω' → ℝ)
      (VR : Fin (b.word k x θ).right.length → ℝ≥0 → Ω' → ℝ) (B : ℝ≥0 → Ω' → ℝ)
      (ζ' : Ω' → ℝ≥0∞) (g : Ω' → HField),
      IsOptionalHullCoupling k (b.word k x θ).xL (b.word k x θ).xR (b.word k x θ).ρL
          (b.word k x θ).ρR P' F W VL VR B ζ' g ∧
      IsFlowLine k b.value b.changes x θ P' (fun ω => back x (θ * QuantumZipper.chiC k) (g ω))
          (fun ω t => (stageOfC (b.word k x θ) W VL VR ζ' ω).η t + x) ζ' ∧
      IsGFFWithBoundaryData P' (fun ω => back x (θ * QuantumZipper.chiC k) (g ω))
          b.value b.changes ∧
      HasLawOn P' (fun ω => back x (θ * QuantumZipper.chiC k) (g ω)) b.law ∧
      AEMeasurable (fun ω => (linePast η ζ ⊤ ω, h ω)) P ∧
      P'.map (fun ω => (linePast (fun ω t => (stageOfC (b.word k x θ) W VL VR ζ' ω).η t + x)
            ζ' ⊤ ω, back x (θ * QuantumZipper.chiC k) (g ω)))
        = P.map (fun ω => (linePast η ζ ⊤ ω, h ω)) := by
  set w := b.word k x θ with hwdef
  set a := θ * QuantumZipper.chiC k with hadef
  have hL : w.left.length = flowLineNL b.value b.changes x := N5_2.word_left_length b k x θ
  have hR : w.right.length = flowLineNR b.value b.changes x := N5_2.word_right_length b k x θ
  have hxL : ∀ i, w.xL i = flowLineXL b.value b.changes x (Fin.cast hL i) :=
    FlowLineLaw.wordOf_xL _ _ _ _
  have hxR : ∀ i, w.xR i = flowLineXR b.value b.changes x (Fin.cast hR i) :=
    FlowLineLaw.wordOf_xR _ _ _ _
  have hρL : ∀ i, w.ρL i = flowLineRhoL k b.value b.changes x θ (Fin.cast hL i) :=
    FlowLineLaw.wordOf_ρL _ _ _ _
  have hρR : ∀ i, w.ρR i = flowLineRhoR k b.value b.changes x θ (Fin.cast hR i) :=
    FlowLineLaw.wordOf_ρR _ _ _ _
  have hord : w.ordered := FlowLineLaw.ordered_reindex hL hR hxL hxR
    (Theorem15.isOrderedForceWord_flowLine b.value b.changes x)
  obtain ⟨h₁, F₁, W₁, VL₁, VR₁, B₁, hT, hC₁, hgen⟩ := hη
  have hC₁w := coupling_word hL hR hxL hxR hρL hρR hC₁
  obtain ⟨Ω', m', s', P', p', F, W, VL, VR, B, ζ', g, hC⟩ :=
    N11_1FinKer.exists_canon hk hord
  refine ⟨Ω', m', s', P', p', F, W, VL, VR, B, ζ', g, hC, ?_⟩
  set X₁ := fun ω => stageOfC w W₁ (fun i => VL₁ (Fin.cast hL i)) (fun j => VR₁ (Fin.cast hR j)) ζ ω
    with hX₁
  set X := fun ω => stageOfC w W VL VR ζ' ω with hX
  -- the record on the given space
  have hrec₁ : ∀ᵐ ω ∂P, rec0 x a (X₁ ω, h₁ ω) = (linePast η ζ ⊤ ω, h ω) := by
    filter_upwards [coupled_stage hk hord hC₁w, hgen] with ω ⟨gW, h1, h2, h3, h4, h5, h6⟩ hg
    have hg' : IsGeneratingTrace gW (ζ ω) (fun t => η ω t - x) :=
      generating_congr (fun u hu => (h3 u hu).symm) hg
    have hXη : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ ζ ω → (X₁ ω).η u + x = η ω u := fun u hu => by
      rw [trace_unique h1 h2 h5 hg' hu, sub_add_cancel]
    have hl : (X₁ ω).life = ζ ω := rfl
    unfold rec0 linePast
    refine Prod.ext (Prod.ext ?_ (funext fun q => ?_)) (eq_back (hT ω)).symm
    · show (X₁ ω).life = if ζ ω ≤ ⊤ then ζ ω else ⊤
      rw [if_pos le_top, hl]
    · show StageLaw.creg (fun v => (X₁ ω).η v) _ + (x : ℂ) = η ω _
      rw [StageLaw.creg_eq h4, min_eq_left (le_top : ((q : ℝ≥0) : ℝ≥0∞) ≤ ⊤), hl]
      refine hXη _ ?_
      exact (ENNReal.coe_toNNReal_le_self).trans (min_le_right _ _)
  -- the record on the copy
  have hrec : ∀ᵐ ω ∂P', rec0 x a (X ω, g ω) =
      (linePast (fun ω t => (X ω).η t + x) ζ' ⊤ ω, back x a (g ω)) := by
    filter_upwards [coupled_stage hk hord hC] with ω ⟨gW, h1, h2, h3, h4, h5, h6⟩
    have hl : (X ω).life = ζ' ω := rfl
    unfold rec0 linePast
    refine Prod.ext (Prod.ext ?_ (funext fun q => ?_)) rfl
    · show (X ω).life = if ζ' ω ≤ ⊤ then ζ' ω else ⊤
      rw [if_pos le_top, hl]
    · show StageLaw.creg (fun v => (X ω).η v) _ + (x : ℂ) = (X ω).η _ + x
      rw [StageLaw.creg_eq h4, min_eq_left (le_top : ((q : ℝ≥0) : ℝ≥0∞) ≤ ⊤), hl]
  have hm₁ : AEMeasurable (fun ω => (X₁ ω, h₁ ω)) P :=
    ((N4_6.measurable_stageOfC hC₁w).prodMk hC₁w.2.1).aemeasurable
  have hm : Measurable fun ω => (X ω, g ω) := (N4_6.measurable_stageOfC hC).prodMk hC.2.1
  have hmR₁ : AEMeasurable (fun ω => (linePast η ζ ⊤ ω, h ω)) P :=
    ((measurable_rec0 x a).comp_aemeasurable hm₁).congr hrec₁
  have hjoint : P'.map (fun ω => (linePast (fun ω t => (X ω).η t + x) ζ' ⊤ ω, back x a (g ω)))
      = P.map (fun ω => (linePast η ζ ⊤ ω, h ω)) := by
    rw [← Measure.map_congr hrec, ← Measure.map_congr hrec₁]
    have e1 : P'.map (fun ω => rec0 x a (X ω, g ω))
        = (P'.map fun ω => (X ω, g ω)).map (rec0 x a) :=
      (Measure.map_map (measurable_rec0 x a) hm).symm
    have e2 : P.map (fun ω => rec0 x a (X₁ ω, h₁ ω))
        = (P.map fun ω => (X₁ ω, h₁ ω)).map (rec0 x a) :=
      ((measurable_rec0 x a).aemeasurable.map_map_of_aemeasurable hm₁).symm
    rw [e1, e2, N11_1FinKer.law_of_coupling hk hord hC, N11_1FinKer.law_of_coupling hk hord hC₁w]
  have hmh' : Measurable fun ω => back x a (g ω) := (measurable_back x a).comp hC.2.1
  have hlaw' : P'.map (fun ω => back x a (g ω)) = b.law := by
    have e1 : P'.map (fun ω => back x a (g ω))
        = (P'.map fun ω => (linePast (fun ω t => (X ω).η t + x) ζ' ⊤ ω, back x a (g ω))).map
          Prod.snd := by
      have hme : AEMeasurable
          (fun ω => (linePast (fun ω t => (X ω).η t + x) ζ' ⊤ ω, back x a (g ω))) P' :=
        ((measurable_rec0 x a).comp hm).aemeasurable.congr hrec
      rw [measurable_snd.aemeasurable.map_map_of_aemeasurable hme]
      rfl
    have e2 : (P.map fun ω => (linePast η ζ ⊤ ω, h ω)).map Prod.snd = P.map h := by
      rw [measurable_snd.aemeasurable.map_map_of_aemeasurable hmR₁]
      rfl
    rw [e1, hjoint, e2]
    exact hlaw.2
  refine ⟨?_, ?_, ⟨hmh'.aemeasurable, hlaw'⟩, hmR₁, hjoint⟩
  · refine ⟨g, F, W, fun i => VL (Fin.cast hL.symm i), fun j => VR (Fin.cast hR.symm j), B,
      fun ω => translate_back x a (g ω), coupling_data hL hR hxL hxR hρL hρR hC, ?_⟩
    filter_upwards [coupled_stage hk hord hC] with ω ⟨gW, h1, h2, h3, h4, h5, h6⟩
    have e : (fun t => (X ω).η t + (x : ℂ) - (x : ℂ)) = (X ω).η :=
      funext fun t => add_sub_cancel_right _ _
    show IsGeneratingTrace (fun t => W t ω) (ζ' ω) (fun t => (X ω).η t + (x : ℂ) - (x : ℂ))
    rw [e]
    exact generating_congr h3 h5
  · refine ⟨hmh', fun u₀ hu₀ => ?_⟩
    have hG := N47_2Fin.gff_of_law hb
    have hZ := hG.2.2 u₀ hu₀
    have := hG.1
    refine Determination.isZBGFFProcess_of_hasLaw hZ
      (fun φ => ((N25_2.measurable_eval φ).comp hmh').sub_const _) ?_
    set S : HField → (LQGMetric.TestOn upperHalfPlaneOpens → ℝ) :=
      fun f φ => f φ - ∫ z, u₀ z * φ z with hS
    have hSm : Measurable S :=
      measurable_pi_iff.2 fun φ => (N25_2.measurable_eval φ).sub_const _
    refine ⟨(hSm.comp hmh').aemeasurable, ?_⟩
    have e : P'.map (fun ω => S (back x a (g ω))) = (P'.map fun ω => back x a (g ω)).map S :=
      (Measure.map_map hSm hmh').symm
    exact e.trans (by rw [hlaw']; rfl)

end IGBlueprint.PrintedIV.BdryTip
